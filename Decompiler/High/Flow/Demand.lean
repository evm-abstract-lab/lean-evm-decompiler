import Decompiler.High.Flow.Regions

/-!
Compute a finite family of region interfaces by evaluating the checked
builder up to candidate entries. The worklist is only a source of hints.
All incoming arguments are checked again in the final program, and
every possible indirect jump of every selected region must close.
-/
namespace Decompiler.High.Flow.Routes
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

-- Bound proposal search independently of the first region walk.
-- A worklist iteration never establishes a semantic precondition.
private def cap := 131072
private def work := 786432
private def maximum := 1536
private def maxHeight := 96

private structure Requests where
  keys : Std.HashMap (Nat × Nat) Nat := {}
  entries : Array Route := #[]
  pending : Std.Queue Nat := ∅
  changed : Std.Queue Nat := ∅
  marked : Std.HashSet Nat := {}
  current : Sends := {}
  successors : Array Sends := #[]
  weights : Array Nat := #[]

private def meaning : Arg → Parameter
  | .literal v => .exactWord v
  | .choices _ values => .choices values
  | .bounded _ lo hi => .bounded lo hi
  | _ => .any

/-- Group equivalent entry layouts, preserving the distinction between
    return positions and other operands. The leading bit records height.
    A collision can only cause additional checking or a rejected plan. -/
private def signature (targets : IR.Targets) (slots : List Parameter) : Nat :=
  slots.foldl (fun n p => 2*n + match p with
    | .exactWord v => (targets.accepts v.toNat).toNat
    | .choices _ => 1
    | _ => 0) 1

private def includeLabel (vs : List Nat) (n : Nat) := if vs.contains n then vs else n::vs

private def widen (targets : IR.Targets) (old other : Parameter) : Parameter :=
  match old,other with
  -- A checked mask or a decoded address can be shared by many
  -- callers. Keep an identical range, widen once on disagreement.
  -- The final walk uses fitsLayout_words on every incoming edge.
  | .bounded a b,.bounded c d => if a == c && b == d then old else .any
  | .exactWord a,.exactWord b =>
    if a == b then old
    else if targets.accepts a.toNat && targets.accepts b.toNat then .choices [b.toNat,a.toNat]
    else .any
  | .choices xs,.exactWord b => .choices (includeLabel xs b.toNat)
  | .exactWord a,.choices ys => .choices (includeLabel ys a.toNat)
  | .choices xs,.choices ys => .choices (ys.foldl includeLabel xs)
  | _,_ => .any

/-- Revisit a widened interface before walking farther along a first
    approximation of its outgoing edges. Both queues share the pending
    set. Each dequeue sees the latest request, even if several additional
    predecessors have arrived in the meantime. -/
private def enqueue (state : Requests) (index : Nat) : Requests :=
  let (seen,marked) := state.marked.containsThenInsert index
  if seen then state
  else if state.weights[index]?.getD 0 > 0 then {state with marked,changed := state.changed.enqueue index}
  else {state with marked,pending := state.pending.enqueue index}

private def takeNext (state : Requests) : Option (Nat × Requests) := do
  if let some (i,rest) := state.changed.dequeue? then
    return (i,{state with changed := rest})
  let (i,rest) ← state.pending.dequeue?
  return (i,{state with pending := rest})

private def record (targets : IR.Targets) (state : Requests) (pc : Nat)
    (slots : List Arg) : Requests := Id.run do
  let facts := slots.map meaning
  let key := (pc,signature targets facts)
  if let some id := state.keys[key]? then
    let some entry := state.entries[id]? | return state
    let state := {state with current := state.current.add id slots}
    let fixed := List.zipWith (widen targets) entry.fixed facts
    if entry.fixed == fixed then return state
    return enqueue {state with entries := state.entries.set! id {entry with fixed}} id
  let id := state.entries.size
  let entry : Route := ⟨.ofNat pc,.ofNat id,facts,0,[]⟩
  return enqueue {state with
    keys := state.keys.insert key id
    entries := state.entries.push entry
    current := state.current.add id slots
    successors := state.successors.push {}
    weights := state.weights.push 0} id

private def collect (targets : IR.Targets) (state : Requests) : SiteTree → Requests
  | .forwarded pc _ slots => record targets state pc slots
  | .badIf _ next | .outerExit next | .loop _ _ next | .packed _ next
  | .routed _ _ _ next | .wire _ _ _ next | .bind _ next | .buffer _ next
  | .calculate _ next | .decoded _ _ next | .firstInput _ next | .message _ _ next => collect targets state next
  | .shared a b | .multiEntry a b | .branch _ _ a b | .choice a b =>
    collect targets (collect targets state a) b
  | _ => state

/-- Keep the caller visible through its head decoder. Solc commonly
    pushes an absolute calldata position or adds an aligned delta to
    the four-byte base. This scan visits decoded instruction starts.
    It only suppresses possible cuts and cannot authorize a read. -/
private def readsHead (src : ByteArray) (start : Nat) : Bool := Id.run do
  let mut p := start
  let mut absolute := false
  let mut addition := false
  let mut alignedUntil := 0
  for _ in [:512] do
    let some b := src[p]? | return false
    if b == 0x35 && (absolute || (addition && p ≤ alignedUntil)) then return true
    if (p != start && b == 0x5b) || b == 0x56 || b == 0x57 || b == 0 ||
        b == 0xfd || b == 0xfe || b == 0xf3 || b == 0xff then return false
    let n := pushWidth b
    absolute := false
    if n == 1 || n == 2 then
      let low := (src[p+n]?.getD 0).toNat
      absolute := low % 32 == 4
      if low != 0 && low % 32 == 0 then alignedUntil := p+n+9
    addition := b == 0x01
    p := p + 1 + n
  return false

/-- A backward walk over the existing context graph keeps the prefix
    leading to a head read out of the shared menu. An operation can have
    different callers at different heights. -/
private def leading (src : ByteArray) (points : Context.Points) : Std.HashSet (Nat × Nat) := Id.run do
  let n := points.states.size
  let mut seen := Array.replicate n false
  let mut pending : Std.Queue Nat := ∅
  let mut cache : Std.HashMap Nat Bool := {}
  let mut keep : Std.HashSet (Nat × Nat) := {}
  for x in points.states,i in [:n] do
    let found ← match cache[x.pc]? with
      | some yes => pure yes
      | none => do
        let yes := readsHead src x.pc
        cache := cache.insert x.pc yes
        pure yes
    if found then
      seen := seen.set! i true
      pending := pending.enqueue i
  for _ in [:n] do
    let some (i,rest) := pending.dequeue? | break
    pending := rest
    let x := points.states[i]!
    keep := keep.insert (x.pc,points.height i)
    for j in points.predecessors[i]?.getD [] do
      if !seen[j]?.getD true then
        pending := pending.enqueue j
        seen := seen.set! j true
  return keep

/-- Initial cuts record the actual values reaching candidate joins.
    The exploratory region is never published. Rebuild every selected
    arm with the proposed interface and recheck every transfer. -/
private def stops {src} (g : SourceInfo src) (points : Context.Points) (optional : Bool) : List (Nat × Nat) := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut out := []
  for c in points.states, i in [:points.states.size] do
    if c.pc == 0 || !g.targets.accepts c.pc then continue
    if (points.predecessors[i]?.getD []).length < 2 then continue
    if (points.successors[i]?.getD []).all (· ≥ points.states.size) then continue
    let size := points.height i
    if seen.contains (c.pc,size) then continue
    if seen.size ≥ 4096 then break
    seen := seen.insert (c.pc,size)
    out := (c.pc,size)::out
  -- Prefer to leave the input decoder in place. When many joins
  -- lead to reads, duplicating the decoder itself can dominate the
  -- program. In that case also share the decoder. The comparison of
  -- selector, word and use evidence still applies to the entire plan.
  if optional && !out.isEmpty then
    let keep := leading src points
    let body := out.filter (fun k => !keep.contains k)
    let fraction := if points.states.size ≤ 4096 then 16 else 8
    if (seen.size - body.length) * fraction ≤ seen.size then out := body
  return out

private def score (r : Route) : Nat :=
  r.fixed.foldl (fun n a => match a with
    | .exactWord _ => n+2
    | .choices _ | .bounded .. => n+1
    | .any => n) 0

private def finalize (state : Requests) : Option Group := do
  let width := state.entries.foldl (fun n r => max n (Route.arity r.fixed)) 0
  let rs : List Route := (state.entries.map fun r => (score r,{r with padding := width-Route.arity r.fixed})).toList
    |>.mergeSort (fun a b => a.1 ≥ b.1) |>.map Prod.snd
  if valid : rs ≠ [] ∧
      (∀ r ∈ rs, Route.arity r.fixed + r.padding = width ∧ r.fixed.length ≤ 1024) then
    return ⟨width,rs,valid.1,valid.2⟩
  else none

/-- Track the cost of the most recent proposal for each entry. Replacing
    an outdated estimate refunds its size, never the search work already
    spent. An overlarge optional plan need not be rebuilt for publication. -/
private def discover {src} (g : SourceInfo src) (initial : List Route) (budget : Nat) :
    Attempt (Group × Array Sends) := do
  let query := Port.many ⟨0,[],.empty⟩ initial
  let first ← compileAt g {} (some query) [] 0 [] 0 budget
  let mut left := budget-first.sites.weight
  let mut state := collect g.targets {} first.sites.tree
  for _ in [:8192] do
    let some (i,rest) := takeNext state | break
    state := {rest with marked := rest.marked.erase i,current := {}}
    let some r := state.entries[i]? | throw {pc := 0,reason := "invalid region index"}
    let available := left + state.weights[i]?.getD 0
    let block ← compileAt g {} (some query) [] (r.pc+1) (parameters r) (2*(maxHeight+1)) available
    let cost := block.sites.weight+1
    if cost > available then throw {pc := r.pc.toNat,reason := "region size limit"}
    left := available-cost
    state := collect g.targets state block.sites.tree
    state := {state with
      successors := state.successors.set! i state.current
      weights := state.weights.set! i cost}
    if state.entries.size > maximum then throw {pc := r.pc.toNat,reason := "too many regions"}
  if !state.pending.isEmpty || !state.changed.isEmpty then throw {pc := 0,reason := "region queue is not empty"}
  let some result := finalize state | throw {pc := 0,reason := "no reachable region"}
  return (result,state.successors)

/-- Limit optional speculation relative to the checked tree. A large
    number of small fragments rarely repays the transfers between them.
    A recovery attempt without an incumbent gets the full search budget. -/
def demand {src} (graph : SourceInfo src) (points : Context.Points) (incumbent : Option Nat := none) :
    Option (Block src 0 []) := do
  guard (points.states.size < Context.graphLimit src)
  guard (points.within maxHeight)
  let cuts := stops graph points incumbent.isSome
  guard (!cuts.isEmpty)
  guard (incumbent.all (fun size => cuts.length * maxHeight ≤ size))
  -- Allocate the operand lists only for a menu we can actually try.
  let initial := cuts.reverse.map fun (pc,size) => Route.mk (.ofNat pc) 0 (List.replicate size .any) 0 []
  let budget := incumbent.elim cap (fun size => min cap (2*size/3 + 512))
  let effort := incumbent.elim work (fun size => min work (3*size + 4096))
  -- On small graphs an early guard can keep the successful path flat.
  -- On large graphs bound the cost of repeatedly checking its other arm.
  let guards := if incumbent.isSome && points.states.size ≤ 4096 then graph.guards else {}
  let graph := {graph with
      allowIndirect := true,contexts := {},guards,
      exits := if incumbent.isSome then graph.exits else {}}
  let .ok (g,successors) _ := discover graph initial budget effort | none
  let .ok block _ := build graph g successors budget effort | none
  return block

end Decompiler.High.Flow.Routes
