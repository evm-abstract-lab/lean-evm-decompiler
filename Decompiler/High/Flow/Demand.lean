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
  splitCallers : Bool := false
  keys : Std.HashMap (Nat × Nat × Option Nat × List (Option UInt256)) Nat := {}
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

/-- Values occupying a full 20-byte immediate can distinguish entry
    cases even if they are never used as code pointers. This is a
    search hint. No ABI type or executable condition follows from it. -/
private def wide (v : UInt256) : Bool := 2^152 ≤ v.toNat && v.toNat < 2^160

private def literal20? : Parameter → Option UInt256
  | .exactWord v => if wide v then some v else none
  | _ => none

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

/-- In a stack with three or more label slots, partition by the nearest
    one. Deeper callers may still share the body via checked choices. -/
private def caller? (targets : IR.Targets) (params : List Parameter) : Option Nat :=
  let labels := params.filterMap (fun p => match p with
    | .exactWord v => if targets.accepts v.toNat then some (v.toNat+1) else none
    | .choices _ => some 0
    | _ => none)
  if let a::_::_::_ := labels then some a else none

private def bucket (targets : IR.Targets) (splitCallers : Bool) (ps : List Parameter) :=
  if splitCallers then (signature targets ps,caller? targets ps,ps.map literal20?)
  else (signature targets ps,none,[])

private theorem literal_widen (targets : IR.Targets) (a b : Parameter)
    (h : literal20? a = literal20? b) :
    literal20? (widen targets a b) = literal20? a := by
  cases a <;> cases b <;> simp only [widen,literal20?] at h ⊢ <;>
    split_ifs at * <;> simp_all

private theorem widen_literals (targets : IR.Targets) (a b : List Parameter)
    (h : a.map literal20? = b.map literal20?) :
    (List.zipWith (widen targets) a b).map literal20? = a.map literal20? := by
  induction a generalizing b with
  | nil => rfl
  | cons p ps ih =>
    cases b with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨head,rest⟩ := List.cons.inj h
      simp only [List.zipWith,List.map_cons,literal_widen targets p q head,ih qs rest]

/-- Same-key widening leaves all selected literals at their exact positions.
    This precision property cannot authorize a jump. -/
theorem bucket_preserves (targets : IR.Targets) (a b : List Parameter)
    (h : bucket targets true a = bucket targets true b) :
    (List.zipWith (widen targets) a b).map literal20? = a.map literal20? :=
  widen_literals targets a b (congrArg (fun k => k.2.2) h)

private theorem accepted_slot {fs : List Parameter} {vs : List UInt256} {v : UInt256}
    {i : Nat} {ns : List Nat} (valid : Port.accepts fs vs) (size : ns.length = Route.arity fs)
    (mark : fs[i]?.bind literal20? = some v) :
    vs[i]? = some v ∧ (Loops.slotNames ns fs)[i]? = some (.literal v) := by
  induction fs generalizing i vs ns with
  | nil => simp at mark
  | cons p ps ih =>
    cases vs with
    | nil => contradiction
    | cons w ws =>
      cases i with
      | zero =>
        cases p <;> simp [literal20?] at mark
        case exactWord x =>
          have eq : w = x := valid.1
          rw [eq,← mark.2]
          exact ⟨rfl,rfl⟩
      | succ i =>
        have rest : ps[i]?.bind literal20? = some v := by simpa using mark
        cases p with
        | exactWord => simpa [Loops.slotNames] using ih valid.2 size rest
        | _ =>
          cases ns with
          | nil => simp [Route.arity] at size
          | cons n ns =>
            have fit : ns.length = Route.arity ps := by simpa [Route.arity] using size
            simpa [Loops.slotNames] using ih valid.2 fit rest

/-- Each matching transfer supplies the exact word at the selected
    position. The same literal occurs in the actual region parameters,
    including after any number of projected or padded words. -/
theorem literal_entry {r : Route} {i : Nat} {v : UInt256} {args env vs}
    (mark : r.fixed[i]?.bind literal20? = some v)
    (fits : Loops.fitsLayout r.fixed args = true) (read : arguments env args = some vs) :
    vs[i]? = some v ∧ (parameters r)[i]? = some (.literal v) :=
  accepted_slot (Loops.fitsLayout_words fits read) (by simp) mark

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
  let key := (pc,bucket targets state.splitCallers facts)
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
  | .calculate _ next | .decoded _ _ next | .firstInput _ next | .action _ _ next => collect targets state next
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
private def stops {src} (g : SourceInfo src) (points : Context.Points) (optional : Bool)
    (byHeight := false) : List (Nat × Nat) := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut arrivals : Std.HashSet (Nat × Nat) := {}
  let mut out := []
  for c in points.states, i in [:points.states.size] do
    if c.pc == 0 || !g.targets.accepts c.pc then continue
    let single : Bool := (points.predecessors[i]?.getD []).length < 2
    if single && !byHeight then continue
    if (points.successors[i]?.getD []).all (· ≥ points.states.size) then continue
    let size := points.height i
    if seen.contains (c.pc,size) then continue
    -- Different callers can reach the same label at the same height
    -- while keeping separate context keys for their return words.
    if single then
      let (again,next) := arrivals.containsThenInsert (c.pc,size)
      arrivals := next
      unless again do continue
    if seen.size ≥ 4096 then break
    seen := seen.insert (c.pc,size)
    out := (c.pc,size)::out
  -- Prefer to leave the input decoder in place. When many joins
  -- lead to reads, duplicating the decoder itself can dominate the
  -- program. In that case also share the decoder. The comparison of
  -- selector, word and use evidence still applies to the entire plan.
  if optional && !out.isEmpty then
    let keep := leading src points
    -- The backward walk can reach a callee through its caller's input
    -- reads. Keep the shallow decoder in place and offer a deeper
    -- entry if the same label is shared with one fewer operand.
    if byHeight then
      return out.filter fun (pc,h) => !keep.contains (pc,h) || (h > 0 && seen.contains (pc,h-1))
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
private def discover {src} (g : SourceInfo src) (initial : List Route) (budget : Nat)
    (allowSplit : Bool) (walk : Walk src) : Attempt (Group × Array Sends × Bool) := do
  let query := Port.many ⟨0,[],.empty⟩ initial
  let first := (← compileAt g {} (some query) [] 0 [] 0 budget).sites
  let mut left := budget-first.weight
  let mut state := collect g.targets {} first.tree
  for _ in [:8192] do
    let some (i,rest) := takeNext state | break
    state := {rest with marked := rest.marked.erase i,current := {}}
    let some r := state.entries[i]? | throw {pc := 0,reason := "invalid region index"}
    let available := left + state.weights[i]?.getD 0
    match ← tried (walk (some query) (r.pc+1) (parameters r) (2*(maxHeight+1)) available) with
    | .error issue =>
      unless allowSplit && !state.splitCallers && issue.reason == "too many computed jump destinations" do
        throw issue
      -- Only the tentative layouts are replaced. Reuse the original
      -- incoming edges and the remaining work and dequeue allowances.
      left := budget-first.weight
      state := collect g.targets {splitCallers := true} first.tree
    | .ok block =>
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
  return (result,state.successors,state.splitCallers)

/-- Limit optional speculation relative to the checked tree. A large
    number of small fragments rarely repays the transfers between them.
    A recovery attempt without an incumbent gets the full search budget. -/
def demandWithin {src} (graph : SourceInfo src) (points : Context.Points) (incumbent : Option Nat)
    (compact localJoins byHeight : Bool) (allowance := work) :
    Option (Block src 0 [] × Nat) := do
  -- On a failed recovery the partial graph can still suggest useful
  -- cuts. Discovery and final construction independently check the
  -- transfers. Avoid the extra search when a complete tree exists.
  guard (incumbent.isNone || points.states.size < Context.graphLimit src)
  guard (points.within maxHeight)
  let cuts := stops graph points incumbent.isSome byHeight
  guard (!cuts.isEmpty)
  let overhead := if compact then maxHeight + maxHeight/2 else maxHeight
  guard (incumbent.all (fun size => cuts.length * overhead ≤ size))
  -- Allocate the operand lists only for a menu we can actually try.
  let initial := cuts.reverse.map fun (pc,size) => Route.mk (.ofNat pc) 0 (List.replicate size .any) 0 []
  let budget := incumbent.elim cap (fun size =>
    min cap (if localJoins then 4*size/5 + 512 else 2*size/3 + 512))
  -- A narrower loop frame reduces the weighted tree size, but the
  -- worklist can still revisit every incoming context. Reserve one
  -- extra work unit per context on large graphs within the same cap.
  let visits := max 4096 points.states.size
  let effort := min allowance (incumbent.elim work (fun size => min work (3*size + visits)))
  -- On small graphs an early guard can keep the successful path flat.
  -- On large graphs bound the cost of repeatedly checking its other arm.
  let guards := if incumbent.isSome && (localJoins || points.states.size ≤ 4096) then graph.guards else {}
  let graph := {graph with
      allowIndirect := true,contexts := if localJoins then graph.contexts else {},guards,
      exits := if incumbent.isSome then graph.exits else {}}
  let retry := incumbent.isNone && points.states.size == Context.graphLimit src &&
    points.states.any (fun c => c.stack.any (fun v => v.any wide))
  let .ok (g,successors,splitCallers) left := discover graph initial budget retry (ordinary graph) effort | none
  -- The more specific fallback pays for discovery and rebuilding
  -- out of a single work allowance.
  let .ok block rebuilt := build graph g successors budget (if splitCallers then left else effort) | none
  -- A retry may spend only the remainder of each phase. A single
  -- lower allowance suffices for both discovery and reconstruction.
  return (block,min left rebuilt)

def demand {src} (graph : SourceInfo src) (points : Context.Points) (incumbent : Option Nat := none)
    (compact := false) (localJoins := false) : Option (Block src 0 []) :=
  (demandWithin graph points incumbent compact localJoins false).map Prod.fst

/-- Special arithmetic entries need cuts before the local operands
    would be widened. Add only observed heights, then run the same
    compiler for discovery and the final, verified transfer menu. -/
def specialize {src} (graph : SourceInfo src) (points : Context.Points)
    (required : List Nat) (walk : Walk src) : Option (Block src 0 []) := do
  guard (points.within maxHeight)
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut seeds := []
  for c in points.states, i in [:points.states.size] do
    unless required.contains c.pc do continue
    let key := (c.pc,points.height i)
    unless seen.contains key do
      seen := seen.insert key
      seeds := key::seeds
  guard (required.all fun pc => seeds.any (·.1 == pc))
  let known := seen
  let cuts := seeds.reverse ++ (stops graph points false).filter (!known.contains ·)
  guard (cuts.length ≤ 4096)
  let initial := cuts.reverse.map fun (pc,n) => Route.mk (.ofNat pc) 0 (List.replicate n .any) 0 []
  let .ok (group,edges,_) left := discover graph initial cap false walk work | none
  let .ok block _ := buildWith walk group edges cap left | none
  return block

/-- A computed transfer can enter blocks absent from the context
    graph. A physical label is worth considering as a join if two
    PUSH instructions mention it, or if one mention is accompanied by
    fallthrough. A literal can also be data. These are suggestions for
    discovery, never a restriction on the set of possible jump targets. -/
private def sharedLabels (src : ByteArray) (targets : IR.Targets) : List Nat := Id.run do
  let mut pc := 0
  let mut arrives := false
  let mut seen : Std.HashSet Nat := {}
  let mut shared : Std.HashSet Nat := {}
  for _ in [:src.size] do
    let some op := src[pc]? | break
    let width := pushWidth op
    let label := if arrives && op == 0x5b then some pc
      else if width > 0 then match Fetch.decode src pc with
        | some (.Push _,some (value,_)) => some value.toNat
        | _ => none
      else none
    if let some n := label then
      if n != 0 && targets.accepts n then
        let (present,next) := seen.containsThenInsert n
        seen := next
        if present then shared := shared.insert n
    arrives := !(op == 0 || op == 0x56 || op == 0xf3 || op ≥ 0xfd)
    pc := pc + 1 + width
  return targets.pcs.filter (shared.contains ·)

/-- This test concerns proposed transfers, not concrete reachability.
    A single increase might be the caller's return address. Look for a
    second move to the same PC with exactly the same positive increment. -/
def risingReturns (r next : Route) (edges : Array Route) : Bool :=
  next.pc == r.pc && r.fixed.length < next.fixed.length &&
    edges.any (fun last => last.pc == r.pc &&
      last.fixed.length + r.fixed.length == 2*next.fixed.length)

theorem risingReturns_iff (r next : Route) (edges : Array Route) :
    risingReturns r next edges = true ↔
      ∃ last ∈ edges, ∃ d : Nat, d > 0 ∧ next.pc = r.pc ∧ last.pc = r.pc ∧
        next.fixed.length = r.fixed.length + d ∧ last.fixed.length = next.fixed.length + d := by
  simp only [risingReturns,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Array.any_eq_true']
  constructor
  · rintro ⟨⟨pc,lt⟩,last,mem,atPC,eq⟩
    exact ⟨last,mem,next.fixed.length - r.fixed.length,by omega,pc,atPC,by omega,by omega⟩
  · rintro ⟨last,mem,d,lt,pc,atPC,step,again⟩
    exact ⟨⟨pc,by omega⟩,last,mem,atPC,by omega⟩

private def entriesAt (pcs : List Nat) (depths : Nat) :=
  (List.range depths).flatMap fun n =>
    let params := List.replicate n Parameter.any
    pcs.map fun pc => Route.mk (.ofNat pc) 0 params 0 []

/-- A byte-indexed switch can jump back into its own decoder with an
    increasing number of suspended words. Use a separate shallow menu
    to follow actual transfers produced by the ordinary region builder.
    Neither the probe nor its inferred stack heights can admit a program. -/
private def risingSwitch {src} (g : SourceInfo src) : Attempt Bool := do
  let labels := g.targets.pcs.filter (· < 256)
  if labels.isEmpty || labels.length > 32 then return false
  let query := Port.many ⟨0,[],.empty⟩ (entriesAt labels 8)
  let first ← compileAt g {} (some query) [] 0 [] 0 4096
  let mut pending := (collect g.targets {} first.sites.tree).entries
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for i in [:128] do
    let some r := pending[i]? | break
    let key := (r.pc.toNat,r.fixed.length)
    if seen.contains key then continue
    seen := seen.insert key
    let .ok block ← tried (ordinary g (some query) (r.pc+1)
      (parameters r) (2*(maxHeight+1)) 2048) | continue
    let candidates := (collect g.targets {} block.sites.tree).entries
    pending := pending ++ candidates
    let some next := candidates.find? (fun q => q.pc == r.pc && q.fixed.length > r.fixed.length)
      | continue
    let .ok body ← tried (ordinary g (some query) (next.pc+1)
      (parameters next) (2*(maxHeight+1)) 2048) | continue
    if risingReturns r next (collect g.targets {} body.sites.tree).entries then return true
  return false

/-- The source graph may omit edges of a computed branch. For a
    compact target index, offer every physical label as a possible
    cut. The list bounds discovery only. Each selected body is rebuilt
    and must close for the actual operands of all incoming transfers. -/
def dispatchEntries {src} (graph : SourceInfo src) (points : Context.Points) :
    Option (Block src 0 []) := do
  guard (points.within maxHeight)
  let labels := graph.targets.pcs
  guard (!labels.isEmpty && labels.length ≤ 128)
  let initial := entriesAt labels 32
  let g := {graph with contexts := {},guards := {},exits := {}}
  let .ok (group,successors,_) _ := discover g initial.reverse cap false (ordinary g) work | none
  let .ok block _ := build g group successors cap work | none
  return block

/-- When a computed transfer crosses a proposed continuation the
    context graph may be missing its incoming edges. Try the shared
    labels at several heights, within the same 4096-interface bound as
    the normal search. Every proposed layout is checked again with
    its actual predecessors before the result can be used. -/
def tupleEntries {src} (graph : SourceInfo src) (points : Context.Points)
    (checkGrowth : Bool := false) : Option (Block src 0 []) := do
  guard (points.within maxHeight)
  let labels := sharedLabels src graph.targets
  let depths := min 32 (4096 / max 1 labels.length)
  guard (!labels.isEmpty && depths > 0)
  let g := {graph with allowIndirect := true,contexts := {},guards := {},exits := {}}
  -- On inconclusive evidence, including failure or exhaustion of the
  -- probe, keep the original retry and its entire work allowance.
  guard (!(checkGrowth && (risingSwitch g 8192 matches .ok true _)))
  let initial := entriesAt labels depths
  let .ok (group,successors,_) _ := discover g initial.reverse cap false (ordinary g) work | none
  let .ok block _ := build g group successors cap work | none
  return block

/-- The scheduler cannot supply code, a branch, or a source position.
    Every result is the exact result of the original unfiltered search. -/
theorem tupleEntries_replay {src} (graph : SourceInfo src) (points : Context.Points)
    {block : Block src 0 []} (ok : tupleEntries graph points true = some block) :
    tupleEntries graph points false = some block := by
  unfold tupleEntries at ok ⊢
  simp only [bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨x,hx,y,hy,_,_,rest⟩ := ok
  exact ⟨x,hx,y,hy,(),by simp [guard],rest⟩

/-- A jump at the end of a stack shuffle can be a shared return whose
    destination was lost at a merge. Stop at the first other byte. A
    candidate marker inside PUSH data is rejected by the target index. -/
private def shuffleEntry? (src : ByteArray) : Nat → Option Nat
  | 0 => none
  | pos+1 =>
    let b := src[pos]?.getD 0
    if b == 0x5b then some pos
    else if b == 0x50 || (0x80 ≤ b && b ≤ 0x9f) then shuffleEntry? src pos
    else none

private theorem shuffleEntry_before {src : ByteArray} {pc start : Nat}
    (found : shuffleEntry? src pc = some start) :
    start < pc ∧ ∀ i, start < i → i < pc →
      let b := src[i]?.getD 0
      b = 0x50 ∨ (0x80 ≤ b ∧ b ≤ 0x9f) := by
  induction pc with
  | zero => contradiction
  | succ pc ih =>
    simp only [shuffleEntry?] at found
    split at found
    · cases found
      exact ⟨Nat.lt_succ_self _, fun i lo hi => by omega⟩
    split at found
    · rename_i wire
      obtain ⟨lt, moves⟩ := ih found
      refine ⟨Nat.lt_succ_of_lt lt, fun i lo hi => ?_⟩
      by_cases last : i = pc
      · subst i
        simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using wire
      exact moves i lo (by omega)
    contradiction

/-- Retry only a failed computed jump. The graph must have recorded two
    distinct incoming stacks at the same physical entry. These stacks are
    hints, never an enumeration of the possible destinations. -/
def demandReturn {src} (graph : SourceInfo src) (points : Context.Points)
    (issue : Failure) : Option (Block src 0 []) := do
  guard (issue.lost.isSome && points.states.size < Context.graphLimit src && src[issue.pc]? == some 0x56)
  let start ← shuffleEntry? src issue.pc
  guard (graph.targets.accepts start)
  let first ← points.states.find? (fun c => c.pc == start)
  guard (points.states.any fun c => c.pc == start && c.stack != first.stack)
  demand graph points

/-- The retry cannot synthesize a target or bypass the checked builder.
    The two stacks witness a difference in the context graph. -/
theorem demandReturn_replay {src} (graph : SourceInfo src) (points : Context.Points)
    (issue : Failure) {block : Block src 0 []} (ok : demandReturn graph points issue = some block) :
    demand graph points = some block ∧ src[issue.pc]? = some 0x56 ∧
    ∃ start < issue.pc, Decode.isValidJumpDest src start = true ∧
      (∀ i, start < i → i < issue.pc →
        let b := src[i]?.getD 0
        b = 0x50 ∨ (0x80 ≤ b ∧ b ≤ 0x9f)) ∧
      ∃ a ∈ points.states, ∃ b ∈ points.states,
        a.pc = start ∧ b.pc = start ∧ a.stack ≠ b.stack := by
  unfold demandReturn at ok
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, candidate, start, found, _, label, a, first, _, others, result⟩ := ok
  obtain ⟨lt, moves⟩ := shuffleEntry_before found
  have entry := Array.find?_some first
  simp [guard] at candidate label others
  obtain ⟨i, seen, extra⟩ := others
  exact ⟨result, candidate.2.2, start, lt, graph.target label, moves, a, Array.mem_of_find?_eq_some first,
    points.states[i], Array.getElem_mem seen, eq_of_beq entry, extra.1, Ne.symm extra.2⟩

end Decompiler.High.Flow.Routes
