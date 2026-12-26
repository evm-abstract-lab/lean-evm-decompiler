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
private def maximum := 1024
private def maxHeight := 96

private structure Requests where
  keys : Std.HashMap (Nat × Nat) Nat := {}
  entries : Array Route := #[]
  pending : Std.Queue Nat := ∅
  marked : Std.HashSet Nat := {}

private def meaning : Arg → Parameter
  | .literal v => .exactWord v
  | .choices _ values => .choices values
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
  | .exactWord a,.exactWord b =>
    if a == b then old
    else if targets.accepts a.toNat && targets.accepts b.toNat then .choices [b.toNat,a.toNat]
    else .any
  | .choices xs,.exactWord b => .choices (includeLabel xs b.toNat)
  | .exactWord a,.choices ys => .choices (includeLabel ys a.toNat)
  | .choices xs,.choices ys => .choices (ys.foldl includeLabel xs)
  | _,_ => .any

private def enqueue (state : Requests) (index : Nat) : Requests :=
  let (seen,marked) := state.marked.containsThenInsert index
  if seen then state else {state with marked,pending := state.pending.enqueue index}

private def record (targets : IR.Targets) (state : Requests) (pc : Nat)
    (slots : List Arg) : Requests := Id.run do
  let facts := slots.map meaning
  let key := (pc,signature targets facts)
  if let some id := state.keys[key]? then
    let some entry := state.entries[id]? | return state
    let fixed := List.zipWith (widen targets) entry.fixed facts
    if entry.fixed == fixed then return state
    return enqueue {state with entries := state.entries.set! id {entry with fixed}} id
  let id := state.entries.size
  let entry : Route := ⟨.ofNat pc,.ofNat id,facts,0⟩
  return enqueue {state with
    keys := state.keys.insert key id
    entries := state.entries.push entry} id

private def collect (targets : IR.Targets) (state : Requests) : SiteTree → Requests
  | .forwarded pc slots => record targets state pc slots
  | .badIf _ next | .outerExit next | .loop _ _ next | .packed _ next
  | .routed _ next | .wire _ _ _ next | .bind _ next | .buffer _ next
  | .calculate _ next | .decoded _ _ next | .message _ _ next => collect targets state next
  | .shared a b | .multiEntry a b | .branch _ _ a b | .choice a b =>
    collect targets (collect targets state a) b
  | _ => state

/-- Initial cuts record the actual values reaching candidate joins.
    The exploratory region is never published. Rebuild every selected
    arm with the proposed interface and recheck every transfer. -/
private def stops {src} (g : SourceInfo src) (points : Context.Points) : List Route := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut out := []
  for c in points.states, i in [:points.states.size] do
    if c.pc == 0 || !g.targets.accepts c.pc then continue
    if (points.predecessors[i]?.getD []).length < 2 then continue
    if (points.successors[i]?.getD []).all (· ≥ points.states.size) then continue
    let size := c.stack.length
    if seen.contains (c.pc,size) then continue
    if seen.size ≥ 4096 then break
    seen := seen.insert (c.pc,size)
    out := Route.mk (.ofNat c.pc) 0 (List.replicate size .any) 0 ::out
  return out.reverse

private def score (r : Route) : Nat :=
  r.fixed.foldl (fun n a => match a with
    | .exactWord _ => n+2
    | .choices _ | .bounded .. => n+1
    | .any => n) 0

private def finalize (state : Requests) : Option Group := do
  let width := state.entries.foldl (fun n r => max n (Route.arity r.fixed)) 0
  let rs := (state.entries.map fun r => (score r,{r with padding := width-Route.arity r.fixed})).toList
    |>.mergeSort (fun a b => a.1 ≥ b.1) |>.map Prod.snd
  if valid : rs ≠ [] ∧ (rs.map Route.tag).Nodup ∧
      (∀ r ∈ rs, Route.arity r.fixed + r.padding = width ∧ r.fixed.length ≤ 1024) then
    return ⟨width,rs,valid.1,valid.2.1,valid.2.2⟩
  else none

private def discover {src} (g : SourceInfo src) (points : Context.Points) : Attempt Group := do
  let initial := stops g points
  if initial.isEmpty then throw {pc := 0,reason := "no shared destination"}
  let query := Port.many ⟨0,[],.empty⟩ initial
  let first ← compileAt g {} (some query) [] 0 [] 0 cap
  let mut state := collect g.targets {} first.sites.tree
  for _ in [:8192] do
    let some (i,rest) := state.pending.dequeue? | break
    state := {state with pending := rest,marked := state.marked.erase i}
    let some r := state.entries[i]? | throw {pc := 0,reason := "invalid region index"}
    let block ← compileAt g {} (some query) [] (r.pc+1) (parameters r) (2*(maxHeight+1)) cap
    state := collect g.targets state block.sites.tree
    if state.entries.size > maximum then throw {pc := r.pc.toNat,reason := "too many regions"}
  if !state.pending.isEmpty then throw {pc := 0,reason := "region queue is not empty"}
  let some result := finalize state | throw {pc := 0,reason := "no reachable region"}
  return result

/-- Share a group of entries after ordinary structuring exhausted its
    budget. Incomplete or deep context graphs are poor candidates for
    this layout. A miss leaves the original diagnostic intact. -/
def demand {src} (graph : SourceInfo src) (points : Context.Points) :
    Option (Block src 0 []) := do
  guard (points.states.size < Context.graphLimit src)
  guard (points.states.all fun c => c.stack[maxHeight]?.isNone)
  let graph := {graph with allowIndirect := true,contexts := {},guards := {},exits := {}}
  let .ok g _ := discover graph points work | none
  let .ok block _ := build graph g cap work | none
  return block

end Decompiler.High.Flow.Routes
