import Decompiler.Reading.Layout
import Decompiler.Reading.CallFrames

namespace Decompiler.Reading

open Operand

theorem certified_choice {image : ByteArray} {pcs : List Nat} {s t : EvmSemantics.EVM.State}
    (path : Prefix image pcs s t) {input : Facts} (entry : Models input s.stack)
    {dest : Nat} (cert : target? (pcs.foldl (fun f pc => advance (callerAtPC image pc) f) input) = some dest)
    {w : EvmSemantics.UInt256} (operand : t.stack[0]? = some w)
    (site fall : Nat) (conditional test : Bool) (info : DispatchInfo) :
    (Exit.openJump site conditional fall info).choose [dest] test w.toNat =
      (if conditional && !test then .arm 1 else .arm 0) := by
  obtain ⟨v,top,rfl⟩ := target_sound (prefix_sound path entry) cert
  have eq : w = v := Option.some.inj (operand.symm.trans top)
  subst w
  exact Exit.singleton_hit _ _ _ _ _ _

private structure Transfers where
  src : Source
  effects : Array Effect

private def Transfers.ofSource (src : Source) : Transfers := Id.run do
  let mut pc := src.start
  let mut effects := #[]
  for i in src.ops do
    effects := effects.push (callerAtPC src.bytes pc)
    pc := pc+i.size
  return ⟨src,effects⟩

/-- Replay a contiguous source interval. An interior transfer cannot establish
    facts about instructions that it could have skipped. -/
private def Transfers.span (t : Transfers) (from_ stop : Nat) (f : Facts) : Facts := Id.run do
  let some lo := t.src.index[from_]? | return #[]
  let some hi := t.src.index[stop]? | return #[]
  if hi < lo then return #[]
  let mut f := f
  for i in [lo:hi] do
    if i+1 < hi && SSA.boundaryAfter t.src.ops[i]! then return #[]
    f := advance t.effects[i]! f
  return f

/-- Bounded search proposes an invariant. Admission checks both the first
    entry and a complete backedge. A missed invariant only costs precision. -/
private def invariant (entry : Facts) (back : Facts → Facts) :
    {f : Facts // covers entry f = true ∧ covers (back f) f = true} := Id.run do
  let empty : {f : Facts // covers entry f = true ∧ covers (back f) f = true} := ⟨#[],covers_empty _,covers_empty _⟩
  let mut guess := entry
  for _ in [:4] do
    if guess.isEmpty then return empty
    let next := back guess
    if h : covers entry guess && covers next guess then return ⟨guess,by simpa only [Bool.and_eq_true] using h⟩
    guess := meet guess next
  return empty

private def Transfers.after (t : Transfers) (loops : Nat) (pc : Nat) (f : Facts) : Region → Facts
  | .payloadCases _ b => t.after loops pc f b
  | .seq a b => t.after loops (pc+a.size) (t.after loops pc f a) b
  | .ops ops => t.span pc (pc+instrBytes ops) f
  | .require_ k _ | .failPath k _ =>
    if k matches .literal _ then t.span pc (pc+k.bytes+1) f else #[]
  | .sharedGuard w _ => t.span pc (pc+w+2) f
  | .single k b => Id.run do
    unless k matches .literal _ do return #[]
    let start := pc+k.bytes+1
    let entered := t.span pc start f
    return meet entered (t.after loops start entered b)
  | .diamond k w no yes => Id.run do
    unless k matches .literal _ do return #[]
    let start := pc+k.bytes+1
    let entered := t.span pc start f
    let noEnd := start+no.size
    let yesPC := noEnd+w+2
    let skipped := t.span noEnd yesPC (t.after loops start entered no)
    return meet skipped (t.after loops (yesPC+1) (t.span yesPC (yesPC+1) entered) yes)
  | .preLoop test k w body => Id.run do
    if loops == 0 || !(k matches .literal _) then return #[]
    let bodyPC := pc+1+instrBytes test+k.bytes+1
    let testExit := t.span pc bodyPC
    let back := fun head => t.span (bodyPC+body.size) (bodyPC+body.size+w+2)
      (t.after (loops-1) bodyPC (testExit head) body)
    return testExit (invariant f back).val
  | .postLoop k body => Id.run do
    if loops == 0 || !(k matches .literal _) then return #[]
    let jump := pc+1+body.size
    let round := fun head => t.span jump (jump+k.bytes+1)
      (t.after (loops-1) (pc+1) (t.span pc (pc+1) head) body)
    return round (invariant f round).val
  | _ => #[]

private structure PendingFacts where
  joins : Std.HashMap Nat Facts := {}
  targets : Std.HashMap Nat Nat := {}

private def record (owner : Option Nat) (f : Facts) : StateM PendingFacts Unit := do
  if let some i := owner then
    modify fun s => {s with joins := s.joins.insert i ((s.joins[i]?.map (meet f)).getD f)}

private structure TargetContext where
  t : Transfers
  l : Layout
  publicIds : Std.HashSet Nat
  binders : Std.HashMap Nat Nat

private def visit (c : TargetContext) (route : Route) (entry : Facts) (pending : Option Nat) :
    Nat → StateM PendingFacts Unit
  | 0 => pure ()
  | fuel+1 => do
    match route with
    | .joined => record pending entry
    | .leave binder _ => record c.binders[binder]? entry
    | .back .. | .eof | .label .. => pure ()
    | .placed id =>
      let some p := c.l.nodes[id]? | return
      let some piece := c.t.src.pieces[p.pc]? | return
      let f := if c.publicIds.contains id || p.binder.isSome then #[] else entry
      let scope := if p.scope.isSome then some id else pending
      let walk (r : Route) (f : Facts) := visit c r f scope fuel
      match piece.exit with
      | .halt | .island .. => pure ()
      | .table cs _ =>
        let mut stack := f
        let mut pc := p.pc
        let arms := p.arms.toArray
        for (key,i) in cs.toList.zipIdx do
          stack := c.t.span pc (pc+key.size) stack
          if let some arm := arms[i]? then walk arm stack
          pc := pc+key.size
        if let some arm := arms[cs.size]? then walk arm stack
      | .fall _ =>
        let out := c.t.after 2 p.pc f piece.body
        for arm in p.arms do walk arm out
      | e =>
        let site := match e with
          | .openJump j .. | .guard_ j .. | .branch j .. => j
          | _ => piece.endPC-1
        let pre := c.t.span p.pc site f
        if let some dest := target? pre then
          if e matches .openJump .. | .guard_ .. then modify fun s => {s with targets := s.targets.insert id dest}
        let out := c.t.span site (site+1) pre
        for arm in p.arms do walk arm out
      if let some (_,r) := p.follow then
        visit c r ((← get).joins.getD id #[]) pending fuel

/-- Operand certificates are occurrence-specific. Public anchors, general loop
    headers, and additional roots accept arbitrary entry stacks. Discovery
    hints never supply a constant, even when they list only one destination. -/
def Layout.provenTargets (l : Layout) (src : Source) : Std.HashMap Nat Nat := Id.run do
  let roots := l.entries.map Prod.snd
  let publicIds := l.anchors.foldl (fun ids (_,i) => ids.insert i) ({} : Std.HashSet Nat)
  let binders := Std.HashMap.ofList (l.nodes.toList.zipIdx.filterMap fun (p,i) => p.joinBinder.map (·,i))
  let c : TargetContext := ⟨.ofSource src,l,publicIds,binders⟩
  let walk : StateM PendingFacts Unit := do
    visit c l.root #[] none (l.nodes.size+2)
    for root in roots do visit c root #[] none (l.nodes.size+2)
  return ((walk.run {}).2).targets

/-- Extra stack-relay parameters are useful only across a closed reading
    graph. Open candidate edges otherwise join unrelated stacks and expand
    the printed argument lists. This choice affects naming and liveness only. -/
def Layout.closedTransfers (l : Layout) (src : Source) (known : Std.HashMap Nat Nat) : Bool :=
  l.nodes.toList.zipIdx.all fun (p,i) => (src.pieces[p.pc]?).any fun s =>
    match s.exit with
    | .openJump .. => (known[i]?).any p.targets.contains
    | .guard_ _ pass _ k => (k matches .literal _) || known[i]? == some pass
    | .island .. => false
    | _ => true

/-- A target consumed only by discharged occurrences need not be materialized
    as a display variable. Protect every jump printed in overlapping regions,
    generic entries and source remainders. Source instruction rows stay intact. -/
def Layout.dischargedSites (l : Layout) (src : Source) (known : Std.HashMap Nat Nat) : Std.HashSet Nat := Id.run do
  let mut hidden : Std.HashSet Nat := {}
  let mut protect := Array.replicate (src.ops.size+1) 0
  let cover (m : Array Nat) (lo hi : Nat) := match src.index[lo]?, src.index[hi]? with
    | some a,some b => m.modify a (max b)
    | _,_ => m
  for (p,id) in l.nodes.toList.zipIdx do
    let some s := src.pieces[p.pc]? | continue
    if let .openJump j _ _ _ := s.exit then
      if let [dest] := p.targets then
        if known[id]? == some dest then
          hidden := hidden.insert j
          protect := cover protect p.pc j
          continue
    protect := cover protect p.pc s.shownEnd
  for (lo,hi) in l.raw do protect := cover protect lo hi
  let mut far := 0
  let mut pc := src.start
  for (op,i) in src.ops.toList.zipIdx do
    far := max far protect[i]!
    if i < far then hidden := hidden.erase pc
    pc := pc+op.size
  return hidden

end Decompiler.Reading
