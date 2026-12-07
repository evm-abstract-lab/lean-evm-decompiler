import Decompiler.Reading.Layout
import Decompiler.Reading.WordSources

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

theorem certified_source_choice {sources : WordSources} {env : Nat → EvmSemantics.UInt256}
    {stack : List EvmSemantics.UInt256} (h : Accurate sources env stack) {w actual : EvmSemantics.UInt256}
    (known : lookup sources 0 = some (.literal w)) (top : stack[0]? = some actual)
    (site fall : Nat) (conditional test : Bool) (info : DispatchInfo) :
    (Exit.openJump site conditional fall info).choose [w.toNat] test actual.toNat =
      (if conditional && !test then .arm 1 else .arm 0) := by
  have eq : actual = w := Option.some.inj (top.symm.trans (h 0 _ known))
  subst actual
  exact Exit.singleton_hit _ _ _ _ _ _

private structure Transfers where
  src : Source
  effects : Array Effect
  offsets : Array Nat
  heads : Std.HashSet Nat

private def Transfers.ofSource (src : Source) : Transfers := Id.run do
  let mut pc := src.start
  let mut effects := #[]
  let mut offsets := #[]
  let mut heads := {}
  let mut begins := true
  for i in src.ops do
    offsets := offsets.push pc
    if begins || i.opcode == 0x5b then heads := heads.insert pc
    begins := SSA.boundaryAfter i
    effects := effects.push (callerAtPC src.bytes pc)
    pc := pc+i.size
  return ⟨src,effects,offsets,heads⟩

/-- Replay a contiguous source interval. An interior transfer cannot establish
    facts about instructions that it could have skipped. -/
private def Transfers.span (t : Transfers) (from_ stop : Nat) (f : WordSources)
    (visible := false) : WordSources := Id.run do
  let some lo := t.src.index[from_]? | return #[]
  let some hi := t.src.index[stop]? | return #[]
  if hi < lo then return #[]
  let mut f := f
  for i in [lo:hi] do
    if i+1 < hi && SSA.boundaryAfter t.src.ops[i]! then return #[]
    f := transferWords t.offsets[i]! t.effects[i]! visible f
  return f

/-- Bounded search proposes an invariant. Admission checks both the first
    entry and a complete backedge. A missed invariant only costs precision. -/
private def invariant (entry : WordSources) (back : WordSources → WordSources) :
    {f : WordSources // covers entry f = true ∧ covers (back f) f = true} := Id.run do
  let empty : {f : WordSources // covers entry f = true ∧ covers (back f) f = true} := ⟨#[],covers_empty _,covers_empty _⟩
  let mut guess := entry
  for _ in [:4] do
    if guess.isEmpty then return empty
    let next := back guess
    if h : covers entry guess && covers next guess then return ⟨guess,by simpa only [Bool.and_eq_true] using h⟩
    guess := meet guess next
  return empty

/-- An exceptional or halting arm contributes no state to a normal join.
    An open arm can continue with arbitrary values and must still participate. -/
private def normalJoin : Option WordSources → Option WordSources → Option WordSources
  | none,other | other,none => other
  | some a,some b => some (meet a b)

private def Transfers.branchKnown (t : Transfers) (pc j target : Nat) (s : WordSources) (k : BranchOperand) :=
  (k matches .literal _) ||
    lookup (t.span pc j s) 0 == some (.literal (EvmSemantics.UInt256.ofNat target))

/-- Entry witnesses belong to this occurrence of a region. Only normally
    continuing edges participate in a meet; loop probes never publish facts. -/
private abbrev Entries := Std.HashMap Nat WordSources

private def Transfers.remember (t : Transfers) (track : Bool) (pc : Nat) (f : WordSources) : StateM Entries Unit := do
  if track && t.heads.contains pc then
    modify fun table => table.insert pc ((table[pc]?.map (meet f)).getD f)

private def Transfers.region (t : Transfers) (track : Bool) (loops : Nat) (pc : Nat) (f : WordSources) :
    Region → StateM Entries (Option WordSources)
  | .payloadCases _ b => t.region track loops pc f b
  | .seq a b => do
    let some s ← t.region track loops pc f a | return none
    t.region track loops (pc+a.size) s b
  | .ops ops => do
    let some lo := t.src.index[pc]? | return some #[]
    let mut values := f
    for (op,k) in ops.toList.zipIdx do
      let some site := t.offsets[lo+k]? | return some #[]
      t.remember track site values
      if SSA.boundaryAfter op then return if terminalAt t.src.bytes site then none else some #[]
      values := transferWords site t.effects[lo+k]! true values
    return some values
  | .require_ k fail => do
    t.remember track pc f
    let j := pc+k.bytes
    return if t.branchKnown pc j (j+instrBytes fail+2) f k then some (t.span pc (j+1) f) else some #[]
  | .failPath k body => do
    t.remember track pc f
    let j := pc+k.bytes
    return if t.branchKnown pc j (j+1+body.size) f k then some (t.span pc (j+1) f) else some #[]
  | .sharedGuard w _ => do
    t.remember track pc f
    return some (t.span pc (pc+w+2) f)
  | .single k b => do
    t.remember track pc f
    let start := pc+k.bytes+1
    unless t.branchKnown pc (start-1) (start+b.size) f k do return some #[]
    let entered := t.span pc start f
    let out := normalJoin (some entered) (← t.region track loops start entered b)
    if let some values := out then t.remember track (start+b.size) values
    return out
  | .diamond k w no yes => do
    t.remember track pc f
    let start := pc+k.bytes+1
    let noEnd := start+no.size
    let yesPC := noEnd+w+2
    unless t.branchKnown pc (start-1) yesPC f k do return some #[]
    let entered := t.span pc start f
    let noExit := (← t.region track loops start entered no).map (fun s => t.span noEnd yesPC s)
    t.remember track yesPC entered
    let out := normalJoin noExit (← t.region track loops (yesPC+1) (t.span yesPC (yesPC+1) entered) yes)
    if let some values := out then t.remember track (yesPC+1+yes.size) values
    return out
  | .preLoop test k w body => do
    if loops == 0 || !(k matches .literal _) then return some #[]
    let bodyPC := pc+1+instrBytes test+k.bytes+1
    let testExit := fun head => t.span pc bodyPC head
    let back := fun head => (((t.region false (loops-1) bodyPC (testExit head) body).run' {}).map fun s =>
      t.span (bodyPC+body.size) (bodyPC+body.size+w+2) s).getD head
    let head := (invariant f back).val
    t.remember track pc head
    if track then discard <| t.region true (loops-1) bodyPC (testExit head) body
    return some (testExit head)
  | .postLoop k body => do
    if loops == 0 || !(k matches .literal _) then return some #[]
    let jump := pc+1+body.size
    let round := fun head => ((t.region false (loops-1) (pc+1) (t.span pc (pc+1) head) body).run' {}).map
      (fun s => t.span jump (jump+k.bytes+1) s)
    let head := (invariant f (fun h => (round h).getD h)).val
    t.remember track pc head
    if track then discard <| t.region true (loops-1) (pc+1) (t.span pc (pc+1) head) body
    return round head
  | _ => pure (some #[])

structure OperandEvidence where
  targets : Std.HashMap Nat Nat := {}
  interior : Std.HashMap Nat Entries := {}
  entries : Std.HashMap Nat WordSources := {}
  operands : Std.HashMap Nat WordSource := {}
  arms : Std.HashMap (Nat × Nat) WordSources := {}
  follows : Std.HashMap Nat WordSources := {}

private structure PendingFacts extends OperandEvidence where
  joins : Std.HashMap Nat WordSources := {}
  firstEntries : Std.HashMap Nat WordSources := {}
  backedges : Std.HashMap Nat WordSources := {}
  assumed : Std.HashMap Nat WordSources := {}

private def mergeInto (table : Std.HashMap Nat WordSources) (id : Nat) (s : WordSources) :=
  table.insert id ((table[id]?.map (meet s)).getD s)

private def record (owner : Option Nat) (f : WordSources) : StateM PendingFacts Unit := do
  if let some i := owner then
    modify fun s => {s with joins := mergeInto s.joins i f}

private structure TargetContext where
  t : Transfers
  l : Layout
  publicIds : Std.HashSet Nat
  binders : Std.HashMap Nat Nat
  loops : Std.HashMap Nat WordSources := {}
  propose : Bool := false

private def visit (c : TargetContext) (route : Route) (entry : WordSources) (pending : Option Nat) :
    Nat → StateM PendingFacts Unit
  | 0 => pure ()
  | fuel+1 => do
    match route with
    | .joined => record pending entry
    | .leave binder _ => record c.binders[binder]? entry
    | .back binder _ => modify fun s => {s with backedges := mergeInto s.backedges binder entry}
    | .eof | .label .. => pure ()
    | .placed id =>
      let some p := c.l.nodes[id]? | return
      let some piece := c.t.src.pieces[p.pc]? | return
      let initial := if c.publicIds.contains id then #[] else entry
      let mut f := initial
      if let some binder := p.binder then
        f := c.loops.getD binder (if c.propose then initial else #[])
        modify fun st => {st with
          firstEntries := mergeInto st.firstEntries binder initial
          assumed := st.assumed.insert binder f}
      if c.t.heads.contains p.pc && !f.isEmpty then
        modify fun st => {st with entries := st.entries.insert id f}
      let scope := if p.scope.isSome then some id else pending
      let walk (i : Nat) (r : Route) (f : WordSources) := do
        if !f.isEmpty && (r matches .joined | .back .. | .leave ..) then
          modify fun st => {st with arms := st.arms.insert (id,i) f}
        visit c r f scope fuel
      match piece.exit with
      | .island .. => pure ()
      | .halt =>
        let (_,entries) := (c.t.region true 2 p.pc f piece.body).run {}
        unless entries.isEmpty do modify fun s => {s with interior := s.interior.insert id entries}
      | .table cs _ =>
        let mut stack := f
        let mut pc := p.pc
        let arms := p.arms.toArray
        for (key,i) in cs.toList.zipIdx do
          stack := c.t.span pc (pc+key.size) stack
          if let some arm := arms[i]? then walk i arm stack
          pc := pc+key.size
        if let some arm := arms[cs.size]? then walk cs.size arm stack
      | .fall _ =>
        let (out,entries) := (c.t.region true 2 p.pc f piece.body).run {}
        unless entries.isEmpty do modify fun s => {s with interior := s.interior.insert id entries}
        if let some out := out then
          for (arm,i) in p.arms.zipIdx do walk i arm out
      | e =>
        let site := match e with
          | .openJump j .. | .guard_ j .. | .branch j .. => j
          | _ => piece.endPC-1
        let pre := c.t.span p.pc site f
        if e matches .openJump .. | .guard_ .. then
          if let some origin := lookup pre 0 then
            modify fun s => {s with operands := s.operands.insert id origin}
            if let .literal word := origin then
              modify fun s => {s with targets := s.targets.insert id word.toNat}
        let out := c.t.span site (site+1) pre
        for (arm,i) in p.arms.zipIdx do walk i arm out
      if let some (_,r) := p.follow then
        let joined := (← get).joins.getD id #[]
        if !joined.isEmpty && (r matches .joined | .back .. | .leave ..) then
          modify fun st => {st with follows := st.follows.insert id joined}
        visit c r joined pending fuel

private def run (c : TargetContext) : PendingFacts :=
  let walk : StateM PendingFacts Unit := do
    let fuel := c.l.nodes.size+2
    visit c c.l.root #[] none fuel
    for (_,root) in c.l.entries do visit c root #[] none fuel
  (walk.run {}).2

/-- Check the first entrance and every backedge for each loop occurrence.
    A binder is unique in an admitted layout. A public source entry supplies
    an arbitrary stack even when an inline caller carried additional facts. -/
private def loopChecks (s : PendingFacts) : Bool :=
  s.assumed.toList.all fun (id,guess) =>
    covers (s.firstEntries.getD id #[]) guess && covers (s.backedges.getD id #[]) guess

def Layout.operandEvidence (l : Layout) (src : Source) : OperandEvidence := Id.run do
  let publicIds := l.anchors.foldl (fun ids (_,i) => ids.insert i) ({} : Std.HashSet Nat)
  let binders := Std.HashMap.ofList (l.nodes.toList.zipIdx.filterMap fun (p,i) => p.joinBinder.map (·,i))
  let c : TargetContext := {t := .ofSource src,l,publicIds,binders}
  let mut pass := run {c with propose := true}
  for _ in [:8] do
    if loopChecks pass then return pass.toOperandEvidence
    let next := pass.assumed.fold (fun (m : Std.HashMap Nat WordSources) id guess =>
      m.insert id (meet (meet guess (pass.firstEntries.getD id #[])) (pass.backedges.getD id #[]))) {}
    pass := run {c with loops := next}
  -- No unvalidated hypothesis survives budget exhaustion.
  return (run c).toOperandEvidence

def Layout.provenTargets (l : Layout) (src : Source) : Std.HashMap Nat Nat :=
  (l.operandEvidence src).targets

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
