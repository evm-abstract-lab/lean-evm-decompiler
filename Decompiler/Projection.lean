import Decompiler.Graph.Flow
import Decompiler.Memory.Text
import Decompiler.Memory.Presentation
import Decompiler.Memory.BufferFlow
import Decompiler.Memory.ByteBuilderFacts
import Decompiler.Region
import Decompiler.Simplify
import Decompiler.IR.Mask
import Decompiler.IR.DefUse
import Decompiler.Opcode
import Decompiler.Phi
import Decompiler.Payload
import Decompiler.Reading.WordSources
import Decompiler.BlockArguments
import Decompiler.Reading.Destinations
import Decompiler.Reading.ByteText
import Decompiler.Reading.ScalarViews
import Decompiler.Reading.Finalize
import Decompiler.Reading.FrameDemand
import Decompiler.Reading.NameAliases
import Decompiler.Reading.Profile
import Decompiler.Reading.CaptureValues
import Decompiler.Reading.LayoutCache
import Decompiler.Reading.InvariantCopies
import Decompiler.Reading.SnapshotScope
import Decompiler.Reading.CapturePaths
import Decompiler.Reading.CaptureJoins
import Decompiler.Reading.ByteCanonicalNames
import Decompiler.Reading.ByteCanonicalLocalNames
import Decompiler.Reading.EmptyBranch
import Decompiler.Reading.ValueAvailability

namespace Decompiler.Projection

open EvmSemantics SSA

def stackMove (op : UInt8) : Bool := op == 0x50 || (0x80 ≤ op && op ≤ 0x9f)
def literal (op : UInt8) : Bool := 0x5f ≤ op && op ≤ 0x7f

private def pureWord (op : UInt8) :=
  (Word.unary op).isSome || (Word.binary op).isSome || op == 0x08 || op == 0x09

private def environment (op : UInt8) : Option String :=
  match op with
  | 0x30 => some "address(this)"
  | 0x32 => some "tx.origin"
  | 0x33 => some "msg.sender"
  | 0x34 => some "msg.value"
  | 0x36 => some "evm.calldatasize()"
  | _ => none

structure Incoming where
  source : Nat
  stack : Stack

structure View where
  /-- Reading hypotheses belong to this prepared view. The executable HIR and
      the unrestricted source semantics are never changed by this field. -/
  profile : Reading.Profile := .unrestricted
  flow : IR.DefUse := {}
  /-- The initial projected operands are the stable input to every cleanup
      round. `flow.operationInputs` publishes the final graph and must never
      be projected again: that would drop a discharged branch condition a
      second time or repeatedly append an opaque transfer's implicit tail. -/
  sourceInputs : Option (Std.HashMap Nat (List Ref)) := none
  memoryMode : IR.MemoryMode := .concrete
  memoryWriters : Std.HashSet Nat := {}
  memoryDisplay : MemoryPresentation.Plan := {}
  rows : Std.HashMap Nat Line := {}
  names : Std.HashMap Ref String := {}
  /-- A displayed final cursor can stand for an interior post-loop parameter.
      Keep that identity explicitly; a name string alone cannot tell final
      copy demand which binding the consumer actually reads. -/
  readingAliases : Reading.NameAliases.Table := {}
  regionSources : Std.HashMap Nat Reading.Operand.WordSources := {}
  escapingParams : Std.HashSet Ref := {}
  demanded : Std.HashSet Ref := {}
  /-- Actual source-addressed operands requested by the checked reading
      layout. These uses survive cleanup, so a name required by an occurrence
      cannot be re-inlined immediately before `sourceExpr` reads it. -/
  pinnedWords : Std.HashSet Nat := {}
  /-- A stack-height-changing recurrence cannot be given one context-free
      caller/return wiring. Slots at or beyond this frontier remain explicit
      parameters of their actual source-block visit, rather than growing an
      unbounded chain of synthetic cross-frame phi arguments. -/
  frameBoundaries : Std.HashMap Nat Nat := {}
  incoming : Std.HashMap Nat (Array Incoming) := {}
  jumpStacks : Std.HashMap Nat Stack := {}
  live : Std.HashSet Ref := {}
  depths : Std.HashMap Nat (List Nat) := {}
  /-- Reading-only result demand after replacing physical loops with byte
      producers. `none` retains every original cursor update conservatively. -/
  loopResults : Option (Std.HashMap Nat (List Nat)) := none
  collapsed : Std.HashMap Nat MemoryByteLoops.Summary := {}
  uses : Std.HashMap Ref Nat := {}
  values : Std.HashMap Nat (Expr × Nat) := {}
  locals : Std.HashMap Nat Expr := {}
  /-- Original available declarations survive display pruning, so a later
      proven interface demand can restore its actual source definition. -/
  definitions : Std.HashMap Nat Expr := {}
  /-- Display definitions omitted only after closing the rewritten dependency
      graph. Original executable instructions and their checks are unchanged. -/
  readingDead : Std.HashSet Nat := {}
  readingDeadCaptures : Std.HashSet Nat := {}
  /-- Canonical byte definitions and plans are analysis outputs, shared by
      printing and demand. The original frontend snapshots remain intact so
      every cleanup round starts from the same authoritative input. -/
  readingCaptures : Std.HashMap Nat MemoryBytes.Value := {}
  readingBytePlans : Std.HashMap Nat Reading.LayoutFacts.Plan := {}
  /-- Consumer tables are shared by normalization, demand and emission. A
      cleanup round rebuilds them once from that round's source bindings. -/
  readingScalarNames : Std.HashMap Nat MemoryBytes.ScalarNames.Names := {}
  readingNormalizationLimited : Bool := false
  capturePlacement : Reading.CaptureJoins.Placement := {}
  /-- Ordinary source branches are candidates only. The shared checked set
      below is rebuilt from the current observable statements and real entry
      reads, then consumed by both dependency closure and emission. -/
  controlCandidates : List Reading.EmptyBranch.Candidate := []
  emptyBranches : Std.HashSet Nat := {}
  /-- Scalar forwarding slots are required only by surviving actual loads or
      legacy word operands. A store target cannot demand its own slot. -/
  readingSlots : Option (Std.HashSet Nat) := none
  finalizeReport : Reading.Finalize.Report := {}
  /-- A failed reading-only closure selects the complete physical listing.
      No partially collapsed byte plan is printed on this path. -/
  readingFallback : Bool := false
  dischargedTargets : Std.HashSet Nat := {}
  /-- Nullary samples whose sole printed use is at a checked source position.
      The expression stays an SSA reference to the original checkpoint;
      this set only selects its reading spelling. -/
  inlineSamples : Std.HashSet Nat := {}
  sourceLabels : Bool := true
  edgeMoves : Bool := false
  /-- The actual document carries typed reads and parallel-copy fields until
      post-substitution demand is closed. Stand-alone low-level formatters
      keep their ordinary spelling unless this transport is requested. -/
  trackCopies : Bool := false
  formalInputs : Bool := false
  nextValue : Nat := 1
  selected : Option (Nat × List Nat) := none
  assigned : Option Nat := none
  arrival : Option (Nat × Nat) := none
  arguments : Std.HashMap Nat Expr := {}
  sources : Std.HashMap Ref Expr := {}
  bindings : Std.HashMap Ref Expr := {}
  owners : Std.HashMap Nat Nat := {}
  blockEnds : Std.HashMap Nat Nat := {}
  hashInputs : Std.HashMap Nat (List (IR.Flow.Operand ⊕ Expr)) := {}
  allLive : Bool := false
  payloadCases : Std.HashMap Nat (List (List UInt8)) := {}

/-- The authoritative operand snapshot. A final use graph is an output of
    rewriting this snapshot, never the next round's replacement for it. -/
def View.sourceOperationInputs (v : View) : Std.HashMap Nat (List Ref) :=
  v.sourceInputs.getD v.flow.operationInputs

def View.sourceBoundary (v : View) (pc depth : Nat) : Bool :=
  (v.frameBoundaries[pc]?).any (· ≤ depth)

/-- A collapsed loop's exit stack names its already updated header tuple.
    Resolve that admitted interface identity before demand or formatting,
    rather than keeping an unmaterialized exit alive through a string alias.
    Source PCs strictly decrease along these aliases, including consecutive
    collapsed loops, so normalization has no budget-dependent result. -/
def View.entryOrigin (v : View) (pc : Nat) : Nat :=
  match v.collapsed.toList.find? (fun (_,summary) => summary.exitPC == pc) with
  | none => pc
  | some (_,summary) => if _older : summary.header < pc then
      v.entryOrigin summary.header else pc
termination_by pc

theorem View.entryOrigin_alias (v : View) (pc key : Nat) (summary : MemoryByteLoops.Summary)
    (found : v.collapsed.toList.find? (fun (_,s) => s.exitPC == pc) = some (key,summary))
    (older : summary.header < pc) :
    v.entryOrigin pc = v.entryOrigin summary.header := by
  rw [View.entryOrigin]
  simp [found,older]

theorem View.entryOrigin_idempotent (v : View) (pc : Nat) :
    v.entryOrigin (v.entryOrigin pc) = v.entryOrigin pc := by
  induction pc using Nat.strongRecOn with
  | ind pc ih =>
    cases found : v.collapsed.toList.find? (fun (_,s) => s.exitPC == pc) with
    | none =>
      have fixed : v.entryOrigin pc = pc := by rw [View.entryOrigin]; simp [found]
      simp only [fixed]
    | some pair =>
      obtain ⟨key,summary⟩ := pair
      by_cases older : summary.header < pc
      · rw [v.entryOrigin_alias pc key summary found older]
        exact ih summary.header older
      · have fixed : v.entryOrigin pc = pc := by rw [View.entryOrigin]; simp [found,older]
        simp only [fixed]

/-- Loop-interface normalization changes the block identity, never its slot
    or a sampled word producer. Every reading consumer uses this same map. -/
def View.entryRef (v : View) : Ref → Ref
  | .entry pc depth => .entry (v.entryOrigin pc) depth
  | ref => ref

theorem View.entryRef_word (v : View) (pc : Nat) :
    v.entryRef (.word pc) = .word pc := rfl

theorem View.entryRef_slot (v : View) (pc depth : Nat) :
    v.entryRef (.entry pc depth) = .entry (v.entryOrigin pc) depth := rfl

theorem View.entryRef_idempotent (v : View) (ref : Ref) :
    v.entryRef (v.entryRef ref) = v.entryRef ref := by
  cases ref <;> simp [View.entryRef,View.entryOrigin_idempotent]

def View.readEntry (v : View) (pc depth : Nat) : Nat × Nat :=
  let target := Reading.NameAliases.resolve v.readingAliases (v.entryOrigin pc,depth)
  (v.entryOrigin target.1,target.2)

/-- Display identity is separate from the source expression's environment.
    Both the bare name and the typed read marker use this exact identity. -/
def View.readRef (v : View) : Ref → Ref
  | .entry pc depth =>
    let target := v.readEntry pc depth
    .entry target.1 target.2
  | .word pc => .word pc

theorem View.readRef_word (v : View) (pc : Nat) : v.readRef (.word pc) = .word pc := rfl

/-- This premise describes the admitted post-loop reading environment. It
    does not assert that an original pre-loop parameter already holds its
    final cursor. Atomic copy classification below rejects such aliases. -/
theorem View.readRef_eval (v : View) (env : Ref → UInt256) (ref : Ref)
    (agree : ∀ key target : Reading.NameAliases.Entry, v.readingAliases[key]? = some target →
      env (.entry (v.entryOrigin target.1) target.2) = env (.entry key.1 key.2)) :
    env (v.readRef ref) = env (v.entryRef ref) := by
  cases ref with
  | word pc => rfl
  | entry pc depth =>
    cases found : v.readingAliases[(v.entryOrigin pc,depth)]? with
    | none => simp [View.readRef,View.readEntry,Reading.NameAliases.resolve,
        found,View.entryRef,View.entryOrigin_idempotent]
    | some target =>
      simpa [View.readRef,View.readEntry,Reading.NameAliases.resolve,found,View.entryRef] using
        agree (v.entryOrigin pc,depth) target found

/-- Rebase every alias when collapsed-exit canonicalization changes. The
    flattened table keeps earlier interior aliases pointing at the newest
    canonical cursor, including aliases established by an earlier loop. -/
def View.rebaseReadingAliases (v : View) : View :=
  {v with
    readingAliases := Reading.NameAliases.rebase v.readingAliases
      (fun key => (v.entryOrigin key.1,key.2))}

def View.withReadingAlias (v : View) (source target : Ref) : View :=
  match source,target with
  | .entry fromPC fromDepth,.entry toPC toDepth =>
    {v with
      readingAliases := Reading.NameAliases.bind v.readingAliases
        (v.entryOrigin fromPC,fromDepth) (v.entryOrigin toPC,toDepth)}
  | _,_ => v

def View.normalizeEntries (v : View) (expression : Expr) : Expr :=
  expression.substitute fun ref => some (.ref (v.entryRef ref))

/-- This is a reading-environment contract at the collapsed loop's exit:
    aliases agree with the already updated header tuple. It is not a claim
    that the original pre-loop SSA valuation already contains final cursors.
    No source sample is changed or re-evaluated by the substitution. -/
theorem View.normalizeEntries_eval (v : View) (env : Ref → UInt256) (expression : Expr)
    (agree : ∀ pc depth, env (.entry (v.entryOrigin pc) depth) = env (.entry pc depth)) :
    (v.normalizeEntries expression).eval env = expression.eval env := by
  apply Expr.substitute_sound env _ _ expression
  intro ref value found
  cases found
  cases ref with
  | word pc => rfl
  | entry pc depth =>
    simpa [Expr.eval,View.entryRef] using congrArg some (agree pc depth)

/-- A historical name is usable only while its actual block interface still
    exists. Otherwise the typed parameter must reach argument-demand closure
    instead of hiding an unmaterialized slot behind an old display name. -/
def View.entryName? (v : View) (pc depth : Nat) : Option String :=
  if v.sourceBoundary pc depth then none
  else if (v.depths.getD pc []).contains depth then v.names[Ref.entry pc depth]?
  else none

theorem View.entryName?_materialized (v : View) (pc depth : Nat) (name : String)
    (named : v.entryName? pc depth = some name) :
    v.sourceBoundary pc depth = false ∧ (v.depths.getD pc []).contains depth = true := by
  unfold View.entryName? at named
  split at named
  · cases named
  next notBoundary =>
    split at named
    next present => exact ⟨Bool.eq_false_iff.mpr notBoundary,present⟩
    · cases named

/-- A named entry read after this occurrence's substitutions expire needs
    its real entry assignment. This does not forbid substituting a known
    value inside the occurrence; declarations and substitutions are separate. -/
def View.captureEntry (v : View) (pc depth : Nat) : Bool :=
  (v.entryName? pc depth).isSome && v.escapingParams.contains (.entry pc depth)

/-- A local replacement may suppress an ordinary argument assignment, but
    never the capture read after that replacement's scope ends. Entry rows,
    edge moves and shared joins use this same decision. -/
def View.needsEntryBinding (v : View) (pc depth : Nat) (substituted : Bool) : Bool :=
  !v.sourceBoundary pc depth && (!substituted || v.captureEntry pc depth)

theorem View.needsEntryBinding_capture (v : View) (pc depth : Nat) (substituted : Bool)
    (capture : v.captureEntry pc depth = true) :
    v.needsEntryBinding pc depth substituted = true := by
  cases named : v.entryName? pc depth with
  | none => simp [View.captureEntry,named] at capture
  | some name =>
    have materialized := v.entryName?_materialized pc depth name named
    simp [View.needsEntryBinding,materialized.1,capture]

def View.memoryRule (v : View) (pc : Nat) : IR.Flow.Rule :=
  if v.memoryDisplay.aligned then v.memoryMode.ruleAt pc else {}

def View.scalarStore (v : View) (pc : Nat) : Option Nat := do
  let slot ← v.memoryDisplay.stores[pc]?
  guard ((v.readingSlots.map (·.contains slot)).getD true)
  return slot

def View.captureName (v : View) (pc : Nat) : String :=
  s!"bytes{v.capturePlacement.targets.getD pc pc}"

def expr (v : View) (r : Ref) : Expr :=
  match r with
  | .word pc => (v.values[pc]?.map (·.1)).getD (.ref r)
  | .entry .. => .ref (v.entryRef r)

private def predecessors (img : Graph.Image) (cases : Std.HashMap Nat (List Nat)) :
    Std.HashMap Nat (Array Incoming) := Id.run do
  let mut result : Std.HashMap Nat (Array Incoming) := {}
  for b in img.blocks do
    let some last := b.lines.back? | continue
    let op := last.instruction.opcode
    let mut targets := []
    if op == 0x56 || op == 0x57 then
      if let some (_,d) := b.literal? then
        if img.labels.contains d then targets := [d]
      else targets := (cases.getD last.pc []).filter img.labels.contains
    if op == 0x57 || !boundaryAfter last.instruction then
      if img.blockIndex.contains b.nextPC then targets := b.nextPC :: targets
    for d in targets.eraseDups do
      result := result.insert d ((result.getD d #[]).push ⟨last.pc,b.exitStack⟩)
  return result

/-- Trace demanded words backward through their producers and the incoming
    stack arguments. Omitted/unlisted predecessors still use the actual stack. -/
private def demand (v : View) (lines : Array Line) (discharged : Std.HashSet Nat) : View := Id.run do
  let mut work := []
  for l in lines do
    let op := l.instruction.opcode
    if !stackMove op && !literal op && !pureWord op && (environment op).isNone then
      if let some inputs := if v.flow.enabled then v.flow.operationInputs[l.pc]? else none then
        -- DefUse already removed replaced memory operands and reconciled
        -- a physical store RHS with the byte capture that evaluates it.
        -- Re-adding either here would revive the same false multiple use.
        -- A discharged JUMP/JUMPI target is the first input in this graph.
        work := (if discharged.contains l.pc then inputs.drop 1 else inputs) ++ work
      else
        let omitted := v.memoryDisplay.omitInputs l.pc op
        work := (l.inputs.zipIdx.filterMap fun (ref,k) =>
          if omitted.contains k || (discharged.contains l.pc && k == 0) then none
          else some ref) ++ v.memoryDisplay.contentUsesWithRows l.pc (v.rows[·]?) ++ work
  let mut v := v
  for _ in [:64*lines.size+1024] do
    let r :: rest := work | return v
    work := rest
    v := {v with uses := v.uses.insert r (v.uses.getD r 0 + 1)}
    if v.live.contains r then continue
    v := {v with live := v.live.insert r}
    match r with
    | .word pc =>
      if let some line := v.rows[pc]? then
        if let some original := v.flow.copies[pc]? then work := original :: work
        else if pureWord line.instruction.opcode then
          work := (if v.flow.enabled then v.flow.operationInputs.getD pc line.inputs
            else line.inputs) ++ work
    | .entry pc d =>
      if d < 1024 then
        v := {v with depths := v.depths.insert pc (d :: v.depths.getD pc [])}
        let entries := v.incoming.getD pc #[]
        if entries.size > 128 then v := {v with allLive := true}
        for incoming in entries.extract 0 128 do
          let arg := incoming.stack.peek d
          if arg matches .word _ then work := arg :: work
  return {v with allLive := v.allLive || !work.isEmpty}

/-- A word relayed through many block entries first leaves its defining block
    in the finite, explicit stack prefix. Keep those definitions and their
    local dependencies available without following stack-shifting cycles.
    Later rendering can demand additional entry slots, so this availability
    includes conservative interface words whose physical memory use was
    replaced by a byte value. CALLDATALOAD and canonical copy sources need
    the same treatment as pure arithmetic. -/
private def keepExportedWords (img : Graph.Image) (flow : IR.DefUse)
    (live : Std.HashSet Ref) : Std.HashSet Ref := Id.run do
  let mut needed := live
  for block in img.blocks do
    let some last := block.lines.back? | continue
    if SSA.boundaryAfter last.instruction && ![0x56,0x57].contains last.instruction.opcode then continue
    for r in block.exitStack.words do
      if r matches .word _ then needed := needed.insert r
    for line in block.lines.reverse do
      if needed.contains (.word line.pc) then
        let inputs := match flow.copies[line.pc]? with
          | some ref => [ref]
          | none => if IR.DefUse.immutable line.instruction.opcode then line.inputs else []
        for r in inputs do
          if r matches .word _ then needed := needed.insert r
  return needed

private def Expr.entryRefs : Expr → List Ref
  | .ref r@(.entry ..) => [r]
  | .ref _ | .lit _ | .sampledHash _ => []
  | .unary _ a | .sampledUnary _ _ a => Expr.entryRefs a
  | .binary _ a b => Expr.entryRefs a ++ Expr.entryRefs b
  | .ternary _ a b c => Expr.entryRefs a ++ Expr.entryRefs b ++ Expr.entryRefs c

/-- Source entries that a later block can read after local substitutions have
    gone out of scope. Terminal blocks export no words. -/
private def escaping (v : View) (img : Graph.Image) : Std.HashSet Ref := Id.run do
  let mut used := {}
  for b in img.blocks do
    let some last := b.lines.back? | continue
    if SSA.boundaryAfter last.instruction && ![0x56,0x57].contains last.instruction.opcode then continue
    for d in v.depths.getD b.pc [] do
      if b.exitStack.skipped ≤ d then used := used.insert (Ref.entry b.pc d)
    for ref in b.exitStack.words do
      for input in Expr.entryRefs (expr v ref) do used := used.insert input
  return used

/-- Discharge a conservative live-out mark only when the physical stack
    wiring shows that every remaining copy is discarded before any use.
    Inspect actual literal successors, never guessed jump targets. Unknown
    destinations, backedges, another branch, or the scan budget retain the
    binding. A terminal is safe only after checking its input operands.

    This small reading check handles a common pattern: DUP a return-data
    size for a bounds guard, then POP the spare on success and REVERT with
    unrelated operands on failure. A global def-use budget may otherwise
    conservatively export that spare even though neither arm reads it. -/
private def discardedOnExit (v : View) (img : Graph.Image) (producer : Nat) : Bool := Id.run do
  let some owner := v.owners[producer]? | return false
  let some block := img.blockIndex[owner]?.bind (img.blocks[·]?) | return false
  let sampled (r : Ref) := v.flow.original r == .word producer
  if !block.exitStack.words.any sampled then return true
  let some last := block.lines.back? | return false
  if (HaltOp.decode? last.instruction.opcode).isSome then return true
  let mut successors := []
  if last.instruction.opcode == 0x56 || last.instruction.opcode == 0x57 then
    let some (_,target) := block.literal? | return false
    if img.labels.contains target then successors := [target]
    if last.instruction.opcode == 0x57 then successors := block.nextPC :: successors
  else successors := [block.nextPC]
  for target in successors do
    -- Falling past the image terminates the frame. A missing interior
    -- block, however, is not evidence that the outgoing value is dead.
    if target ≥ img.offsets.back! then continue
    if target ≤ last.pc then return false
    let some next := img.blockIndex[target]?.bind (img.blocks[·]?) | return false
    let mut stack := block.exitStack
    let mut discarded := false
    for line in next.lines.toList.take 64 do
      let (actual,after) := SSA.bind line.pc stack line.instruction
      let op := line.instruction.opcode
      if !stackMove op && actual.inputs.any sampled then return false
      stack := after
      if !stack.words.any sampled || (HaltOp.decode? op).isSome then
        discarded := true
        break
      if op == 0x56 || op == 0x57 then break
    if !discarded then return false
  return true

/-- Inline a nullary sample only at a consumer that preserves its sampling
    position. GAS needs physical adjacency, including invisible PUSH/POP
    instructions. RETURNDATASIZE may cross ordinary instructions in the same
    block, but never a CALL/CREATE or an edge. Follow single-use expressions
    to their final consumer: checking only the first arithmetic use could
    otherwise move a sample beyond a later state change.

    This is reading metadata only. No instruction or gas checkpoint is
    removed from the executable HIR or its optimized execution plan. -/
private def inlineNullarySamples (v : View) (lines : Array Line) (img : Graph.Image) : View := Id.run do
  if !v.flow.enabled then return v
  let mut samples := v.inlineSamples
  for line in lines do
    let op := line.instruction.opcode
    if op != 0x5a && op != 0x3d then continue
    if v.flow.localUses.getD line.pc 0 != 1 || v.flow.captured.contains line.pc then continue
    if v.flow.liveOut.contains line.pc && !discardedOnExit v img line.pc then continue
    -- This is the same projected operand graph that established the count
    -- above. Physical operands can include an already removed memory
    -- address, or omit a new byte query's scalar dependency.
    let some consumer := v.flow.localConsumer[line.pc]? | continue
    let mut finalUse := consumer
    let mut complete := false
    for _ in [:lines.size+1] do
      let some next := v.flow.single[finalUse]? | complete := true; break
      if next ≤ finalUse then break
      finalUse := next
    -- `edgeSingle` can defer an exported pure expression without adding a
    -- `flow.single` edge. If this apparent endpoint is itself substituted,
    -- its real textual use may be in a successor block. Keep the sample;
    -- the same-block policy must cover that second inlining mechanism too.
    if !complete || v.values.contains finalUse || finalUse ≤ line.pc ||
        v.owners[line.pc]? != v.owners[consumer]? ||
        v.owners[line.pc]? != v.owners[finalUse]? then continue
    if op == 0x5a then
      if consumer != line.pc+line.instruction.size || finalUse != consumer then continue
    else if lines.any (fun other => line.pc < other.pc && other.pc < finalUse &&
        [0xf0,0xf1,0xf2,0xf4,0xf5,0xfa].contains other.instruction.opcode) then continue
    samples := samples.insert line.pc
  return {v with inlineSamples := samples}

private def buildInitial (tree : Region) (lines : Array Line) (placed : Graph.Hints := {})
    (discharged : Std.HashSet Nat := {}) (mode : IR.MemoryMode := .concrete) (flow : IR.DefUse := {})
    (ranges : Option MemoryRangeFlow.Plan := none)
    (display : Option (MemoryPresentation.Plan × IR.DefUse) := none) : View := Id.run do
  let code := lines.map (·.instruction)
  let start := (lines[0]?.map (·.pc)).getD 0
  let source : ByteArray := ⟨(code.toList.flatMap Instr.encode).toArray⟩
  let img := Graph.indexAt start source code.toList
  let (memoryDisplay,flow) := match display with
    | some prepared => prepared
    | none =>
      let buffers := MemoryBuffer.analyze tree source lines ranges
      let content := MemoryBytes.analyze tree source lines ranges
      let plan := MemoryPresentation.build source lines mode ranges buffers content
      (plan,plan.flow source lines mode flow)
  let cases := Std.HashMap.ofList (((tree.encode start).map (·.dispatch.toList) |>.getD []).map fun (pc,d) => (pc,d.targets))
  let cases := placed.fold (fun acc pc xs => acc.insert pc ((acc.getD pc [] ++ xs).eraseDups)) cases
  let mut v : View := {
    flow
    sourceInputs := some flow.operationInputs
    memoryMode := mode
    memoryDisplay
    memoryWriters := mode.writers
    incoming := predecessors img cases
    payloadCases := Std.HashMap.ofList tree.payloads
    controlCandidates := Reading.EmptyBranch.candidates start tree
    dischargedTargets := discharged}
  for b in img.blocks do
    v := {v with blockEnds := v.blockEnds.insert b.pc b.nextPC}
    if let some last := b.lines.back? then
      if [0x56,0x57].contains last.instruction.opcode then
        v := {v with jumpStacks := v.jumpStacks.insert last.pc b.exitStack}
    for l in b.lines do v := {v with owners := v.owners.insert l.pc b.pc}
  for line in lines do v := {v with rows := v.rows.insert line.pc line}
  v := demand v lines discharged
  let interfaceWords := keepExportedWords img flow {}
  -- The rewritten operation-use graph may discard an address calculation
  -- while a conservative block/loop interface still carries its value.
  -- Such an interface must have an expression or a source binding. Revive
  -- only its explicit exported producers and their local dependency closure,
  -- rather than restoring all removed raw memory operands. This also covers
  -- interfaces requested by a later `emitArguments` rendering round.
  let mut revived : Std.HashSet Ref := {}
  let mut dead := flow.dead
  for ref in interfaceWords.toList do
    if let .word pc := ref then
      if dead.contains pc then revived := revived.insert ref
      dead := dead.erase pc
  -- Restoring an interface producer can add a use of an otherwise inlined
  -- sample. Close only these newly restored roots, then retain their sample
  -- leaves at their original source sites. Without this step, a restored
  -- address expression could re-evaluate an SLOAD after a later SSTORE.
  for line in lines.reverse do
    if revived.contains (.word line.pc) then
      let inputs := match flow.copies[line.pc]? with
        | some ref => [ref]
        | none => if IR.DefUse.immutable line.instruction.opcode then line.inputs else []
      for ref in inputs do
        if ref matches .word _ then revived := revived.insert ref
  let mut flow := {flow with dead}
  for ref in revived.toList do
    if let .word pc := ref then
      if let some row := v.rows[pc]? then
        if !pureWord row.instruction.opcode && !literal row.instruction.opcode then
          flow := {flow with single := flow.single.erase pc,captured := flow.captured.insert pc}
  v := {v with flow,live := interfaceWords.fold (fun live ref => live.insert ref) v.live}
  for l in lines do
    let opc := l.instruction.opcode
    let rule := v.memoryRule l.pc
    -- These identities were joined over every reached incoming state and
    -- published only after the byte frontend closed. Their source samples
    -- are pinned by Plan.flow; reusing the value therefore never repeats an
    -- SLOAD across effects or reconstructs a value from a different epoch.
    if let some alias := v.memoryDisplay.content.scalarAliases[l.pc]? then
      match alias with
      | .lit _ =>
        v := {v with values := v.values.insert l.pc (alias,1)}
        continue
      | .ref ref@(.word _) =>
        v := {v with values := v.values.insert l.pc (expr v (flow.original ref),1)}
        continue
      | _ => pure ()
    if v.memoryDisplay.content.loads.contains l.pc then continue
    if let some rhs := flow.copies[l.pc]? then
      if !flow.liveOut.contains l.pc then
        v := {v with values := v.values.insert l.pc (expr v rhs,1)}
        continue
    let deadHere := flow.enabled && flow.dead.contains l.pc
    if opc == 0x20 && flow.single.contains l.pc then
      if let some ops := rule.bytes then
        let refs := flow.byteRefs.getD l.pc []
        let parts := ops.zipIdx.map fun (op,k) => match refs[k]?.join with
          | some ref => Sum.inr (expr v ref)
          | none => Sum.inl op
        v := {v with hashInputs := v.hashInputs.insert l.pc parts,values := v.values.insert l.pc (.sampledHash l.pc,1)}
        continue
    if (opc == 0x35 || IR.DefUse.ordered opc) && flow.single.contains l.pc then
      if let [r] := l.inputs then
        v := {v with values := v.values.insert l.pc (.sampledUnary l.pc opc (expr v r),2)}
        continue
    if pureWord opc || opc == 0x51 then
      if let some w := rule.word then
        if let .literal n := w then v := {v with values := v.values.insert l.pc (.lit n,1)}
        continue
    if literal opc then
      v := {v with values := v.values.insert l.pc (.lit (UInt256.ofNat l.instruction.pushedValue),1)}
    else if pureWord opc && (v.allLive || v.live.contains (.word l.pc)) && !deadHere then
      let args := l.inputs.map (expr v)
      let cost := 1 + l.inputs.foldl (fun n r => n + match r with
        | .word pc => (v.values[pc]?.map (·.2)).getD 1
        | _ => 1) 0
      let e := match args with
        | [a] => (Expr.reduceUnary opc a).val
        | [a,b] => (Expr.reduceBinary opc a b).val
        | [a,b,c] => Expr.foldTernary opc a b c
        | _ => Expr.ref (.word l.pc)
      let rec orderedSampleOK : Nat → Nat → Expr → Bool
        | 0,_,_ => false
        | _+1,_,(.ref _) | _+1,_,(.lit _) => true
        | n+1,limit,(.sampledHash pc) =>
          (v.hashInputs[pc]?.getD []).all fun
            | .inl _ => true
            | .inr a => orderedSampleOK n limit a
        | n+1,limit,(.sampledUnary site op a) =>
          (!IR.DefUse.ordered op || limit ≤ site) && orderedSampleOK n limit a
        | n+1,limit,(.unary _ a) => orderedSampleOK n limit a
        | n+1,limit,(.binary _ a b) => orderedSampleOK n limit a && orderedSampleOK n limit b
        | n+1,limit,(.ternary _ a b c) =>
          orderedSampleOK n limit a && orderedSampleOK n limit b && orderedSampleOK n limit c
      let ownerEffect := (v.owners[l.pc]?.bind (flow.blockEffect[·]?)).getD 0
      let edgeSingle := !v.allLive && cost ≤ 12 && v.uses.getD (.word l.pc) 0 ≤ 1 &&
        flow.localUses.getD l.pc 0 == 0 && flow.exportUses.getD l.pc 0 ≤ 1 && !flow.captured.contains l.pc &&
        orderedSampleOK (v.hashInputs.size + 16) ownerEffect e
      if let .lit _ := e then v := {v with values := v.values.insert l.pc (e,1)}
      else if (if flow.enabled then flow.single.contains l.pc || edgeSingle else !v.allLive && cost ≤ 12 && v.uses.getD (.word l.pc) 0 ≤ 1) then
        v := {v with values := v.values.insert l.pc (e,cost)}
      else v := {v with locals := v.locals.insert l.pc e}
  return inlineNullarySamples {v with escapingParams := escaping v img} lines img

/-- Name block arguments from actual operand uses. Conflicting roles keep
    their source name. Number equal roles in physical order across the image. -/
def View.withReadingNames (v : View) (lines : Array Line) : View := Id.run do
  let mut roles : Std.HashMap Ref (Option String) := {}
  let add (roles : Std.HashMap Ref (Option String)) (r : Option Ref) (name : String) := Id.run do
    let some ref@(.entry ..) := r | return roles
    if let some previous := roles[ref]? then
      return if previous == some name then roles else roles.insert ref none
    return roles.insert ref (some name)
  for row in lines do
    let opc := row.instruction.opcode
    let a := row.inputs[0]?
    if opc == 0xf3 || opc == 0xfd then
      let role := if opc == 0xf3 then "return" else "revert"
      roles := add roles a (role ++ "Offset")
      roles := add roles row.inputs[1]? (role ++ "Size")
      if let some (Ref.word producer) := row.inputs[1]? then
        if let some sub := v.rows[producer]? then
          -- RETURN(base, SUB(end, base)) names the exclusive end offset.
          if sub.instruction.opcode == 0x03 && a.isSome && sub.inputs[1]? == a then
            roles := add roles sub.inputs[0]? (role ++ "End")
    else if opc == 0x56 || opc == 0x57 then roles := add roles a "jumpTarget"
    else if [0x51,0x52,0x53].contains opc then roles := add roles a "memoryOffset"
    else if opc == 0x54 || opc == 0x55 then roles := add roles a "storageKey"
  let mut names := {}
  let mut next : Std.HashMap String Nat := {}
  for row in lines do
    for depth in (v.depths.getD row.pc []).mergeSort do
      if v.sourceBoundary row.pc depth then continue
      let ref := Ref.entry row.pc depth
      let incoming := v.incoming.getD row.pc #[]
      let merge := incoming[0]?.any fun e =>
        incoming.any (fun other => expr v (other.stack.peek depth) != expr v (e.stack.peek depth))
      let name := (roles[ref]?).join <|> (if merge || !v.escapingParams.contains ref then some "local" else none)
      if let some stem := name then
        let i := next.getD stem 0 + 1
        next := next.insert stem i
        names := names.insert ref (if i == 1 && stem != "local" then stem else stem ++ toString i)
  -- A recognized header expression carries a useful data role. Names still
  -- identify the actual producers; recognizing a representation never
  -- assumes a particular storage slot or an initialized contract state.
  for (pc,value) in v.locals.toList do
    if let some head := Reading.ScalarViews.packedLength? value then
      names := names.insert (.word pc) s!"length{pc}"
      if let .ref (.word producer) := head then
        names := names.insert (.word producer) s!"storageHead{producer}"
  for (pc,value) in v.locals.toList do
    if let .binary 4 (.binary 1 left right) (.lit divisor) := value then
      if divisor == 32 then
        let length := if left == .lit 31 then some right
          else if right == .lit 31 then some left else none
        if let some (.ref ref) := length then
          if (names[ref]?).any (·.startsWith "length") then
            names := names.insert (.word pc) s!"wordCount{pc}"
  for (pc,value) in v.locals.toList do
    if let .binary 2 left right := value then
      let count := if left == .lit 32 then some right
        else if right == .lit 32 then some left else none
      if let some (.ref ref) := count then
        if (names[ref]?).any (·.startsWith "wordCount") then
          names := names.insert (.word pc) s!"paddedLength{pc}"
  return {v with names}

def entryParam (v : View) (pc d : Nat) : String :=
  if v.edgeMoves || v.formalInputs then (BlockArguments.Parameter.mk (.block pc) d).mark else s!"in@{pc}[{d}]"

def opcodeParam (v : View) (pc d : Nat) : String :=
  if v.edgeMoves || v.formalInputs then (BlockArguments.Parameter.mk (.instruction pc) d).mark else s!"stack@{pc}[{d}]"

def refNameBare (v : View) : Ref → String
  | .entry b d =>
      let (origin,depth) := v.readEntry b d
      (v.entryName? origin depth).getD (entryParam v origin depth)
  | .word pc => Id.run do
    if let some name := v.names[Ref.word pc]? then return name
    if let some w := (v.memoryRule pc).word then
      unless w matches .argument _ do return w.text
    return ((v.rows[pc]?).bind fun l => environment l.instruction.opcode).getD s!"v{pc}"

/-- Only an actual named entry read contributes to copy demand. A definition
    uses `refNameBare`; an unresolved source formal retains its existing typed
    parameter identity instead of being mistaken for a removable local copy. -/
def refName (v : View) (ref : Ref) : String :=
  let name := refNameBare v ref
  if v.trackCopies then
    match v.readRef ref with
    | normalized@(.entry pc depth) =>
      if (v.entryName? pc depth).isSome then Reading.CopyText.readMark normalized name else name
    | .word _ => name
  else name

private def numeral (v : UInt256) : String :=
  if v.toNat < 10 then toString v.toNat else "0x" ++ (String.ofList (Nat.toDigits 16 v.toNat)).toLower

private partial def printWith (v : View) (hash : Nat → String) (value : Expr) : String :=
  if let some header := Reading.ScalarViews.packedLength? value then
    let head := printWith v hash header
    "((" ++ head ++ " & 1) == 0 ? ((" ++ head ++ " & 0xff) / 2) : (" ++ head ++ " / 2))"
  else match value with
  | .ref r => match r with
    | .word pc =>
      if v.inlineSamples.contains pc then
        match v.memoryDisplay.content.returnDataSizes[pc]? with
        | some site => s!"uint256(length(returndata{site}))"
        | none => "evm." ++ ((v.rows[pc]?).map (fun l => (instrName l.instruction).toLower)).getD "sample" ++ "()"
      else refName v r
    | _ => refName v r
  | .lit n => numeral n
  | .sampledHash site => hash site
  | .sampledUnary _ op a => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++ printWith v hash a ++ ")"
  | .unary op a =>
    if op == 0x15 then "iszero(" ++ printWith v hash a ++ ")"
    else (instrName ⟨op,[]⟩).toLower ++ "(" ++ printWith v hash a ++ ")"
  | .binary op a b =>
    let x := printWith v hash a
    let y := printWith v hash b
    let infixOp : Option String := match op with
      | 0x01 => some "+" | 0x02 => some "*" | 0x03 => some "-"
      | 0x10 => some "<" | 0x11 => some ">" | 0x14 => some "=="
      | 0x16 => some "&" | 0x17 => some "|" | 0x18 => some "^"
      | _ => none
    match infixOp with
    | some sym => "(" ++ x ++ " " ++ sym ++ " " ++ y ++ ")"
    | none => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++ x ++ ", " ++ y ++ ")"
  | .ternary op a b c => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++
      String.intercalate ", " [printWith v hash a,printWith v hash b,printWith v hash c] ++ ")"

/-- Pin a pure producer only if an occurrence actually needs to refer to its
    result later. Loads and CALLs already have one source-addressed binding. -/
def View.pinWord (v : View) (pc : Nat) : View :=
  let keep (p : Nat) (view : View) :=
    {view with pinnedWords := view.pinnedWords.insert p}
  let rec go : Nat → Nat → View
    | 0,_ => v
    | n+1,p => match v.value…25092 tokens truncated… v → ArgumentResult prepare emit
  | 0,round,v,document,emitted =>
    if BlockArguments.copyFailed document then copyRefusal prepare emit v round else {
      view := v
      document
      report := {
        limited := true
        rounds := round
        unresolved := max v.finalizeReport.unresolved (BlockArguments.parameters document).size}
      emitted
      checked := by intro impossible; cases impossible
      prepared := by intro impossible; cases impossible }
  | fuel+1,round,v,document,emitted => Id.run do
    if BlockArguments.copyFailed document then return copyRefusal prepare emit v round
    let missing := BlockArguments.parameters document
    let advance (view : View) := Id.run do
      let nextDocument := emit view
      return closeArgumentsLoop prepare emit fuel (round+1) view nextDocument rfl
    match checked : v.demandArguments missing with
    | none =>
      let next := prepare v
      if stable : next.sameFinalRelations v = true then
        return {
          view := v
          document
          report := {
            status := v.finalizeReport.status
            limited := v.finalizeReport.limited || missing.size != 0
            rounds := round+1
            unresolved := max v.finalizeReport.unresolved missing.size}
          emitted
          checked := fun _ => checked
          prepared := fun _ => stable }
      else advance next
    | some next => advance (prepare next)

/-- Actual formal-demand closure, independent of missing-set cardinality. A
    newly discovered relay can replace one formal by another without decreasing
    that cardinality. Continue until the structural demand state stops changing;
    exhaustion is reported separately and leaves explicit source parameters.
    Fragments carry typed Parameter markers, never parsed variable spellings. -/
def View.closeArguments (initial : View) (emit : View → Array BlockArguments.Fragment)
    (budget : Nat := 0) (prepare : View → View := fun current => current.finalize) :
    ArgumentResult prepare emit := Id.run do
  let budget := if budget == 0 then min 65536 (4*initial.rows.size+1024) else budget
  let view := prepare initial
  let document := emit view
  return closeArgumentsLoop prepare emit budget 0 view document rfl

def View.emitArguments (v : View) (emit : View → Array BlockArguments.Fragment)
    (prepare : View → View := fun current => current.finalize) : String :=
  let annotated := {v with trackCopies := true}
  BlockArguments.finish (annotated.closeArguments emit (prepare := prepare)).document

end Decompiler.Projection
