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
import Decompiler.Reading.ConstantBytes
import Decompiler.Reading.ByteText
import Decompiler.Reading.ScalarViews
import Decompiler.Reading.Finalize
import Decompiler.Reading.FrameDemand
import Decompiler.Reading.NameAliases
import Decompiler.Reading.Profile
import Decompiler.Reading.CaptureValues
import Decompiler.Reading.ScalarCopies
import Decompiler.Reading.LayoutCache
import Decompiler.Reading.InvariantCopies
import Decompiler.Reading.SnapshotScope
import Decompiler.Reading.SnapshotTargets
import Decompiler.Reading.ImplicitDepths
import Decompiler.Reading.PinHistory
import Decompiler.Reading.SnapshotControl
import Decompiler.Reading.SampleBarriers
import Decompiler.Reading.CapturePaths
import Decompiler.Reading.CaptureJoins
import Decompiler.Reading.ByteCanonicalNames
import Decompiler.Reading.ByteCanonicalLocalNames
import Decompiler.Reading.EmptyBranch
import Decompiler.Reading.ValueAvailability
import Decompiler.Reading.RegionBytes
import Decompiler.Reading.RegionAvailability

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

private def incomingSources (incoming : Std.HashMap Nat (Array Incoming)) :
    Reading.SnapshotTargets.Input :=
  incoming.toList.map fun (destination,edges) =>
    (destination,edges.toList.map (·.source))

private def rowInstructions (rows : Std.HashMap Nat Line) : Reading.SampleBarriers.Input :=
  rows.toList.map fun (_,row) => (row.pc,row.instruction.opcode)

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
  memoryPath : Option MemoryPresentation.ContextWindow.Cursor := none
  memoryEntry : Option (Nat × Reading.Operand.WordSources) := none
  rows : Std.HashMap Nat Line := {}
  /-- The exact source rows used by sampled-operation barrier checks. A
      changed row table requires a new certificate, never a stale PC index. -/
  sampleBarriers : Option (Reading.SampleBarriers.Cache (rowInstructions rows)) := none
  /-- Region scopes depend on source metadata, not finalizer substitutions.
      The certificate retains every original edge and interface gate. -/
  regionAvailability : Option (Reading.RegionAvailability.Cache rows memoryDisplay.content) := none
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
  /-- A layout pass on this view has already seen conflicting decisions
      twice. Preserve these named expressions when resolving a later
      request against the same underlying rows. -/
  keepDefinitions : Std.HashSet Nat := {}
  /-- A stack-height-changing recurrence cannot be given one context-free
      caller/return wiring. Slots at or beyond this frontier remain explicit
      parameters of their actual source-block visit, rather than growing an
      unbounded chain of synthetic cross-frame phi arguments. -/
  frameBoundaries : Std.HashMap Nat Nat := {}
  incoming : Std.HashMap Nat (Array Incoming) := {}
  /-- Indexed inverse queries for snapshot lifetime checks. The dependent
      cache belongs to these exact incoming edges, including their order. -/
  snapshotTargets : Option (Reading.SnapshotTargets.Cache (incomingSources incoming)) := none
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
  /-- Source successors and optional checked lifetime answers for that
      exact relation. No entry survives a change of graph without proof. -/
  snapshotControl : Option (Reading.SnapshotControl.Cache rows dischargedTargets
    (incomingSources incoming)) := none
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

private def View.snapshotDestinations (v : View) (source : Nat) : List Nat :=
  match v.snapshotTargets with
  | some cached => cached.entries.getD source []
  | none => Reading.SnapshotTargets.targets (incomingSources v.incoming) source

theorem View.snapshotDestinations_eq (v : View) (source : Nat) :
    v.snapshotDestinations source =
      Reading.SnapshotTargets.targets (incomingSources v.incoming) source := by
  cases found : v.snapshotTargets with
  | none => simp only [snapshotDestinations,found]
  | some cached => simpa only [snapshotDestinations,found] using cached.lookup_eq source

/-- The cache preserves the exact pre-indexing successor order and complete
    lists, not merely reachability or a hash of the incoming relation. -/
theorem View.snapshotDestinations_eq_original (v : View) (source : Nat) :
    v.snapshotDestinations source = v.incoming.toList.filterMap
      (fun (destination,edges) => if edges.any (·.source == source) then some destination else none) := by
  rw [v.snapshotDestinations_eq]
  simp only [Reading.SnapshotTargets.targets,incomingSources,List.filterMap_map,
    List.contains_eq_any_beq,List.any_map,Array.any_toList,Function.comp_def]
  simp only [BEq.comm]

private def View.sampleBarrierBetween (v : View) (kind : Reading.SampleBarriers.Kind)
    (first last : Nat) : Bool :=
  match v.sampleBarriers with
  | some cache => cache.between kind first last
  | none => Reading.SampleBarriers.occurs (rowInstructions v.rows) kind first last

/-- This is the exact full-row predicate used by finalSampleOK before
    indexing. The open interval, opcode policy and source PCs are unchanged. -/
theorem View.sampleBarrierBetween_eq_original (v : View) (kind : Reading.SampleBarriers.Kind)
    (first last : Nat) :
    v.sampleBarrierBetween kind first last = v.rows.toList.any (fun (_,row) =>
      first < row.pc && row.pc < last && kind.opcodes.contains row.instruction.opcode) := by
  have same : v.sampleBarrierBetween kind first last =
      Reading.SampleBarriers.occurs (rowInstructions v.rows) kind first last := by
    cases found : v.sampleBarriers with
    | none => simp only [sampleBarrierBetween,found]
    | some cache => simpa only [sampleBarrierBetween,found] using cache.between_eq kind first last
  simpa only [Reading.SampleBarriers.occurs,rowInstructions,List.any_map,Function.comp_def] using same

private def View.snapshotSuccessors (v : View) (pc : Nat) : Option (List Nat) :=
  match v.snapshotControl with
  | some cache => cache.entries.getD pc none
  | none => Reading.SnapshotControl.next v.rows v.dischargedTargets v.snapshotDestinations pc

/-- Every query equals the original row/target computation, including none
    for an unresolved transfer. Returned lists keep their exact traversal
    order, so a finite scope-search budget cannot change its result. -/
theorem View.snapshotSuccessors_eq (v : View) (pc : Nat) :
    v.snapshotSuccessors pc =
      Reading.SnapshotControl.next v.rows v.dischargedTargets v.snapshotDestinations pc := by
  cases found : v.snapshotControl with
  | none => simp only [snapshotSuccessors,found]
  | some cache =>
      simp only [snapshotSuccessors,found]
      exact (cache.lookup_eq pc).trans (congrArg
        (fun destinations => Reading.SnapshotControl.next v.rows v.dischargedTargets destinations pc)
        (funext fun source => (v.snapshotDestinations_eq source).symm))

/-- Explicitly connect the extracted successor query to the original
    captureUnchanged callback, including its literal UInt256 conversion. -/
theorem View.snapshotSuccessors_eq_original (v : View) (pc : Nat) :
    v.snapshotSuccessors pc = (do
      let row ← v.rows[pc]?
      let op := row.instruction.opcode
      if [0x00,0xf3,0xfd,0xfe,0xff].contains op then return []
      let fall := pc+row.instruction.size
      if op != 0x56 && op != 0x57 then
        return if v.rows.contains fall then [fall] else []
      let destination : Option Expr := do
        let .word source ← row.inputs[0]? | none
        let sourceRow ← v.rows[source]?
        guard (literal sourceRow.instruction.opcode)
        return Expr.lit (UInt256.ofNat sourceRow.instruction.pushedValue)
      let targets ← match destination with
        | some (.lit word) => some [word.toNat]
        | _ => if v.dischargedTargets.contains pc then some (v.snapshotDestinations pc) else none
      return (if op == 0x57 && v.rows.contains fall then fall :: targets else targets).eraseDups) := by
  rw [v.snapshotSuccessors_eq]
  rfl

/-- This is exact equality of the production lifetime-check result for all
    producer/consumer PCs, dependency lists and budgets. Rebinding checks,
    source boundaries and incomplete searches remain inside SnapshotScope. -/
theorem View.snapshotScope_eq_original (v : View) (producer consumer : Nat)
    (dependencies : List Nat) (budget : Nat) :
    Reading.SnapshotScope.check v.snapshotSuccessors producer consumer dependencies budget =
      Reading.SnapshotScope.check
        (Reading.SnapshotControl.next v.rows v.dischargedTargets v.snapshotDestinations)
        producer consumer dependencies budget := by
  rw [show v.snapshotSuccessors =
    Reading.SnapshotControl.next v.rows v.dischargedTargets v.snapshotDestinations from
    funext v.snapshotSuccessors_eq]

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
  for line in lines do v := {v with
    rows := v.rows.insert line.pc line
    sampleBarriers := none,snapshotControl := none,regionAvailability := none}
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
    if let some «alias» := v.memoryDisplay.content.scalarAliases[l.pc]? then
      match «alias» with
      | .lit _ =>
        v := {v with values := v.values.insert l.pc («alias»,1)}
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
    | n+1,p => match v.values[p]? with
      | some (.lit _,_) => v
      | none =>
        if (v.rows[p]?).any (fun row => row.output == some (.word p) &&
            (!pureWord row.instruction.opcode || v.locals.contains p)) then keep p v
        else v
      | some (.ref (.word src),_) => if src == p then v else go n src
      | some (.ref _,_) => v
      | some (e,_) => keep p {v with values := v.values.erase p,locals := v.locals.insert p e}
  go (v.values.size+1) pc

def View.sourceExpr (v : View) : Reading.Operand.WordSource → Option Expr
  | .literal w => some (.lit w)
  | .producer pc => do
    if let some (e,_) := v.values[pc]? then
      if e matches .lit _ | .ref _ then return e
      failure
    let row ← v.rows[pc]?
    guard (row.output == some (.word pc) && (!pureWord row.instruction.opcode || v.locals.contains pc))
    return .ref (.word pc)

private def boundExpr (v : View) (e : Expr) :=
  let e := v.normalizeEntries e
  let rhs := if v.bindings.isEmpty then e else e.substitute fun ref =>
    match ref with
    | .entry pc depth => if v.sourceBoundary pc depth then none else v.bindings[ref]?
    | _ => v.bindings[ref]?
  Reading.Finalize.normalize (rhs.propagateMasks v.flow.refMask)

/-- Hash arguments belong to the same physical block. Expanding a sampled
    hash only formats its captured operands. Each nested hash precedes its use. -/
private def printExpr (v : View) (e : Expr) : String :=
  let rec show_ : Nat → Expr → String
    | 0,x => printWith v (fun p => s!"v{p}") x
    | n+1,x => printWith v (fun pc => Id.run do
        let some parts := v.hashInputs[pc]? | return s!"v{pc}"
        let data := parts.map fun
          | .inl op => op.text
          | .inr expr_ => show_ n (boundExpr v expr_)
        let bytes := if data.isEmpty then "empty" else String.intercalate " ++ " (data.map ("be32(" ++ · ++ ")"))
        return "keccak256(" ++ bytes ++ ")") x
  show_ (v.hashInputs.size+1) e

def formatExpr (v : View) (e : Expr) : String := printExpr v (boundExpr v e)

/-- A removable field reads a literal or an already available scalar. An
    inline sample is an evaluation at this position, not a saved-value copy;
    an unnamed source interface is retained conservatively as well. -/
def View.copySource (v : View) : Expr → Option (Reading.CopyDemand.Source Ref UInt256)
  | .lit value => some (.literal value)
  | .ref (.word pc) =>
    if v.inlineSamples.contains pc then none else some (.savedRef (.word pc))
  | .ref (.entry pc depth) =>
    let origin := v.entryOrigin pc
    if v.readRef (.entry pc depth) == .entry origin depth && (v.entryName? origin depth).isSome then
      some (.savedRef (.entry origin depth)) else none
  | _ => none

theorem View.copySource_alias (v : View) (pc depth : Nat)
    (different : v.readRef (.entry pc depth) ≠ v.entryRef (.entry pc depth)) :
    v.copySource (.ref (.entry pc depth)) = none := by
  simp only [View.entryRef] at different
  simp [View.copySource,beq_eq_false_iff_ne.mpr different]

/-- The accepted production copy descriptor evaluates exactly the normalized
    expression. This is independent of spelling and does not execute a sample.
    Agreement with a pre-normalization environment is the separate existing
    `normalizeEntries_eval` contract for admitted collapsed exits. -/
theorem View.copySource_eval (v : View) (expression : Expr)
    (source : Reading.CopyDemand.Source Ref UInt256)
    (accepted : v.copySource expression = some source) (env : Ref → UInt256) :
    (v.normalizeEntries expression).eval env = some (source.eval env) := by
  cases expression with
  | lit value =>
    simp only [View.copySource,Option.some.injEq] at accepted
    subst source
    rfl
  | ref ref =>
    cases ref with
    | word pc =>
      simp only [View.copySource] at accepted
      split at accepted
      · cases accepted
      · cases accepted
        rfl
    | entry pc depth =>
      simp only [View.copySource] at accepted
      split at accepted
      · cases accepted
        rfl
      · cases accepted
  | sampledHash | sampledUnary | unary | binary | ternary => cases accepted

private def tuple : List String → String
  | [x] => x
  | xs => "(" ++ String.intercalate ", " xs ++ ")"

/-- `value` is the exact expression selected for this occurrence, after the
    caller's substitutions. Keeping its typed source beside its printed RHS
    avoids rebuilding demand from generic SSA inputs or local-name text. -/
def assignmentField (v : View) (target : Ref) (value : Expr) : Reading.CopyText.Field :=
  let original := v.entryRef target
  let displayed := v.readRef target
  let named := original == displayed && match displayed with
    | .entry pc depth => (v.entryName? pc depth).isSome
    -- This pass tracks entry bindings only. A future caller that supplies a
    -- word definition must retain it until word reads use the same protocol.
    | .word _ => false
  {target := displayed, name := refNameBare v original, value := printExpr v value
   source := if named then v.copySource value else none}

theorem assignmentField_alias_required (v : View) (target : Ref) (value : Expr)
    (different : v.readRef target ≠ v.entryRef target) :
    (assignmentField v target value).source = none := by
  simp [assignmentField,beq_eq_false_iff_ne.mpr (Ne.symm different)]

/-- Each tuple component keeps its own evaluation classification. A required
    sampled/arithmetic RHS does not force unrelated pure fields to remain;
    retained components preserve their original simultaneous assignment. -/
def assignmentText (v : View) (fields : List Reading.CopyText.Field) : String :=
  if v.trackCopies then Reading.CopyText.tupleMark fields
  else tuple (fields.map (·.name)) ++ " = " ++ tuple (fields.map (·.value))

def formatAssignment (v : View) (fields : List (Ref × Expr)) : String :=
  assignmentText v (fields.map fun (target,value) => assignmentField v target (boundExpr v value))

/-- Scalars embedded in captured byte values use the original producer
    substitutions as well as the surrounding edge/block bindings. Keep the
    convention shared by ordinary byte captures and explicit byte builders. -/
def byteScalarExpr (v : View) (value : Expr) : Expr :=
  boundExpr v (value.substitute fun r =>
    match r with | .word pc => (v.values[pc]?).map (·.1) | _ => none)

def byteScalarText (v : View) (value : Expr) : String :=
  printExpr v (byteScalarExpr v value)

/-- A physical MSTORE can consume a literal or an already sampled scalar
    without reading its auxiliary byte capture. Both emission and demand use
    this exact choice; an inline sample remains a captured evaluation. -/
def View.physicalStoreScalar (v : View) (pc : Nat) : Option Expr := do
  guard ((v.rows[pc]?).any (·.instruction.opcode == 0x52))
  let .word rhs ← v.memoryDisplay.content.captures[pc]? | none
  let scalar := byteScalarExpr v rhs
  match scalar with
  | .ref (.word source) => if v.inlineSamples.contains source then none else some scalar
  | .lit _ | .ref (.entry ..) => some scalar
  | _ => none

/-- Byte operands use the same scalar bindings as the surrounding listing.
    Source arrays are mentioned only at their capture checkpoint; subsequent
    consumers name the saved value, so a CALL cannot change an old returndata
    expression underneath a later use. -/
private def byteTextWith (v : View) (showScalar : Expr → String) (value : MemoryBytes.Value) : String :=
  let rec show_ : MemoryBytes.Value → String
    | .source .returndata site offset size =>
      -- RETURNDATACOPY has a source bounds check even when size is zero.
      -- An ordinary padded slice would silently turn failure into bytes.
      "return_data_slice(" ++
        (if v.memoryDisplay.content.callResults.contains site then s!"returndata{site}, " else "") ++
        showScalar offset ++ ", " ++ showScalar size ++ ")"
    | .source kind site offset size =>
      let source := match kind with
        | .externalCode =>
          let address := (v.rows[site]?.bind (·.inputs[0]?)).map (fun r => showScalar (expr v r)) |>.getD "?"
          "code_at(" ++ address ++ ")"
        | _ => kind.text
      source ++ "[" ++ showScalar offset ++ ", length=" ++ showScalar size ++ "]"
    | .concat a b => "(" ++ show_ a ++ " ++ " ++ show_ b ++ ")"
    | .slice a p n => "pad_slice(" ++ show_ a ++ ", " ++ showScalar p ++ ", " ++ showScalar n ++ ")"
    | .select condition yes no => "(" ++ showScalar condition ++ " != 0 ? " ++ show_ yes ++ " : " ++ show_ no ++ ")"
    | other => other.text showScalar
  show_ value

def byteText (v : View) (value : MemoryBytes.Value) : String :=
  byteTextWith v (byteScalarText v) value

private def View.snapshotQuery (v : View) (q : Reading.SnapshotControl.Request) : Bool :=
  match v.snapshotControl with
  | some control => control.query q
  | none => q.check v.snapshotSuccessors

theorem View.snapshotQuery_eq (v : View) (q : Reading.SnapshotControl.Request) :
    v.snapshotQuery q = Reading.SnapshotScope.check v.snapshotSuccessors
      q.producer q.consumer q.dependencies q.budget := by
  cases found : v.snapshotControl with
  | none => simp only [snapshotQuery,found,Reading.SnapshotControl.Request.check]
  | some control =>
    have eq : v.snapshotSuccessors = fun pc => control.entries.getD pc none := by
      funext pc
      simp only [snapshotSuccessors,found]
    simp only [snapshotQuery,found,Reading.SnapshotControl.Cache.query_eq,
      Reading.SnapshotControl.Request.check,eq]

private def captureDependencies (value : MemoryBytes.Value) : List Nat :=
  value.savedSites ++ value.sourceSites ++ value.exprs.flatMap (fun expression =>
    (Reading.Finalize.refs expression).filterMap fun
      | .word pc | .entry pc _ => some pc)

/-- A dynamic snapshot cannot be forwarded through a possible redefinition
    of one of its dependencies. Stop at the next capture (which establishes
    a fresh equation) or at this consumer. Unresolved transfers and an
    unfinished search refuse forwarding; they never certify availability.
    This is intentionally stricter than membership in `availableSamples`.
    The latter records a binding, not the lifetime of a particular value. -/
private def captureUnchanged (v : View) (producer consumer : Nat)
    (value : MemoryBytes.Value) : Bool := Id.run do
  -- A source-only path walk cannot certify stability across a region tuple
  -- rebinding. Keep the saved bytes until an explicit region lifetime
  -- certificate is available; a currently bound region name is insufficient.
  if !value.regionRefs.isEmpty then return false
  let dependencies := captureDependencies value
  if dependencies.isEmpty then return true
  return v.snapshotQuery ⟨producer,consumer,dependencies,min 512 (v.rows.size+1)⟩

/-- The production callback retains the region refusal, exact references,
    budget, and the original independently checked traversal on all inputs. -/
theorem captureUnchanged_eq_original (v : View) (producer consumer : Nat)
    (value : MemoryBytes.Value) :
    captureUnchanged v producer consumer value = (Id.run do
      if !value.regionRefs.isEmpty then return false
      let dependencies := value.savedSites ++ value.sourceSites ++ value.exprs.flatMap (fun expression =>
        (Reading.Finalize.refs expression).filterMap fun
          | .word pc | .entry pc _ => some pc)
      if dependencies.isEmpty then return true
      return Reading.SnapshotScope.check v.snapshotSuccessors producer consumer dependencies
        (min 512 (v.rows.size+1))) := by
  simp only [captureUnchanged,captureDependencies,View.snapshotQuery_eq]

/-- A loop-invariant copy is initialized by every real outside edge. Its
    backedges preserve the parameter, and the checked macro neither updates
    this slot nor recomputes the external word. `InvariantCopies` proves the
    actual simultaneous initialization/preservation law; this adapter refuses
    an unknown entry, changing slot, or internally sampled source. -/
private def loopCopySource (v : View) (header : Nat) (body : List Nat) : Nat → Ref → Ref
  | 0,ref => ref
  | fuel+1,ref@(.entry block depth) =>
    if block == header || !body.contains block then ref else
      let sources := (v.incoming.getD block #[]).toList.map (fun edge => edge.stack.peek depth)
      match SSA.common? sources with
      | none => ref
      | some source =>
        if source.val == ref then ref else loopCopySource v header body fuel source.val
  | _+1,ref => ref

private def invariantEntrySource (v : View) (block depth : Nat) : Option Ref := do
  let summary ← v.memoryDisplay.content.loops[block]?
  let self := Ref.entry block depth
  guard (!summary.changedDepths.contains depth)
  guard (summary.exitStack[depth]? == some (.ref self))
  let incoming := (v.incoming.getD block #[]).toList
  let source := fun (edge : Incoming) =>
    loopCopySource v block summary.bodyPCs (summary.bodyPCs.length+1) (edge.stack.peek depth)
  let certificate ← Reading.InvariantCopies.check self (incoming.map source)
  let .word producer := certificate.source | none
  guard (!(summary.bodyPCs.contains producer) &&
    !(summary.header ≤ producer && producer < summary.exitPC))
  let inside := fun (edge : Incoming) => edge.source == summary.backPC || summary.bodyPCs.contains edge.source
  let outside := incoming.filter (!inside ·)
  guard (!outside.isEmpty && outside.all (fun edge => source edge == certificate.source))
  guard ((incoming.filter inside).all (fun edge => source edge == self))
  return certificate.source

/-- Expand pure aliases, retaining sampled operations as references to their
    original checkpoints. A byte rule may inspect an AND/EXP tree, but it is
    never authorized to repeat GAS, SLOAD, a hash, or a returndata sample. -/
@[specialize] private def byteAliasM {m : Type → Type} [Monad m] (v : View)
    (unchanged : Nat → Nat → MemoryBytes.Value → m Bool) : Nat → Nat → Expr → m Expr
  | 0,_,e => pure e
  | fuel+1,consumer,.ref ref@(.word producer) => do
    let replacement := (v.values[producer]?.map Prod.fst) <|>
      (if (v.rows[producer]?).any (fun row => pureWord row.instruction.opcode) then
        v.locals[producer]? else none)
    let some e := replacement | return .ref ref
    let e := Reading.CaptureValues.captureSamples e
    if e == .ref ref then return .ref ref
    let candidate ← byteAliasM v unchanged fuel producer e
    return if ← unchanged producer consumer (.word candidate) then candidate else .ref ref
  | fuel+1,consumer,.ref ref@(.entry block depth) => do
    if v.sourceBoundary block depth then return .ref ref
    let incoming := (v.incoming.getD block #[]).toList.map (fun edge => edge.stack.peek depth)
    let some source := (SSA.common? incoming).map (·.val) <|> invariantEntrySource v block depth
      | return .ref ref
    if source == ref then return .ref ref
    let candidate ← byteAliasM v unchanged fuel block (.ref source)
    return if ← unchanged block consumer (.word candidate) then candidate else .ref ref
  | fuel+1,consumer,.unary op a => do
      return .unary op (← byteAliasM v unchanged fuel consumer a)
  | fuel+1,consumer,.binary op a b => do
      return .binary op (← byteAliasM v unchanged (fuel/2) consumer a)
        (← byteAliasM v unchanged (fuel/2) consumer b)
  | fuel+1,consumer,.ternary op a b c => do
      return .ternary op (← byteAliasM v unchanged (fuel/3) consumer a)
        (← byteAliasM v unchanged (fuel/3) consumer b)
        (← byteAliasM v unchanged (fuel/3) consumer c)
  | _+1,_,.sampledHash site | _+1,_,.sampledUnary site _ _ => pure (.ref (.word site))
  | _+1,_,e => pure e

private def byteAliasExpr (v : View) : Nat → Nat → Expr → Expr :=
  byteAliasM (m := Id) v (captureUnchanged v)

private def byteAliasFuel := 256

private def byteAlias (v : View) (consumer : Nat) (ref : Ref) : Option Expr :=
  let result := byteAliasExpr v byteAliasFuel consumer (.ref ref)
  if result == .ref ref then none else some result

private def byteNameSites (v : View) (pc : Nat) : List Nat :=
  (v.memoryDisplay.content.availableSamples.getD pc []).filter fun site =>
    v.locals.contains site && !v.values.contains site && !v.readingDead.contains site

/-- Canonical byte algebra and its dependency graph share the same table of
    scalar names. Only available locals which still have a real declaration
    may name an expanded alias: an inline value cannot introduce an otherwise
    missing binding. Original authoritative names keep lookup priority. -/
private def freshByteNames (v : View) (pc : Nat) : MemoryBytes.ScalarNames.Names :=
  let names := Reading.ByteCanonical.Names.extend
    (v.memoryDisplay.content.scalarNames.getD pc [])
  Reading.ByteCanonical.Names.withAliases names (byteNameSites v pc) (byteAlias v pc)

def byteNames (v : View) (pc : Nat) : MemoryBytes.ScalarNames.Names :=
  match v.readingScalarNames[pc]? with
  | some names => names
  | none => freshByteNames v pc

/-- Recover scalar definitions before an interval or whole-word shape query.
    Printing subsequently reuses `byteNames`, so both interpretations agree. -/
def byteAnalysisValue (v : View) (pc : Nat) (value : MemoryBytes.Value) : MemoryBytes.Value :=
  MemoryBytes.ScalarNames.expandValue (byteNames v pc) value

/-- A collapsed memory copy of a complete immutable word sequence has no
    independent byte result observation. Its actual readers, any demanded
    final cursors, and physical memory obligations still have their own
    roots. Storage-producing loops are deliberately excluded. Demand and
    emission use this same checked predicate rather than rooting a capture
    merely because it is an assignment destination. -/
def View.identityByteCopy (v : View) (summary : MemoryByteLoops.Summary) : Bool :=
  summary.sourceKind == .memory &&
    !v.memoryDisplay.memory.contains summary.writePC &&
    !v.memoryDisplay.buffers.captures.contains summary.writePC &&
    (v.memoryDisplay.content.captures[summary.header]?).any fun value =>
      MemoryBytes.ByteQuery.wordSized (byteAnalysisValue v summary.header value)

/-- The actual shared identity-copy guard implies the existing exact copy
    theorem. This removes reconstruction of the same bytes, while the source
    snapshot is still evaluated at its retained producer or real consumer. -/
theorem View.identityByteCopy_sound (v : View) (summary : MemoryByteLoops.Summary)
    (env : MemoryBytes.Environment) (value : MemoryBytes.Value) (source : MemoryBytes.Sequence)
    (capture : v.memoryDisplay.content.captures[summary.header]? = some value)
    (checked : v.identityByteCopy summary = true)
    (evaluated : (byteAnalysisValue v summary.header value).eval env = some source) :
    (MemoryBytes.Builder.copy source (source.size/32)).Equivalent source := by
  apply MemoryBytes.Builder.copy_checked (value := byteAnalysisValue v summary.header value) ?_ evaluated
  unfold View.identityByteCopy at checked
  have shape := (Bool.and_eq_true_iff.mp checked).2
  simpa only [capture,Option.any_some] using shape

/-- Use the same lifetime-checked copy and scalar-name equations when matching
    a source predicate with a later byte choice. Entry-copy identities are
    established at their actual source visit; unknown or redefined sources
    remain explicit and make a region match fail conservatively. -/
def byteSnapshotExpr (v : View) (consumer : Nat) (expression : Expr) : Expr :=
  (expression.substitute (byteAlias v consumer)).substitute
    (MemoryBytes.ScalarNames.expandRef (byteNames v consumer))

/-- The actual path-preparation function uses the same explicit source
    equations as byte preparation. Lifetime checks do not manufacture these
    equations: they remain obligations of the source/SSA snapshot adapter. -/
theorem byteSnapshotExpr_eval (v : View) (consumer : Nat) (env : Ref → UInt256)
    (named : MemoryBytes.ScalarNames.Agrees env (byteNames v consumer))
    (bound : ∀ ref replacement, byteAlias v consumer ref = some replacement →
      replacement.eval env = some (env ref)) (expression : Expr) :
    (byteSnapshotExpr v consumer expression).eval env = expression.eval env := by
  unfold byteSnapshotExpr
  rw [Expr.substitute_sound env _ (MemoryBytes.ScalarNames.expandRef_eval env _ named),
    Expr.substitute_sound env _ bound]

/-- With no feasible path the frontend uses its unconditional list. Otherwise
    membership of a site in the intersection only asks about that one site. -/
private def commonSite (paths : List MemoryBytes.AvailablePath)
    (sites : MemoryBytes.AvailablePath → List Nat) (fallback : List Nat) (site : Nat) : Bool :=
  if paths.isEmpty then fallback.contains site else paths.all (fun path => (sites path).contains site)

private theorem commonSite_eq (paths : List MemoryBytes.AvailablePath)
    (sites : MemoryBytes.AvailablePath → List Nat) (fallback : List Nat) :
    commonSite paths sites fallback =
      (if let some first := paths.head? then
        (sites first).filter fun site => paths.all (fun path => (sites path).contains site)
      else fallback).contains := by
  funext site
  cases paths with
  | nil => rfl
  | cons first rest =>
    apply Bool.eq_iff_iff.mpr
    simp [commonSite,List.mem_filter,List.all_cons]

private theorem returnSite_eq (samples : List Nat) (isReturn : Nat → Bool) :
    (fun site => isReturn site && samples.contains site) =
      (samples.filter isReturn).contains := by
  funext site
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_filter,and_comm]

private def byteScope (v : View) (pc : Nat) (facts : List MemoryBytes.Fact) : Reading.LayoutSharing.Scope :=
  let index := MemoryBytes.FactIndex.Index.ofFacts facts
  let paths := (v.memoryDisplay.content.availablePaths.getD pc []).filter (·.feasibleWithIndex index)
  let samples := commonSite paths (·.samples) (v.memoryDisplay.content.availableSamples.getD pc [])
  let captures := commonSite paths (·.captures) (v.memoryDisplay.content.availableCaptures.getD pc [])
  Reading.LayoutCache.scopeBy samples captures
    (fun site => v.memoryDisplay.content.callResults.contains site && samples site)
    (v.memoryDisplay.content.availableRegions.getD pc []).contains

/-- The complete scope agrees with materializing the ordered intersection
    and building all four sets. This includes the test callback and the
    unconditional fallback when no incoming path remains feasible. -/
theorem byteScope_index_eq_original (v : View) (pc : Nat) (facts : List MemoryBytes.Fact) :
    byteScope v pc facts =
      let paths := (v.memoryDisplay.content.availablePaths.getD pc []).filter (·.feasible facts)
      let samples := if let some first := paths.head? then
          first.samples.filter fun sample => paths.all (fun path => path.samples.contains sample)
        else v.memoryDisplay.content.availableSamples.getD pc []
      let captures := if let some first := paths.head? then
          first.captures.filter fun capture => paths.all (fun path => path.captures.contains capture)
        else v.memoryDisplay.content.availableCaptures.getD pc []
      ({input := .empty,context := {},profile := v.profile,
        samples,captures,returns := samples.filter v.memoryDisplay.content.callResults.contains,
        regions := v.memoryDisplay.content.availableRegions.getD pc []} :
        Reading.LayoutCache.Request).scope := by
  simp only [byteScope,MemoryBytes.AvailablePath.feasibleWithIndex_eq,
    commonSite_eq,returnSite_eq,Reading.LayoutCache.Request.scope_eq]

/-- The source capture must have been available on every incoming path, and
    the replacement's own samples/captures must exist there too. Its omitted
    printed name supplies no permission by itself. Source reads are rejected by
    the shared scope checker. Dynamic snapshot agreement is the same explicit
    frontend obligation used by `CaptureValues.rewrite_sound`; mere equality
    of source PCs is never asserted as a semantic theorem here. -/
private def byteCaptureLookup (v : View) (pc : Nat) : Reading.CapturePaths.Lookup := fun facts producer => do
  guard (producer != pc)
  guard ((v.memoryDisplay.content.availableCaptures.getD pc []).contains producer ||
    MemoryBytes.AvailablePath.permitsWithIndex (MemoryBytes.FactIndex.Index.ofFacts facts)
      (v.memoryDisplay.content.availablePaths.getD pc [])
      (fun path => path.captures.contains producer))
  -- A materialized join is one shared payload. Expanding its source choice
  -- at each consumer would recreate the decision tree this binding shares.
  let definition : Reading.CaptureValues.Lookup := fun site =>
    v.memoryDisplay.content.captures[site]? <|> v.memoryDisplay.captureDefinitions[site]?
  let original := definition producer
  guard (!original.any (fun value => value matches .select ..))
  -- A source capture equation remains useful after its printed binding has
  -- become dead. Inline that RHS, never the missing saved name. The same
  -- availability and lifetime checks below still apply, and the final value
  -- admission separately requires definitions for every remaining capture.
  let value ← (v.readingCaptures[producer]?).orElse fun _ => do
    let original ← original
    guard (captureUnchanged v producer pc original)
    Reading.CaptureValues.prepareLookup (byteNames v producer) (byteAlias v producer)
      definition producer
  guard (value.nodes ≤ 128 && !(value.savedSites.contains producer))
  -- A captured source slice already shares one bounds check and one byte
  -- value. Even a frozen call source should not be expanded in a fast branch
  -- while another branch still retains the original capture definition.
  guard (value.sourceSites.isEmpty)
  guard ((byteScope v pc facts).values (.value value))
  guard (captureUnchanged v producer pc value)
  return value

private def byteWordResolver (v : View) (pc : Nat) (facts : List MemoryBytes.Fact) : Reading.ByteCanonical.WordBytes := fun expression => do
  let .ref (.word producer) := expression | none
  guard (producer != pc && (v.rows[producer]?).any (·.instruction.opcode == 0x51))
  guard ((v.memoryDisplay.content.availableSamples.getD pc []).contains producer ||
    MemoryBytes.AvailablePath.permitsWithIndex (MemoryBytes.FactIndex.Index.ofFacts facts)
      (v.memoryDisplay.content.availablePaths.getD pc [])
      (fun path => path.samples.contains producer))
  let plan ← v.readingBytePlans[producer]? <|> v.memoryDisplay.layouts[producer]?
  let bytes ← Reading.CaptureValues.plain? plan
  let bytes := Reading.CaptureValues.prepare
    (byteNames v pc) (byteAlias v pc) bytes
  -- Historical load layouts describe the source read, even if a capture
  -- which they used was later hidden by presentation. Recover its checked
  -- RHS before the published-name gate instead of reviving that byte name.
  let bytes := Reading.CapturePaths.expand (byteCaptureLookup v pc) facts bytes
  guard (bytes != .word expression && (byteScope v pc facts).values (.value bytes))
  guard (captureUnchanged v producer pc bytes)
  return bytes

/-- Byte equivalence does not manufacture a declaration on an unselected
    source path. In particular, an empty sequence can be mathematically equal
    to a zero-width query of an unavailable capture. The reading view only
    accepts the new spelling when every newly selected path has its bindings.
    Raw source reads stay at their own producer; frozen captures are separate
    obligations and may be referenced at later authorized consumers. -/
private def byteValueAvailable (v : View) (pc : Nat) (facts : List MemoryBytes.Fact)
    (value : MemoryBytes.Value) : Bool :=
  let permits := fun facts property => MemoryBytes.AvailablePath.permits facts
    (v.memoryDisplay.content.availablePaths.getD pc []) property
  let sample := fun facts producer =>
    (v.memoryDisplay.content.availableSamples.getD pc []).contains producer ||
      permits facts (fun path => path.samples.contains producer)
  let rec scalar (facts : List MemoryBytes.Fact) : Expr → Bool
    | .lit _ => true
    | .ref (.word producer) => sample facts producer
    | .ref (.entry block _) => v.owners[pc]? == some block
    | .unary _ a => scalar facts a
    | .binary _ a b => scalar facts a && scalar facts b
    | .ternary _ a b c => scalar facts a && scalar facts b && scalar facts c
    | .sampledHash _ | .sampledUnary .. => false
  let capture := fun facts producer =>
    -- Completed-source availability survives presentation's dead-capture
    -- pruning. It therefore establishes dynamic lifetime, but not that a
    -- byte variable still has a declaration. A later word-to-bytes rewrite
    -- must satisfy both before introducing that saved name again.
    v.memoryDisplay.content.captures.contains producer &&
      ((v.memoryDisplay.content.availableCaptures.getD pc []).contains producer ||
        permits facts (fun path => path.captures.contains producer))
  let source := fun facts producer =>
    if v.memoryDisplay.content.callResults.contains producer then
      producer != pc && sample facts producer
    else producer == pc
  let region := fun facts reference =>
    (v.memoryDisplay.content.availableRegions.getD pc []).contains reference ||
      permits facts (fun path => path.regions.contains reference)
  Reading.ValueAvailability.check scalar capture source region facts value

/-- The production admission check cannot resurrect an omitted byte binding
    merely because its source instruction was executed on every path. -/
theorem byteValueAvailable_saved_definition (v : View) (pc producer : Nat)
    (facts : List MemoryBytes.Fact) (size : Expr)
    (accepted : byteValueAvailable v pc facts (.saved producer size) = true) :
    v.memoryDisplay.content.captures.contains producer = true := by
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).2).1

private def canonicalBytePlan (v : View) (pc : Nat) (plan : Reading.LayoutFacts.Plan) :
    Reading.LayoutFacts.Plan × Bool :=
  let names := byteNames v pc
  let lookup : Reading.CapturePaths.Lookup :=
    if (v.memoryDisplay.content.captures[pc]?).any (fun value => value matches .select ..) then
      fun _ _ => none
    else byteCaptureLookup v pc
  let bind := byteAlias v pc
  let selected := fun value =>
    -- Facts still come from scalar preparation, before conditional capture
    -- expansion. Reuse these exact inputs for both the candidate and its
    -- convergence report instead of redoing preparation and normalization.
    let scalarPrepared := Reading.CaptureValues.prepare names bind value
    let facts := v.memoryDisplay.content.commonFacts.getD pc [] ++
      MemoryBytes.CooperativeRange.forExprs v.memoryDisplay.content.scalarBounds scalarPrepared.exprs
    let prepared := Reading.CapturePaths.expand lookup facts scalarPrepared
    let report := Reading.ByteCanonical.canonicalizeReport facts (byteWordResolver v pc facts) prepared
    let candidate := report.accepted prepared
    if candidate == value || byteValueAvailable v pc facts candidate then (candidate,report.stable)
    else (value,false)
  Reading.CaptureValues.rewritePlanReport selected plan

/-- Sharing preparation and traversing the plan once changes neither output
    nor stability, for every View and every Plan. The reference expression
    retains the original facts, availability gate and conservative fallback;
    this is exact implementation equality, with no semantic assumptions. -/
theorem canonicalBytePlan_preserves_selection (v : View) (pc : Nat)
    (plan : Reading.LayoutFacts.Plan) :
    canonicalBytePlan v pc plan =
      let names := byteNames v pc
      let lookup : Reading.CapturePaths.Lookup :=
        if (v.memoryDisplay.content.captures[pc]?).any (fun value => value matches .select ..) then
          fun _ _ => none
        else byteCaptureLookup v pc
      let factsFor := fun value =>
        let prepared := Reading.CaptureValues.prepare names (byteAlias v pc) value
        v.memoryDisplay.content.commonFacts.getD pc [] ++
          MemoryBytes.CooperativeRange.forExprs v.memoryDisplay.content.scalarBounds prepared.exprs
      let selected := fun value =>
        let facts := factsFor value
        let report := Reading.CapturePaths.rewriteReport facts names (byteAlias v pc)
          lookup (byteWordResolver v pc facts) value
        let prepared := Reading.CapturePaths.input facts names (byteAlias v pc) lookup value
        let candidate := report.accepted prepared
        if candidate == value || byteValueAvailable v pc facts candidate then (candidate,report.stable)
        else (value,false)
      (Reading.CaptureValues.rewritePlan (fun value => (selected value).1) plan,
        Reading.CaptureValues.planStable (fun value => (selected value).2) plan) := by
  simp only [canonicalBytePlan,Reading.CaptureValues.rewritePlanReport_eq,
    Reading.CapturePaths.rewriteReport,Reading.CapturePaths.input]
  rfl

/-- While predicting an alias, retain the exact nested questions asked on
    the way to that alias. The table is bounded and tied to the original
    successor function. Actual callers still check their entire requests. -/
private def predictScope {next : Reading.SnapshotScope.Next} (budget producer consumer : Nat)
    (value : MemoryBytes.Value) : StateM (Reading.SnapshotControl.Queries next) Bool := fun table =>
  if !value.regionRefs.isEmpty then (false,table) else
  let dependencies := captureDependencies value
  if dependencies.isEmpty then (true,table) else
  let q : Reading.SnapshotControl.Request := ⟨producer,consumer,dependencies,budget⟩
  let table := Reading.SnapshotControl.suggest table q
  match table.get? q with
  | some answer => (answer.get.val,table)
  | none => (q.check next,table)

/-- Predict requests once, after scalar rewrites. Only the question is
    predicted. Later rounds always reconstruct their own dependencies and
    run the original checker on a miss. The limit bounds speculation alone. -/
private def prepareScopeQueries (v : View) : Option (Reading.SnapshotControl.Cache
    v.rows v.dischargedTargets (incomingSources v.incoming)) := do
  let control ← v.snapshotControl
  if control.queries.isSome then return control
  let mut queries : Reading.SnapshotControl.Queries (fun pc => control.entries.getD pc none) := {}
  let budget := min 512 (v.rows.size+1)
  let predict := predictScope (next := fun pc => control.entries.getD pc none) budget
  let sites := v.memoryDisplay.layouts.keys ++ v.memoryDisplay.content.captures.keys
  let mut remaining := Reading.SnapshotControl.queryLimit
  for pc in sites do
    if remaining == 0 then break
    for producer in byteNameSites v pc do
      if remaining == 0 then break
      let some expr := v.locals[producer]? | continue
      if !(v.rows[producer]?).any (fun row => pureWord row.instruction.opcode) then continue
      let expr := Reading.CaptureValues.captureSamples expr
      if expr == .ref (.word producer) then continue
      remaining := remaining - 1
      let (expanded,updated) := (byteAliasM v predict (byteAliasFuel-1) producer expr).run queries
      queries := updated
      let value := MemoryBytes.Value.word expanded
      if !value.regionRefs.isEmpty then continue
      let dependencies := captureDependencies value
      if dependencies.isEmpty then continue
      queries := Reading.SnapshotControl.suggest queries ⟨producer,pc,dependencies,budget⟩
  -- A byte plan may spell a capture or an entry directly, without a named
  -- local. Only use the remaining prediction budget for those inputs.
  for pc in sites do
    if remaining == 0 || queries.size ≥ Reading.SnapshotControl.queryLimit then break
    let plans := (v.memoryDisplay.layouts[pc]?).toList ++
      (v.memoryDisplay.content.captures[pc]?).toList.map Reading.LayoutFacts.Plan.value
    for plan in plans do
      if remaining == 0 || queries.size ≥ Reading.SnapshotControl.queryLimit then break
      for producer in plan.savedSites do
        if remaining == 0 then break
        let some value := v.memoryDisplay.content.captures[producer]? <|>
          v.memoryDisplay.captureDefinitions[producer]? | continue
        remaining := remaining - 1
        let deps := captureDependencies value
        if deps.isEmpty || !value.regionRefs.isEmpty then continue
        queries := Reading.SnapshotControl.suggest queries ⟨producer,pc,deps,budget⟩
      if remaining == 0 || queries.size ≥ Reading.SnapshotControl.queryLimit then break
      for ref in plan.exprs.flatMap Reading.Finalize.refs do
        if remaining == 0 || queries.size ≥ Reading.SnapshotControl.queryLimit then break
        remaining := remaining - 1
        let (_,updated) := (byteAliasM v predict byteAliasFuel pc (.ref ref)).run queries
        queries := updated
  return {control with queries := some queries}

theorem prepareScopeQueries_preserves_successors (v : View) (pc : Nat) :
    ({v with snapshotControl := prepareScopeQueries v} : View).snapshotSuccessors pc =
      v.snapshotSuccessors pc := by
  let w : View := {v with snapshotControl := prepareScopeQueries v}
  change w.snapshotSuccessors pc = v.snapshotSuccessors pc
  rw [w.snapshotSuccessors_eq,v.snapshotSuccessors_eq]
  have same : w.snapshotDestinations = v.snapshotDestinations := by
    funext source
    rw [w.snapshotDestinations_eq,v.snapshotDestinations_eq]
    <;> rfl
  exact congrArg (fun destinations => Reading.SnapshotControl.next v.rows
    v.dischargedTargets destinations pc) same

/-- Scalar rewrites, capture forwarding and byte algebra cooperate with the
    final use graph. Each round rebuilds from source snapshots; newly dead
    fallbacks cannot retain their old dependencies through a stale plan. -/
private def refreshBytePlans (v : View) : View := Id.run do
  let mut result := {v with readingScalarNames := {},snapshotControl := prepareScopeQueries v}
  let mut limited := false
  for (pc,value) in v.memoryDisplay.content.captures.toList do
    if value matches .word (.lit _) | .byte (.lit _) | .empty | .zero (.lit _) then
      result := {result with readingCaptures := result.readingCaptures.insert pc value}
      continue
    result := {result with readingScalarNames := result.readingScalarNames.insert pc (freshByteNames result pc)}
    let (plan,stable) := canonicalBytePlan result pc (.value value)
    limited := limited || !stable
    if let some bytes := Reading.CaptureValues.plain? plan then
      result := {result with readingCaptures := result.readingCaptures.insert pc bytes}
  let mut plans := {}
  for (pc,plan) in v.memoryDisplay.layouts.toList do
    if !result.readingScalarNames.contains pc then
      result := {result with readingScalarNames := result.readingScalarNames.insert pc (freshByteNames result pc)}
    let (canonical,stable) := canonicalBytePlan result pc plan
    limited := limited || !stable
    plans := plans.insert pc canonical
  result := {result with readingBytePlans := plans,readingNormalizationLimited := limited}
  for (pc,plan) in plans.toList do
    if !(v.rows[pc]?).any (·.instruction.opcode == 0x51) then continue
    -- Preserve the actual captured operand before path simplification. The
    -- empty arm may know its numeric value is zero while another arm names
    -- a length; both still captured the very same original SSA operand.
    let direct := do
      let source ← v.memoryDisplay.layouts[pc]?
      let bytes ← Reading.CaptureValues.plain? source
      Reading.CaptureValues.word? (v.memoryDisplay.content.commonFacts.getD pc [])
        (fun producer => do
          guard ((v.memoryDisplay.content.availableCaptures.getD pc []).contains producer)
          let value ← v.memoryDisplay.content.captures[producer]? <|>
            v.memoryDisplay.captureDefinitions[producer]?
          guard ((byteScope v pc (v.memoryDisplay.content.commonFacts.getD pc [])).values (.value value))
          guard (captureUnchanged v producer pc value)
          return value) bytes
    let recovered := do
      let .word expression ← Reading.CaptureValues.plain? plan | none
      return MemoryBytes.ScalarNames.scalar
        (byteNames v pc) expression
    let publishable := fun named => do
      match named with
      | .lit _ => return named
      | .ref (.word producer) =>
        -- The ordinary scalar pass has already substituted cheap producers.
        -- Publishing their old name here would undo that pass every round:
        -- a literal PUSH still has a source row, but no printed declaration.
        -- Follow only checked literals/copies to a terminal binding. Refuse
        -- complex inline values and cycles instead of reviving a dead name.
        guard (producer != pc &&
          (v.memoryDisplay.content.availableSamples.getD pc []).contains producer)
        let replacement ← Reading.ScalarCopies.resolve
          (fun source => (result.values[source]?).map Prod.fst)
          (fun source consumer expression => captureUnchanged result source consumer (.word expression))
          (min 256 (result.values.size+1)) pc producer
        let outside := v.blockEnds.toList.foldl (fun last item => max last item.2) 0 + 1
        guard (captureUnchanged v pc outside (.word named) &&
          captureUnchanged v pc outside (.word replacement))
        guard (byteValueAvailable result pc
          (v.memoryDisplay.content.commonFacts.getD pc []) (.word replacement))
        return replacement
      | _ => none
    -- A source identity which cannot be published does not block an already
    -- canonical literal or terminal scalar. If both refuse, retain the
    -- existing scalar/byte representation unchanged.
    let some named := direct.bind publishable <|> recovered.bind publishable | continue
    result := {result with values := result.values.insert pc (named,1)}
  return result

/-- Enumerate candidate slot demands in the original row and operand order.
    The two changing gates are applied to each occurrence in each round. -/
private def scalarSlotRequests (v : View) (rows : List (Nat × Line)) : Array (Nat × Nat) := Id.run do
  let mut slots := #[]
  for (pc,row) in rows do
    if let some slot := v.memoryDisplay.loads[pc]? then slots := slots.push (pc,slot)
    let rule := v.memoryRule pc
    if !v.memoryDisplay.content.loads.contains pc then
      if let some (.argument slot) := rule.word then slots := slots.push (pc,slot)
    if !v.memoryDisplay.content.consumers.contains pc then
      for (operand,index) in (rule.bytes.getD []).zipIdx do
        if let .argument slot := operand then
          if ((v.flow.byteRefs.getD pc [])[index]?.join).isNone then slots := slots.push (pc,slot)
    -- CALL input/output structures continue to use the original source
    -- operands; only the scalar forwarding interface is being minimized.
    if row.instruction.opcode == 0x51 && v.memoryDisplay.memory.contains pc then
      if let some (.argument slot) := rule.word then slots := slots.push (pc,slot)
  return slots

private def refreshScalarSlots (v : View) (requests : Array (Nat × Nat)) : View := Id.run do
  let mut slots : Std.HashSet Nat := {}
  for (pc,slot) in requests do
    if v.readingDead.contains pc || v.values.contains pc then continue
    slots := slots.insert slot
  return {v with readingSlots := some slots}

private def byteContext (v : View) (pc : Nat) : Reading.ByteText.Context :=
  let names := byteNames v pc
  let named := MemoryBytes.ScalarNames.scalar names
  let facts := v.memoryDisplay.content.commonFacts.getD pc [] ++
    MemoryBytes.CooperativeRange.forExprs v.memoryDisplay.content.scalarBounds
      ((v.readingBytePlans[pc]?).map (·.exprs) |>.getD [])
  {
    -- Reusing a computed name must not hide arithmetic relationships from
    -- the interval checker. Expand only the definitions available at this
    -- actual consumer; format the result through the same name table again.
    analyze := byteAnalysisValue v pc
    layout := fun input =>
      if v.memoryDisplay.layoutInputs[pc]? == some (byteAnalysisValue v pc input) then
        v.readingBytePlans[pc]? <|> v.memoryDisplay.layouts[pc]?
      else none
    facts := {ranges := facts}
    prepare := fun e => byteScalarExpr v (named e)
    scalarText := printExpr v
    textWidth := Reading.CopyText.visibleLength
    sampledRef := fun
      | .word producer => v.inlineSamples.contains producer
      | .entry .. => false
    legacyText := fun value => byteText v (MemoryBytes.ScalarNames.value names value)
    abiOffset := fun value => Id.run do
      if !(v.rows[pc]?).any (·.instruction.opcode == 0xf3) then return false
      let value := match value with
        | .saved producer size =>
          if size == MemoryBytes.numeral 32 then
            (v.memoryDisplay.content.captures[producer]?).getD .empty
          else .empty
        | other => other
      match value with
      | .word expression =>
        return MemoryBytes.normalize (byteScalarExpr v (named expression)) == MemoryBytes.numeral 32
      | _ => return false
    sourceText := fun kind site offset size =>
      match kind with
      | .returndata => "return_data_slice(" ++
          (if v.memoryDisplay.content.callResults.contains site then s!"returndata{site}, " else "") ++
          offset ++ ", " ++ size ++ ")"
      | _ =>
        let source := match kind with
          | .externalCode =>
            let address := (v.rows[site]?.bind (·.inputs[0]?)).map
              (fun r => byteScalarText v (expr v r)) |>.getD "?"
            "code_at(" ++ address ++ ")"
          | _ => kind.text
        source ++ "[" ++ offset ++ ", length=" ++ size ++ "]"
  }

def byteCode (v : View) (pc : Nat) (value : MemoryBytes.Value) : Reading.ByteText.Code :=
  Reading.ByteText.render (byteContext v pc) pc value

def byteAssignment (v : View) (pc : Nat) (value : MemoryBytes.Value) (target : String) : String :=
  Reading.ByteText.renderAssignment (byteContext v pc) pc value target

/-- A phi argument is an edge computation, after the predecessor's last
    instruction. Do not reuse the pre-instruction name/layout cache or a
    destination occurrence's scalar substitutions for that environment. -/
private def regionEdgeView (v : View) : View :=
  {v with
    bindings := {}
    arrival := none
    arguments := {}
    sources := {}
    selected := none
    assigned := none
    inlineSamples := {}}

private def regionEdgeContext (v : View) (edge : MemoryBytes.RegionEdgeValue) : Reading.ByteText.Context :=
  let v := regionEdgeView v
  let prepare := fun expression => Reading.CaptureValues.captureSamples
    (byteScalarExpr v (Reading.CaptureValues.captureSamples expression))
  {byteContext v edge.source with
    analyze := id
    layout := fun _ => none
    facts := {ranges := edge.facts}
    prepare := prepare
    sampledRef := fun _ => false
    legacyText := byteTextWith v (fun expression => printExpr v (prepare expression))
    abiOffset := fun _ => false}

/-- Coverage of the actual predecessor by `paths` is a frontend obligation.
    Feasible paths must all provide an old binding. In particular a CALL at
    this very edge source is available only in this post-instruction scope. -/
def View.regionEdgeAvailable (v : View) (edge : MemoryBytes.RegionEdgeValue) : Bool :=
  match v.regionAvailability with
  | some cached => cached.lookup edge
  | none => Reading.RegionAvailability.edge v.memoryDisplay.content.callResults edge

/-- The production cached path is exactly the original checker, including
    unavailable old regions and paths made infeasible by local facts. -/
theorem View.regionEdgeAvailable_eq (v : View) (edge : MemoryBytes.RegionEdgeValue) :
    v.regionEdgeAvailable edge =
      Reading.RegionAvailability.edge v.memoryDisplay.content.callResults edge := by
  cases found : v.regionAvailability with
  | none => simp only [View.regionEdgeAvailable,found]
  | some cached => simpa only [View.regionEdgeAvailable,found] using cached.lookup_eq edge

theorem View.regionEdgeAvailable_region_absent (v : View) (edge : MemoryBytes.RegionEdgeValue)
    (reference : MemoryBytes.RegionRef) (size : Expr)
    (absent : edge.regions.contains reference = false)
    (pathAbsent : MemoryBytes.AvailablePath.permits edge.facts edge.paths
      (fun path => path.regions.contains reference) = false) :
    v.regionEdgeAvailable {edge with value := .region reference size} = false := by
  rw [View.regionEdgeAvailable_eq]
  simp only [Reading.RegionAvailability.edge,Reading.ValueAvailability.check,absent,pathAbsent,
    Bool.or_false,Bool.and_false]

/-- Check the whole published region interface before any reading omission.
    A malformed tuple or unavailable incoming binding cannot be repaired by
    silently dropping its declaration while retaining region consumers. -/
def View.regionInterfacesAvailable (v : View) : Bool :=
  match v.regionAvailability with
  | some cached => cached.accepted
  | none => Reading.RegionAvailability.interfaces v.rows v.memoryDisplay.content

theorem View.regionInterfacesAvailable_eq (v : View) :
    v.regionInterfacesAvailable =
      Reading.RegionAvailability.interfaces v.rows v.memoryDisplay.content := by
  cases found : v.regionAvailability with
  | none => simp only [View.regionInterfacesAvailable,found]
  | some cached => simpa only [View.regionInterfacesAvailable,found] using cached.correct

/-- This retains the original full interface formula with the public edge
    checker in every predecessor position, rather than replacing it with a
    weaker membership or a successful-plan flag. -/
theorem View.regionInterfacesAvailable_eq_with_edges (v : View) :
    v.regionInterfacesAvailable = Reading.RegionAvailability.interfacesWith
      v.rows v.memoryDisplay.content v.regionEdgeAvailable := by
  rw [View.regionInterfacesAvailable_eq]
  have same : v.regionEdgeAvailable =
      Reading.RegionAvailability.edge v.memoryDisplay.content.callResults :=
    funext fun edge => v.regionEdgeAvailable_eq edge
  rw [same]
  rfl

/-- The public region declaration denotes one simultaneous tuple. Arguments
    stay in lazy predecessor scopes, even if formatting needs local byte or
    scalar statements. It is never a sequence of overwriting assignments. -/
def regionParameters (v : View) (header : Nat) : List String :=
  match Reading.RegionBytes.group header v.memoryDisplay.content.regionPhis with
  | none => []
  | some binding => [Reading.RegionBytes.render binding fun edge =>
      Reading.ByteText.render (regionEdgeContext v edge) edge.source edge.value]

def View.retainedCapture (v : View) (pc : Nat) : Option MemoryBytes.Value :=
  if v.readingDeadCaptures.contains pc then none else
    v.readingCaptures[pc]? <|> v.memoryDisplay.content.captures[pc]?

def byteCapture (v : View) (pc : Nat) : Option String :=
  (v.retainedCapture pc).map fun value =>
    byteAssignment v pc value (v.captureName pc)

theorem byteCapture_isSome (v : View) (pc : Nat) :
    (byteCapture v pc).isSome = (v.retainedCapture pc).isSome := by
  simp [byteCapture]

/-- One output binding denotes the full immutable buffer. The residual
    output window, when present, still describes the actual prefix write and
    is not confused with the returned buffer's length. A zero-capacity call
    may still return arbitrary bytes and therefore still binds returndata. -/
private def callResultLhs (v : View) (pc : Nat) (lhs : String) : String :=
  if v.memoryDisplay.content.callResults.contains pc then
    let flag := (((v.rows[pc]?).bind (·.output)).map (refNameBare v)).getD "_"
    "(" ++ flag ++ s!", returndata{pc}) = "
  else lhs

private def callOutputEmpty (v : View) (pc : Nat) : Bool :=
  (v.memoryDisplay.content.callResults[pc]?).any fun result =>
    byteScalarExpr v result.outputCapacity == MemoryBytes.numeral 0

private def byteConsumerWith (v : View) (pc : Nat) (op : UInt8) (args : List String)
    (lhs data : String) : Option String := do
  let arg (i : Nat) := args[i]?.getD "?"
  if op == 0x20 then return lhs ++ "keccak256(" ++ data ++ ")"
  if op == 0xf3 || op == 0xfd then
    let cases := v.payloadCases.getD pc []
    if op == 0xfd && !cases.isEmpty then
      -- Keep exact-byte payload annotations: noncanonical padding must still
      -- fall through to the original recovered bytes rather than an ABI value.
      return "revert_bytes(match_bytes(" ++ data ++ ", cases = [" ++
        String.intercalate ", " (cases.map Payload.describe) ++ "], otherwise = original))"
    return (if op == 0xf3 then "return_bytes(" else "revert_bytes(") ++ data ++ ")"
  if 0xa0 ≤ op && op ≤ 0xa4 then
    return "log" ++ toString (op.toNat-0xa0) ++ "(" ++ String.intercalate ", " (data :: args.drop 2) ++ ")"
  if op == 0xf0 || op == 0xf5 then
    return lhs ++ (if op == 0xf0 then "evm.create(" else "evm.create2(") ++
      "value=" ++ arg 0 ++ ", init_code=" ++ data ++
      (if op == 0xf5 then ", salt=" ++ arg 3 else "") ++ ")"
  let i ← MemoryBytes.consumerIndex op
  guard ([0xf1,0xf2,0xf4,0xfa].contains op)
  let name := if op == 0xf1 then "call" else if op == 0xf2 then "callcode"
    else if op == 0xf4 then "delegatecall" else "staticcall"
  let fields := ["gas=" ++ arg 0,"target=" ++ arg 1] ++
    (if i == 3 then ["value=" ++ arg 2] else []) ++
    ["input_data=" ++ data] ++
    (if callOutputEmpty v pc || (v.memoryDisplay.content.callResults.contains pc &&
        !v.memoryDisplay.callOutputVisible pc) then [] else
      match v.memoryDisplay.frameOutputs[pc]? with
      | some o => [s!"output_offset=frame{pc}.start", "output_size=" ++ numeral o.capacity]
      | none => ["output_offset=" ++ arg (i+2),"output_size=" ++ arg (i+3)])
  return callResultLhs v pc lhs ++ "evm." ++ name ++ "(\n    " ++ String.intercalate ",\n    " fields ++ "\n)"

private def literalRevert (data : ByteArray) : String :=
  match MemoryPresentation.ConstantWindow.errorString? data with
  | some message => "revert Error(" ++ reprStr message ++ ")"
  | none => "revert_bytes(" ++ Payload.describe data.toList ++ ")"

private def byteConsumer (v : View) (pc : Nat) (op : UInt8) (args : List String)
    (lhs : String) (value : MemoryBytes.Value) : Option String := do
  let ctx := byteContext v pc
  let finish := fun (code : Reading.ByteText.Code) => do
    return code.finish (← byteConsumerWith v pc op args lhs code.value)
  if op == 0xfd then
    if let some data := v.memoryDisplay.constantWindows[pc]? then return literalRevert data
    let plan := ctx.planFor value
    if let some bytes := Reading.ConstantBytes.materialize? plan then return literalRevert bytes.val
    return ← finish (Reading.ByteText.renderPlan ctx pc plan)
  if (Graph.callOutputIndex? op).isSome then return ← finish (Reading.ByteText.renderCallData ctx pc value)
  return ← finish (Reading.ByteText.render ctx pc value)

private def reusable (start stop : Nat) : Expr → Nat
  | .ref (.entry b _) => if start == b then 100 else 1
  | .ref (.word pc) => if start ≤ pc && pc < stop then 100 else 1
  | .lit _ => 1
  | .sampledHash _ => 100
  | .sampledUnary _ op a => (if IR.DefUse.ordered op then 100 else 1)+reusable start stop a
  | .unary _ a => 1+reusable start stop a
  | .binary _ a b => 1+reusable start stop a+reusable start stop b
  | .ternary _ a b c => 1+reusable start stop a+reusable start stop b+reusable start stop c

def View.generic (v : View) : View := {v with bindings := {},arrival := none, arguments := {}, sources := {}, selected := none, assigned := none,memoryEntry := none}

/-- A placed, guarded destination may be absent from the discovery hints.
    Both jump opcodes have a single post-pop stack on all successful targets. -/
def View.edge? (v : View) (dest pred : Nat) : Option Incoming :=
  (v.incoming.getD dest #[]).find? (·.source == pred) <|> do
    guard ((v.rows[dest]?).any (·.instruction.opcode == 0x5b))
    return ⟨pred,← v.jumpStacks[pred]?⟩

/-- A source-tail boundary still retains explicit words on real incoming
    edges. Only its implicit, frame-relative tail stops being recursively
    equated with another caller's tail. Collapsed headers use their admitted
    external entry when describing initial builder parameters. -/
def View.entrySources (v : View) (pc depth : Nat) : Option (List Ref) := do
  let incomingAt (pc : Nat) := match v.collapsed[pc]? with
    | some summary => (v.edge? pc summary.entryPC).toArray
    | none => v.incoming.getD pc #[]
  if v.sourceBoundary pc depth then
    let tail ← Reading.FrameDemand.closeProducers (fun at_ => (incomingAt at_).toList.map (·.stack))
      pc (v.frameBoundaries.getD pc depth) (min 2000000 (128*v.rows.size+2048))
    return tail.sources
  return (incomingAt pc).toList.map fun edge => edge.stack.peek depth

/-- Existing, unique predecessor for this *occurrence*. A reference in the new
    block may be redefined before use, so such an argument must be bound at
    entry. Joins, public labels and loop headers start with generic arguments. -/
def View.atEdge (v : View) (pc : Nat) (source : Option Nat) : View := Id.run do
  let some pred := source | return v.generic
  let some incoming := v.edge? pc pred |
    if (v.owners[pred]?).any (fun owner => v.owners[pc]? == some owner) then return v else return v.generic
  let stop := v.blockEnds.getD pc pc
  let live := v.depths.getD pc []
  let limit := min 64 (max 24 (live.foldl max 0 + 1))
  let mut replacements := {}
  let mut arguments := {}
  for d in [:limit] do
    let r := SSA.Ref.entry pc d
    if v.sourceBoundary pc d then continue
    let value := boundExpr v (expr v (incoming.stack.peek d))
    if live.contains d then arguments := arguments.insert d value
    let cost := reusable pc stop value
    if cost == 1 || (cost ≤ 5 && v.uses.getD r 0 ≤ 1) then
      replacements := replacements.insert r value
  return {v.generic with arrival := some (pred,pc), arguments, bindings := replacements}

/-- Only specialize an inlined occurrence when every returning edge supplies
    the same expression. Public entries continue to accept the physical stack. -/
def View.atOrigins (v : View) (pc : Nat) : Origins → View
  | .known [pred] => v.atEdge pc (some pred)
  | .known (a::b::rest) => Id.run do
    let pcs := a::b::rest
    let some edges := pcs.mapM (v.edge? pc) | return v.generic
    let v := v.generic
    let mut bindings := {}
    for d in v.depths.getD pc [] do
      if v.sourceBoundary pc d then continue
      let some rhs := SSA.common? (edges.map fun edge => expr v (edge.stack.peek d)) | continue
      if reusable pc (v.blockEnds.getD pc pc) rhs.val == 1 then
        bindings := bindings.insert (.entry pc d) rhs.val
    return {v with selected := some (pc,pcs),bindings}
  | _ => v.generic

/-- Sparse additional demands come from the selected structured listing.
    Chase another physical edge only for values the reader actually sees. -/
def View.demandArguments (v : View) (params : Std.HashSet BlockArguments.Parameter) : Option View := Id.run do
  let incoming := params.toList.filterMap fun p => match p.point with
    | .block pc => some (pc,p.slot)
    | _ => none
  let mut v := v
  let mut changed := false
  for (pc,slot) in incoming.mergeSort (fun a b => decide (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2)) do
    if slot ≥ 1024 || v.owners[pc]? != some pc || v.sourceBoundary pc slot then continue
    let ref := Ref.entry pc slot
    let ds := v.depths.getD pc []
    if !ds.contains slot then
      v := {v with depths := v.depths.insert pc (slot::ds)}
      changed := true
    if !v.names.contains ref then
      v := {v with
        names := v.names.insert ref s!"value{v.nextValue}"
        escapingParams := v.escapingParams.insert ref
        demanded := v.demanded.insert ref
        nextValue := v.nextValue+1}
      changed := true
    else if !v.demanded.contains ref then
      v := {v with escapingParams := v.escapingParams.insert ref, demanded := v.demanded.insert ref}
      changed := true
  return if changed then some v else none

/-- These sources belong to this occurrence of a real block entry. A named
    value that must survive a join is captured on entry before any redefinition. -/
def View.withSources (v : View) (pc : Nat) (words : Reading.Operand.WordSources) : View := Id.run do
  if words.isEmpty || v.owners[pc]? != some pc then return v
  let stop := v.blockEnds.getD pc pc
  let mut v := v
  for (src,d) in words.toList.zipIdx do
    if v.sourceBoundary pc d then continue
    let some e := src.bind v.sourceExpr | continue
    let r := Ref.entry pc d
    v := {v with sources := v.sources.insert r e, arguments := v.arguments.insert d e}
    if reusable pc stop e == 1 && !v.demanded.contains r then
      v := {v with bindings := v.bindings.insert r e}
  return v

def View.atBlock (v : View) (pc : Nat) : View :=
  v.withSources pc (v.regionSources.getD pc #[])

def View.afterMoves (v : View) (pc : Nat) (from_ : Origins) : View :=
  {(v.generic.atOrigins pc from_).atBlock pc with assigned := some pc}

/-- Parallel block arguments on an actual source edge. Missing provenance binds
    the physical incoming stack. Omitting an identity on a backedge preserves it. -/
def moves (v : View) (dest : Nat) (pred : Option Nat) (initial := false)
    (provided : Std.HashMap Ref Expr := {}) (words : Reading.Operand.WordSources := #[]) : Option String := Id.run do
  let ds := (v.depths.getD dest []).mergeSort
  let edge : Option Incoming := pred.bind (v.edge? dest)
  let mut fields : Array Reading.CopyText.Field := #[]
  let mut bindings := #[]
  let mut needsInput := false
  let stack : Stack := (edge.map Incoming.stack).getD ⟨dest,0,[]⟩
  for (d,r) in stack.arguments ds do
    let target := SSA.Ref.entry dest d
    if !v.needsEntryBinding dest d (provided.contains target) then continue
    let sampled := if initial && v.arrival == pred.map (·,dest) then v.arguments[d]? else none
    let origin := (Reading.Operand.lookup words d).bind v.sourceExpr
    let value := origin.getD (sampled.getD (boundExpr v (expr v r)))
    if !initial && edge.isSome && value == .ref target then continue
    let name := refNameBare v target
    let resolved := edge.isSome || origin.isSome || sampled.isSome
    let arg := if resolved then printExpr v value else s!"stack@{dest}[{d}]"
    let field := if resolved then assignmentField v target value else
      {target := v.entryRef target, name, value := arg}
    fields := fields.push field
    if v.edgeMoves && edge.isNone then
      bindings := bindings.push (d,if resolved then name ++ " = " ++ arg else name)
      needsInput := needsInput || !resolved
  if fields.isEmpty then return none
  if needsInput then return some (s!"receive @{dest}" ++ BlockArguments.signature bindings.toList)
  return some (assignmentText v fields.toList)

def operand (v : View) (pc index : Nat) : Expr :=
  let r := (v.rows[pc]?.bind fun l => l.inputs[index]?).getD (.entry pc index)
  expr v r

def condition (v : View) (pc : Nat) (want : Bool) : String :=
  let (e,sense) := (boundExpr v (operand v pc 1)).predicate want
  if let .binary op x y := e then
    let cmp : Option String := match op with
      | 0x10 => some (if sense then "<" else ">=")
      | 0x11 => some (if sense then ">" else "<=")
      | 0x14 => some (if sense then "==" else "!=")
      | _ => none
    if let some sym := cmp then returnText x sym y else fallback e sense
  else fallback e sense
where
  returnText (a : Expr) (sym : String) (b : Expr) := formatExpr v a ++ " " ++ sym ++ " " ++ formatExpr v b
  fallback (e : Expr) (sense : Bool) :=
    match e with
    | .lit w => toString ((w.toNat != 0) == sense)
    | _ => formatExpr v e ++ (if sense then " != 0" else " == 0")

/-- Default incoming values cover arbitrary entry and any undiscovered edge.
    Only actual source predecessors select a named phi argument. -/
def parameters (v : View) (pc : Nat) : List String := Id.run do
  if v.assigned == some pc then return []
  let depths := (v.depths.getD pc []).mergeSort.filter fun d =>
    v.needsEntryBinding pc d (v.bindings.contains (.entry pc d))
  if depths.isEmpty then return []
  if let some (from_,to) := v.arrival then
    if pc == to then
      if let some edge := v.edge? pc from_ then
        let fields := depths.map fun d =>
          assignmentField v (.entry pc d) (v.arguments.getD d (expr v (edge.stack.peek d)))
        return [assignmentText v fields]
  let (sampled,depths) := depths.partition (fun d => v.sources.contains (.entry pc d))
  let assignments := if sampled.isEmpty then [] else
    [assignmentText v (sampled.map fun d =>
      assignmentField v (.entry pc d) (v.sources[Ref.entry pc d]?.getD (.ref (.entry pc d))))]
  let chosen : Option (List Nat) := v.selected.bind fun (at_,pcs) => if pc == at_ then some pcs else none
  let edges := if let some pcs := chosen then pcs.filterMap (v.edge? pc) else (v.incoming.getD pc #[]).toList.take 16
  if edges.isEmpty then
    if v.edgeMoves || v.formalInputs then
      let params := depths.map fun d => (d,refNameBare v (.entry pc d))
      return if params.isEmpty then assignments else assignments ++ [s!"receive @{pc}" ++ BlockArguments.signature params]
    return assignments ++ (depths.filterMap fun d => v.names[Ref.entry pc d]?.map fun name => s!"{name} = stack@{pc}[{d}]")
  let mut result := []
  for depth in depths do
    let groups := SSA.group (edges.map fun e => (e.source,e.stack.peek depth))
    let arms := groups.map fun (pcs,r) =>
      (String.intercalate " | " (pcs.map (fun x => s!"@{x}"))) ++ ": " ++ formatExpr v (expr v r)
    let other := if v.edgeMoves || v.formalInputs then entryParam v pc depth else s!"stack[{depth}]"
    let arms := if chosen.isSome then arms else arms ++ ["otherwise: " ++ other]
    result := s!"{refNameBare v (.entry pc depth)} = phi({String.intercalate ", " arms})" :: result
  return assignments ++ result.reverse

/-- Render the frame exit after its prefix, keeping the observed byte for an
    invalid instruction and the actual memory slice for RETURN and REVERT. -/
def haltText (halt : HaltOp) (arg : Nat → String) (payloads : List (List UInt8) := []) : String :=
  match halt with
  | .stop => "stop"
  | .invalid b => "invalid(" ++ hex [b.val] ++ ")"
  | .selfdestruct => "evm.selfdestruct(" ++ arg 0 ++ ")"
  | .return_ | .revert_ =>
    let slice := "memory[" ++ arg 0 ++ ", length=" ++ arg 1 ++ "]"
    if halt == .return_ then "return_bytes(" ++ slice ++ ")"
    else if payloads.isEmpty then "revert_bytes(" ++ slice ++ ")"
    else "revert_bytes(match_bytes(" ++ slice ++ ", cases = [" ++
      String.intercalate ", " (payloads.map Payload.describe) ++ "], otherwise = original))"

private def boundAddressOperand (v : View) : Expr → Bool
  | .lit _ | .ref (.entry ..) => true
  | .ref (.word pc) => !v.inlineSamples.contains pc
  | .unary _ a => boundAddressOperand v a
  | .binary _ a b => boundAddressOperand v a && boundAddressOperand v b
  | .ternary _ a b c => boundAddressOperand v a && boundAddressOperand v b && boundAddressOperand v c
  | .sampledHash .. | .sampledUnary .. => false

/-- This is still a physical word access. Only recover the address on this
    occurrence, after normal operand selection. Scalar samples must stay at
    their original positions when commuting the addressing arithmetic. -/
private def indexedLocation (v : View) (line : Line) : Option String := do
  guard (line.instruction.opcode == 0x51 || line.instruction.opcode == 0x52)
  guard (v.memoryDisplay.memory.contains line.pc)
  let ref ← line.inputs[0]?
  let address := boundExpr v (expr v ref)
  let (base,idx) ← (do
    let ⟨access,_⟩ ← Reading.MemoryOperands.indexedAddress? address
    guard (MemoryBytes.ByteQuery.scalarTotal address && boundAddressOperand v address)
    return (access.base,access.index)) <|> do
      let (b,i) ← v.memoryDisplay.arrays.elements[line.pc]?
      let base := boundExpr v (expr v b)
      let idx := boundExpr v (expr v i)
      guard ([base,idx].all (fun e => MemoryBytes.ByteQuery.scalarTotal e && boundAddressOperand v e))
      return (base,idx)
  return "word_array_at(" ++ printExpr v base ++ ")[" ++ printExpr v idx ++ "]"

private def wordStore (v : View) (line : Line) (address data : String) : String :=
  match indexedLocation v line with
  | some location => location ++ " = " ++ data
  | none => "mstore(" ++ address ++ ", " ++ data ++ ")"

private def packedEntryWords (v : View) (owner : Nat) : Reading.Operand.WordSources :=
  (v.regionSources[owner]? <|> (v.memoryEntry.bind fun (pc,words) =>
    if pc == owner then some words else none)).getD #[]

/-- The old pointer word comes from the actual first MLOAD of this builder.
    A view without a matching incoming path must include all source contexts. -/
private def wordNodes (v : View) (pc : Nat) : Option (List Nat) := do
  let (ownerPC,priorPC) ← v.memoryDisplay.wordSites[pc]?
  let t ← v.memoryDisplay.contextWindows
  let pack := v.memoryDisplay.packedHashes
  let literals := (packedEntryWords v ownerPC).toList.zipIdx.filterMap fun (source,depth) =>
    match source with | some (.literal w) => some (depth,w) | _ => none
  let ownerPath := v.memoryPath.filter (·.pc == ownerPC)
  let nodes := pack.select (t.nodesAt ownerPath ownerPC) literals
  if nodes.isEmpty then failure
  let owner := some {pc := ownerPC,nodes : MemoryPresentation.ContextWindow.Cursor}
  let viaOwner ← if ownerPC == pc then owner else t.follow owner ownerPC priorPC pc
  let direct := v.memoryPath.bind fun path =>
    if path.pc == pc then some path
    else if ownerPC < path.pc && path.pc ≤ priorPC then t.follow (some path) path.pc priorPC pc
    else none
  return if let some cursor := direct then viaOwner.nodes.filter cursor.nodes.contains else viaOwner.nodes

private def scopedWord (v : View) (pc : Nat) : Option Nat := do
  let fixed := v.memoryDisplay.packedHashes.fixedBases[pc]?
  let origins := v.memoryDisplay.forwarding.partialValues[pc]?
  guard (fixed.isSome || origins.isSome)
  let nodes ← wordNodes v pc
  (do return (← MemoryPresentation.ContextWindow.agreed (← fixed) nodes).val) <|> do
    let result ← MemoryPresentation.ContextWindow.agreed (← origins) nodes
    let .literal w := result.val | none
    return w.toNat

private def packedField (v : View) (field : MemoryPresentation.PackedHash.Field) : String := Id.run do
  let wordText := fun ref => Id.run do
    if let .entry owner depth := ref then
      if let some (.literal value) := Reading.Operand.lookup (packedEntryWords v owner) depth then
        return numeral value
    return formatExpr v (expr v ref)
  let bits := field.width*8
  match field.operand with
  | .literal w =>
    let data := (IR.be32 w).extract 0 field.width
    return s!"bytes{field.width}(" ++ hex data.toList ++ ")"
  | .word ref => return "bytes32(" ++ wordText ref ++ ")"
  | .shifted ref .. =>
    let cast := if field.width == 20 then "address" else "uint" ++ toString bits
    return cast ++ "(" ++ wordText ref ++ ")"

/-- A captured scalar or byte may remain visible outside the packed
    allocation. Preserve those bindings at their source writing occurrence. -/
private def packedBindings (v : View) (row : Line) (word : String) : Option String := Id.run do
  let names := ((v.scalarStore row.pc).map (fun n => s!"mem{n}")).toList ++
    ((v.memoryDisplay.buffers.captures[row.pc]?).map (fun n => s!"lastWord{n}")).toList ++
    (if v.memoryDisplay.packedHashes.exportedWords.contains row.pc then [s!"word@{row.pc}"] else [])
  if let first :: rest := names then
    let lines := [first ++ " = " ++ word] ++ rest.map (fun name => name ++ " = " ++ first)
    let capture := if (v.retainedCapture row.pc).isSome then [v.captureName row.pc ++ " = be32(" ++ first ++ ")"] else []
    return some (String.intercalate "\n" (lines ++ capture))
  return byteCapture v row.pc

private def packedInstruction (v : View) (row : Line) (f : MemoryPresentation.PackedHash.Packet)
    (role : MemoryPresentation.PackedHash.Role) : Option String := Id.run do
  let name := s!"packed{f.hash}"
  let bound := fun ref => formatExpr v (expr v ref)
  let out := fun value => refNameBare v (.word row.pc) ++ " = " ++ value
  match role with
  | .field => return packedBindings v row ((row.inputs[1]?).map bound |>.getD "?")
  | .header => return packedBindings v row (name ++ ".written_length")
  | .cursor => return packedBindings v row (name ++ ".next")
  | .length => return if v.readingDead.contains row.pc then none else some (out (name ++ ".length"))
  | .hash => return some (out ("keccak256(" ++ name ++ ".data)"))
  | .reload =>
    let args := String.intercalate ", " (f.fields.map (packedField v))
    let slot := numeral (UInt256.ofNat f.slot)
    let normal := do
      let base ← scopedWord v f.anchor
      let p := UInt256.ofNat base
      let _ ← f.normal? p
      return numeral (f.head p)
    let value := match normal with
      | some head =>
        "memory.allocatePacked(at=" ++ head ++ ", data=abi.encodePacked(" ++ args ++ "), cursor_slot=" ++ slot ++
          ", trailing_bytes=" ++ toString (32-(f.fields.getLast?.map (·.width)).getD 32) ++ ")"
      | none =>
        "memory.packWords(base=" ++ bound (.word f.anchor) ++ ", header_offset=" ++
          numeral (UInt256.ofNat f.headOffset) ++ ", cursor_slot=" ++ slot ++ ", fields=[" ++ args ++ "])"
    let capture := if v.live.contains (.word row.pc) then "\n" ++ out (name ++ ".header") else ""
    return some (name ++ " = " ++ value ++ capture)

private def objectScalar (v : View) (r : Ref) : String := Id.run do
  if let .word pc := r then
    if let some n := scopedWord v pc then return numeral (UInt256.ofNat n)
  return formatExpr v (expr v r)

private def copyInstruction (v : View) (r : Line) (obj : MemoryObjects.Copy) (role : MemoryObjects.CopyRole) :
    Option String := Id.run do
  if role != .payload then
    return packedBindings v r ((r.inputs[1]?).map (fun x => formatExpr v (expr v x)) |>.getD "?")
  let name := s!"buffer{obj.copy}"
  let base := objectScalar v obj.base
  let n := objectScalar v obj.count
  let src := objectScalar v obj.offset
  let slot := numeral obj.slot
  let rhs := match obj.kind with
    | .calldataWords => s!"memory.copyCalldataWords(at={base}, count={n}, source_offset={src}, cursor_slot={slot}, trailing_bytes=32)"
    | .returnBytes =>
      let snap := match obj.count with
        | .word pc => ((v.memoryDisplay.content.returnDataSizes[pc]?).filter v.memoryDisplay.content.callResults.contains).map (fun site => s!"returndata{site}")
        | _ => none
      s!"memory.copyReturnBytes(at={base}, data={snap.getD "evm.returndata()"}, cursor_slot={slot})"
  let capture := if (v.retainedCapture r.pc).isSome then "\n" ++ v.captureName r.pc ++ " = " ++ name ++ ".data" else ""
  return some (name ++ " = " ++ rhs ++ capture)

private def frameInput (v : View) (f : MemoryObjects.WordFrame) : String :=
  let data := f.fields.map (fun field => match field.operand with
    | .literal w => numeral w
    | .word _ => s!"field{field.site}"
    | .shifted .. => packedField v field)
  match f.selector with
  | some sel => "abi.encodeWithSelector(" ++ String.intercalate ", " (hex ((IR.be32 sel).extract 0 4).toList :: data.drop 1) ++ ")"
  | none => "abi.encode(" ++ String.intercalate ", " data ++ ")"

private def frameInstruction (v : View) (row : Line) (f : MemoryObjects.WordFrame) (role : MemoryObjects.FrameRole)
    (args : List String) : Option String := Id.run do
  let name := s!"frame{f.consumer}"
  match role with
  | .field =>
    let rhs := args[1]?.getD "?"
    if f.fields.any (fun field => field.site == row.pc && (field.operand matches .word _)) then
      let id := s!"field{row.pc}"
      return some (id ++ " = " ++ rhs ++ ((packedBindings v row id).map ("\n" ++ ·)).getD "")
    return packedBindings v row rhs
  | .consumer =>
    let lhs := row.output.map (fun r => refNameBare v r ++ " = ") |>.getD ""
    return byteConsumerWith v row.pc row.instruction.opcode args lhs (name ++ ".data")
  | .reload =>
    let p? := match f.base with | .word pc => scopedWord v pc | _ => none
    let ordinary := p?.any fun base => (f.ordinary? (UInt256.ofNat base)).isSome
    let operator := if ordinary then "memory.abiFrame" else "memory.cursorFrame"
    let invocation := operator ++ "(at=" ++ objectScalar v f.base ++ ", cursor_slot=" ++ numeral f.slot ++
      ", fields=" ++ frameInput v f ++ ")"
    let q := if v.live.contains (.word row.pc) && !v.readingDead.contains row.pc then "\n" ++ refNameBare v (.word row.pc) ++ " = " ++ name ++ ".start" else ""
    return some (name ++ " = " ++ invocation ++ q)

private def capturedField (v : View) (row : Line) (f : MemoryPresentation.PackedHash.Field) (rhs : String) :=
  if f.operand matches .word _ then
    let id := s!"field{row.pc}"
    some (id ++ " = " ++ rhs ++ ((packedBindings v row id).map ("\n" ++ ·)).getD "")
  else packedBindings v row rhs

private def fieldValue (f : MemoryPresentation.PackedHash.Field) :=
  match f.operand with | .literal w => numeral w | _ => s!"field{f.site}"

private def dynamicInstruction (v : View) (l : Line) (args : List String) : Option (Option String) := do
  let dyn := v.memoryDisplay.dynamicABI
  let rhs := args[1]?.getD "?"
  if let some last := dyn.headStores[l.pc]? then
    let h ← dyn.heads[last]?
    let f ← h.fields.find? (·.site == l.pc)
    let binding := capturedField v l f rhs
    if l.pc != last then return binding
    let selector ← h.fields.head?
    let sel := match selector.operand with | .literal w => hex ((IR.be32 w).extract 0 4).toList | _ => s!"first4(be32({fieldValue selector}))"
    let fields := String.intercalate ", " ((h.fields.drop 1).dropLast.map fieldValue)
    let tail := fieldValue f
    let effect := s!"head{last} = memory.beginDynamicABI(at={objectScalar v h.base}, selector={sel}, words=[{fields}], tail_offset={tail})"
    return some (String.intercalate "\n" (binding.toList ++ [effect]))
  let (site,role) ← dyn.roles[l.pc]?
  let f ← dyn.packets[site]?
  let id := s!"packet{site}"
  match role with
  | .field => return capturedField v l (← f.fields.find? (·.site == l.pc)) rhs
  | .reload =>
    let inputs := String.intercalate ", " (hex ((IR.be32 f.selector).extract 0 4).toList :: f.fields.map fieldValue)
    let value := s!"{id} = memory.buildSelectorBytes(at={objectScalar v f.base}, cursor_slot={numeral f.slot}, fields=abi.encodeWithSelector({inputs}))"
    let bind := if v.live.contains (.word l.pc) then ["v" ++ toString l.pc ++ " = " ++ id ++ ".header"] else []
    return some (String.intercalate "\n" (value::bind))
  | .header => return packedBindings v l (id ++ ".written_length")
  | .cursor => return packedBindings v l (id ++ ".next")
  | .selectorRead => return none
  | .patch =>
    let result := id ++ ".selector_word"
    let exported := match f.value with | .word pc => [refNameBare v (.word pc) ++ " = " ++ result] | _ => []
    let binds := exported ++ (packedBindings v l result).toList
    return if binds.isEmpty then none else some (String.intercalate "\n" binds)

private def instructionCore (v : View) (l : Line) : Option String := Id.run do
  let op := l.instruction.opcode
  let args := l.inputs.map fun r => formatExpr v (expr v r)
  let rule := v.memoryRule l.pc
  let plan := v.memoryDisplay
  if plan.outputBuffers.consumers.contains l.pc then
    if let some idx := MemoryBytes.consumerIndex op then
      let data := s!"output{l.pc}.read(at={args[idx]?.getD "?"}, length={args[idx+1]?.getD "?"}, on_gap=memory)"
      let lhs := l.output.map (fun r => refNameBare v r ++ " = ") |>.getD ""
      if let some txt := byteConsumerWith v l.pc op args lhs data then return some txt
  if let some site := plan.outputBuffers.cursors[l.pc]? then
    if !v.readingDead.contains l.pc && !v.values.contains l.pc && !plan.content.loads.contains l.pc &&
        !plan.loads.contains l.pc && !plan.buffers.loads.contains l.pc && rule.word.isNone then
      return some (refNameBare v (.word l.pc) ++ s!" = output{site}.cursor")
  if let some rendered := dynamicInstruction v l args then return rendered
  if let some a := plan.arrays.reserves[l.pc]? then
    let group := s!"array{l.pc}"
    let line := s!"{group} = memory.reserveWords(at={objectScalar v a.base}, count={objectScalar v a.count}, cursor_slot={numeral a.slot})"
    return some (line ++ ((packedBindings v l (group ++ ".next")).map ("\n" ++ ·)).getD "")
  if plan.arrays.headers.contains l.pc then return packedBindings v l (args[1]?.getD "?")
  if let some move := plan.moves.moves[l.pc]? then
    let text := objectScalar v
    let owner := (plan.outputBuffers.writes[l.pc]?).map (fun pc => s!"output{pc}") |>.getD "memory"
    let operation := match move with
      | .copy src dst => s!"{owner}.copyWord(from={text src}, to={text dst})"
      | .masked src dst mask => s!"{owner}.copyMaskedWord(from={text src}, to={text dst}, preserve={text mask})"
      | .selector dst w => s!"{owner}.writeSelector(at={text dst}, selector={hex ((IR.be32 w).extract 0 4).toList})"
      | .clearBits dst m => s!"{owner}.clearWordBits(at={text dst}, mask={text m})"
    let name := s!"move{l.pc}"
    let w := name ++ ".word"
    let bindings := packedBindings v l w
    let bindings := if (v.retainedCapture l.pc).isSome && (v.scalarStore l.pc).isNone &&
        !plan.buffers.captures.contains l.pc && !plan.packedHashes.exportedWords.contains l.pc then
      some (v.captureName l.pc ++ " = be32(" ++ w ++ ")") else bindings
    let exported : Option String := do
      let .word source ← l.inputs[1]? | none
      guard (plan.moves.internal.contains source)
      return refNameBare v (.word source) ++ " = " ++ w
    let uses := exported.toList ++ bindings.toList
    return some (if uses.isEmpty then operation else String.intercalate "\n" ((name ++ " = " ++ operation)::uses))
  if plan.moves.internal.contains l.pc then return none
  if let some (object,role) := plan.copyObjects.roleAt l.pc then return copyInstruction v l object role
  if plan.copyObjects.zeroFills.contains l.pc then
    let effect := "memory.clearFromCalldataEnd(at=" ++ args[0]?.getD "?" ++ ", length=" ++ args[2]?.getD "?" ++ ")"
    return some (((byteCapture v l.pc).map (· ++ "\n")).getD "" ++ effect)
  if let some (f,role) := plan.wordFrames.atSite l.pc then
    if role != .consumer || (!plan.content.consumers.contains l.pc && rule.bytes.isNone) then
      return frameInstruction v l f role args
  if op == 0x51 && !v.values.contains l.pc && !v.readingDead.contains l.pc &&
      !plan.packedHashes.sites.contains l.pc then
    if let some base := scopedWord v l.pc then
      return some (refNameBare v (.word l.pc) ++ " = " ++ numeral (UInt256.ofNat base))
  if let some (copy,offset) := plan.joinedBytes.words[l.pc]? then
    if !v.readingDead.contains l.pc && !v.values.contains l.pc then
      let projection := if offset == 0 then ".length" else ".word(0)"
      return some (refNameBare v (.word l.pc) ++ s!" = resultBytes{copy}" ++ projection)
  if plan.arrays.lengths.contains l.pc && !v.readingDead.contains l.pc && !v.values.contains l.pc then
    return some (refNameBare v (.word l.pc) ++ " = word_array_at(" ++ args[0]?.getD "?" ++ ").length")
  if let some u := plan.returnWords[l.pc]? then
    if !v.readingDead.contains l.pc && !v.values.contains l.pc then
      let frame := s!"frame{u.call}"
      let data := s!"returndata{u.call}"
      let cap := numeral u.output.capacity
      let rhs := match u.access with
        | .cursor => s!"cursor_after_output({frame}.start, slot={numeral u.output.slot}, capacity={cap}, data={data})"
        | .word off => s!"abi.returnWordOrFrame(data={data}, frame={frame}, capacity={cap}, offset={numeral off})"
      return some (refNameBare v (.word l.pc) ++ " = " ++ rhs)
  if let some (f,role) := v.memoryDisplay.packedHashes.atSite l.pc then return packedInstruction v l f role
  if v.readingDead.contains l.pc then return none
  if v.readingDeadCaptures.contains l.pc && !v.memoryDisplay.memory.contains l.pc &&
      (v.scalarStore l.pc).isNone && !v.memoryDisplay.buffers.captures.contains l.pc then
    if op == 0x3e then
      return some ("check_return_data_range(" ++ (args[1]?.getD "?") ++ ", " ++ (args[2]?.getD "?") ++ ")")
    else return none
  if v.inlineSamples.contains l.pc then return none
  if v.memoryDisplay.stores.contains l.pc && (v.scalarStore l.pc).isNone &&
      !v.memoryDisplay.memory.contains l.pc && !v.memoryDisplay.buffers.captures.contains l.pc &&
      (v.retainedCapture l.pc).isNone then return none
  if v.flow.dead.contains l.pc && !v.locals.contains l.pc &&
      !v.memoryDisplay.content.loads.contains l.pc then return none
  if v.values.contains l.pc && (v.flow.copies.contains l.pc || pureWord op || op == 0x51 || op == 0x20 || op == 0x35 || IR.DefUse.ordered op) then return none
  if op == 0x51 || pureWord op then
    if let some value := rule.word then
      unless value matches .argument _ do return none
  if op == 0x52 && v.memoryDisplay.hiddenStores.contains l.pc &&
      !v.memoryDisplay.buffers.captures.contains l.pc &&
      !v.memoryDisplay.content.captures.contains l.pc then return none
  let name := (instrName l.instruction).toLower
  let lhs := l.output.map (fun r => refNameBare v r ++ " = ") |>.getD ""
  if op == 0x3d then
    if let some site := v.memoryDisplay.content.returnDataSizes[l.pc]? then
      return some (lhs ++ s!"uint256(length(returndata{site}))")
  if let some value := v.memoryDisplay.content.loads[l.pc]? then
    if let some read := v.memoryDisplay.localWords[l.pc]? then
      let ctx := byteContext v l.pc
      return some (lhs ++ read.text (fun e => ctx.scalarText (ctx.prepare e)))
    let code := Reading.ByteText.renderWord (byteContext v l.pc) l.pc value
    return some (code.finish (lhs ++ code.value))
  if let some value := v.memoryDisplay.content.consumers[l.pc]? then
    if let some line := byteConsumer v l.pc op args lhs value then return some line
  if v.memoryDisplay.content.callResults.contains l.pc then
    if let some index := MemoryBytes.consumerIndex op then
      let data := if (v.memoryRule l.pc).call.any (fun call => call.input.size == some 0) then "empty"
        else
          let raw := "memory[" ++ args[index]?.getD "?" ++ ", length=" ++ args[index+1]?.getD "?" ++ "]"
          match v.memoryDisplay.callShapes[l.pc]? with
          | none => raw
          | some shape => "abi.match_static(" ++ raw ++ ", selector=0x" ++ Hex.bytesToHex shape.selector ++
              ", words=" ++ toString shape.argumentStores.length ++ ", otherwise=original)"
      if let some line := byteConsumerWith v l.pc op args lhs data then return some line
  if let some capture := v.memoryDisplay.buffers.loads[l.pc]? then
    -- This is the value sampled by the last iteration, not a fresh memory
    -- read or a repeated evaluation of the source expression.
    return some (lhs ++ s!"lastWord{capture}")
  if let some offset := v.memoryDisplay.loads[l.pc]? then
    return some (lhs ++ s!"mem{offset}")
  let captureNames := ((v.scalarStore l.pc).map (fun p => s!"mem{p}")).toList ++
    (v.memoryDisplay.buffers.captures[l.pc]?.map (fun p => s!"lastWord{p}")).toList
  if let first :: rest := captureNames then
    -- Capture the value exactly once at the writing occurrence. If raw byte
    -- consumers still need the memory effect, write that capture rather than
    -- evaluating the RHS (which may contain SLOAD) for a second time.
    let capture := first ++ " = " ++ (args[1]?.getD "?") ++
      String.join (rest.map fun name => "\n" ++ name ++ " = " ++ first)
    let bytes := if (v.retainedCapture l.pc).isSome then
      s!"\nbytes{l.pc} = be32({first})" else ""
    let effect := if v.memoryDisplay.memory.contains l.pc then
      "\n" ++ wordStore v l (args[0]?.getD "?") first else ""
    return some (capture ++ bytes ++ effect)
  if v.memoryDisplay.memory.contains l.pc then
    if let some scalar := v.physicalStoreScalar l.pc then
      let effect := wordStore v l (args[0]?.getD "?") (printExpr v scalar)
      let capture := ((byteCapture v l.pc).map (· ++ "\n")).getD ""
      return some (capture ++ effect)
  if let some captured := byteCapture v l.pc then
    if !v.memoryDisplay.memory.contains l.pc then return some captured
    let effect := if op == 0x52 then
        wordStore v l (args[0]?.getD "?") s!"decode32(bytes{l.pc})"
      else if op == 0x53 then
        "mstore8(" ++ (args[0]?.getD "?") ++ s!", byte_at(bytes{l.pc}, 0))"
      else (v.memoryMode.accessText v.memoryWriters op l.pc args lhs (explicitMemory := true)).getD ""
    return some (captured ++ (if effect.isEmpty then "" else "\n" ++ effect))
  if v.memoryDisplay.hiddenStores.contains l.pc && v.memoryDisplay.content.writes.contains l.pc then
    -- Even an unused copy can fail its returndata source check. Its byte
    -- materialization is dead, but this semantic check is still visible.
    if op == 0x3e then
      return some ("check_return_data_range(" ++ (args[1]?.getD "?") ++ ", " ++ (args[2]?.getD "?") ++ ")")
    return none
  let specialized := if op == 0xfd && rule.bytes.isNone && !(v.payloadCases.getD l.pc []).isEmpty then none
    else v.memoryMode.accessText v.memoryWriters op l.pc args lhs (multilineCalls := true)
      (explicitMemory := v.memoryDisplay.memory.contains l.pc) fun idx w =>
      let ref := if op == 0x51 then v.flow.copies[l.pc]? else (v.flow.byteRefs.getD l.pc [])[idx]?.join
      (ref.map fun r => formatExpr v (expr v r)).getD w.text
  if let some line := specialized then
    if let some location := indexedLocation v l then
      if op == 0x51 then return some (lhs ++ location)
      if op == 0x52 then return some (location ++ " = " ++ args[1]?.getD "?")
    if v.memoryDisplay.memory.contains l.pc then
      if op == 0x52 && v.memoryDisplay.writers.contains l.pc then
        return some (line ++ s!"  // @{l.pc}")
      if let some origins := v.memoryDisplay.origins[l.pc]? then
        let sites := String.intercalate ", " (origins.map fun pc => s!"@{pc}")
        return some (line ++ "  // reaching writes: " ++ sites)
    return some line
  return if op == 0x5b then some s!"L{l.pc}:"
  else if let some halt := HaltOp.decode? op then
    some (haltText halt (fun n => args[n]?.getD "?") (v.payloadCases.getD l.pc []))
  else if op == 0x56 || op == 0x57 then
    let choose := Reading.matchDestination (args[0]?.getD "absent")
    some (if op == 0x57 then "if " ++ args[1]?.getD "absent" ++ " != 0 { " ++ choose ++ " }" else choose)
  else if stackMove op || literal op || (environment op).isSome then none
  else if pureWord op then (v.locals[l.pc]?).map fun e =>
    refNameBare v (.word l.pc) ++ " = " ++ formatExpr v e
  else
    some (lhs ++ "evm." ++ name ++ "(" ++ String.intercalate ", " args ++ ")")

/-! Final dependency closure uses the same expression and byte-layout choices
as instruction rendering. It never interprets rendered text. Every mutation
below changes reading metadata only; the stored executable is not an input. -/

private abbrev ReadingDependency := Reading.Finalize.Dependency

/-- Version only the writes of the closed copy region. When the reported
    interval has a gap, the consumer retains its real memory window. -/
def instruction (v : View) (l : Line) : Option String := Id.run do
  let line := instructionCore v l
  let joins := v.memoryDisplay.joinedBytes
  if let some j := joins.sentinels[l.pc]? then
    let value := s!"resultBytes{j.copy} = memory.bytesObjectAt({numeral j.sentinel})"
    return some (String.intercalate "\n" (line.toList ++ [value]))
  if joins.joins.contains l.pc then
    return some (String.intercalate "\n" (line.toList ++ [s!"resultBytes{l.pc} = buffer{l.pc}"]))
  let buffers := v.memoryDisplay.outputBuffers
  if let some out := buffers.starts[l.pc]? then
    let init := s!"output{out.call} = abi.outputBuffer(slot={numeral out.slot}, cursor={objectScalar v out.initial})"
    return some (String.intercalate "\n" (line.toList ++ [init]))
  if let some call := buffers.writes[l.pc]? then
    let id := s!"output{call}"
    let dyn := v.memoryDisplay.dynamicABI
    if let some last := dyn.headStores[l.pc]? then
      if l.pc != last then return line
      return some (String.intercalate "\n" (line.toList ++ [s!"{id}.recordFields(head{last})"]))
    if v.memoryDisplay.moves.moves.contains l.pc then return line
    -- This method performs and records the very same word write. Reprinting
    -- an effectful source operand in a second record call would resample it.
    let ptr := l.inputs[0]?.map (fun r => formatExpr v (expr v r)) |>.getD "?"
    let value := l.inputs[1]?.map (fun r => formatExpr v (expr v r)) |>.getD "?"
    let effect := s!"{id}.storeWord(at={ptr}, value={value})"
    let name := s!"written{l.pc}"
    let captures := if (v.retainedCapture l.pc).isSome && (v.scalarStore l.pc).isNone &&
        !v.memoryDisplay.buffers.captures.contains l.pc && !v.memoryDisplay.packedHashes.exportedWords.contains l.pc then
      some (v.captureName l.pc ++ " = be32(" ++ name ++ ")") else packedBindings v l name
    return some (if let some bindings := captures then name ++ " = " ++ effect ++ "\n" ++ bindings else effect)
  return line

private def expressionDependencies (v : View) (e : Expr) : List ReadingDependency :=
  (Reading.Finalize.refs (boundExpr v e)).map .scalar

/-- Keep the identity of a computed expression while counting its uses. Cheap
    copies and literals disappear immediately; expanding a nontrivial producer
    first would lose the information that two final consumers share it. -/
private def dependencyExpr (v : View) (ref : Ref) : Expr :=
  -- `values` may already have expanded a copy's RHS into a nontrivial
  -- expression. Resolve the accepted copy identity before testing its shape;
  -- otherwise that expansion resurrects a separate alias node in the final
  -- graph. An explicitly requested producer name remains a real reading use.
  let ref := match ref with
    | .word pc => if v.pinnedWords.contains pc then ref else v.flow.original ref
    | .entry .. => ref
  match expr v ref with
  | e@(.lit _) | e@(.ref _) => e
  | _ => .ref ref

private def referenceDependencies (v : View) (ref : Ref) : List ReadingDependency :=
  expressionDependencies v (dependencyExpr v ref)

private def pureExpression (row : Line) (argument : Ref → Expr) : Expr :=
  match row.inputs.map argument with
  | [a] => (Expr.reduceUnary row.instruction.opcode a).val
  | [a,b] => (Expr.reduceBinary row.instruction.opcode a b).val
  | [a,b,c] => Expr.foldTernary row.instruction.opcode a b c
  | _ => .ref (.word row.pc)

/-- The exact shared layout is also the dependency source. A nested builder
    value at the same PC may use a different plan, so cache lookup checks the
    corresponding analyzed input rather than only the producer address. -/
def byteLayout (v : View) (pc : Nat) (value : MemoryBytes.Value) : Reading.LayoutFacts.Plan :=
  (byteContext v pc).planFor value

private def byteDependencies (v : View) (pc : Nat) (value : MemoryBytes.Value) : List ReadingDependency :=
  -- This identity-copy join is no longer an evaluated saved-width query.
  -- Its existing branch producers now assign the continuation binding
  -- directly. Keep those real sources; their controlling Region operations
  -- remain ordinary graph roots. CaptureRegions checks full source widths,
  -- paths, lifetime and sole readership before publishing these inputs.
  let joined := if v.capturePlacement.joins.contains pc &&
      v.memoryDisplay.content.captures[pc]? == some value then
    v.capturePlacement.inputs[pc]? else none
  if let some sources := joined then
    sources.map Reading.Finalize.Dependency.capture
  else if v.memoryDisplay.constantWindows.contains pc &&
      (v.memoryDisplay.content.consumers[pc]? == some value || v.memoryDisplay.content.loads[pc]? == some value) then []
  else
  let names := byteNames v pc
  let scalarInputs := fun (expressions : List Expr) => expressions.flatMap fun expression =>
    let expression := MemoryBytes.ScalarNames.scalar names expression
    let expression := expression.substitute fun ref => some (dependencyExpr v ref)
    (Reading.Finalize.refs (boundExpr v expression)).map Reading.Finalize.Dependency.scalar
  if let some r := v.memoryDisplay.localWords[pc]? then
    if v.memoryDisplay.content.loads[pc]? == some value then
      scalarInputs r.expressions
    else ordinary scalarInputs
  else ordinary scalarInputs
where
  ordinary (scalarInputs : List Expr → List ReadingDependency) :=
    let plan := byteLayout v pc value
    if (v.rows[pc]?).any (·.instruction.opcode == 0xfd) &&
        v.memoryDisplay.content.consumers[pc]? == some value && (Reading.ConstantBytes.bounded? plan).isSome then []
    else
    let inputs := Reading.BytePresentation.planInputs (byteContext v pc).facts plan
    let words := scalarInputs inputs.exprs
    let sources := inputs.sourceSites.flatMap fun site =>
      match v.rows[site]? with
      | some row => if row.instruction.opcode == 0x3c then
          (row.inputs[0]?).toList.flatMap (referenceDependencies v)
        else []
      | none => []
    words ++ sources ++ inputs.savedSites.map Reading.Finalize.Dependency.capture ++
      inputs.regionRefs.map Reading.Finalize.Dependency.region

/-- The same edge context and recovered byte layout drive emission and
    dependencies. Region parameters stop scalar expansion: their incoming
    evaluations have their own predecessor locations and may form cycles. -/
private def regionEdgeDependencies (v : View) (edge : MemoryBytes.RegionEdgeValue) : List ReadingDependency :=
  let ctx := regionEdgeContext v edge
  let plan := Reading.LayoutFacts.recover ctx.facts edge.value
  let inputs := Reading.BytePresentation.planInputs ctx.facts plan
  let words := inputs.exprs.flatMap fun expression =>
    (Reading.Finalize.refs (ctx.prepare expression)).map Reading.Finalize.Dependency.scalar
  let sources := inputs.sourceSites.flatMap fun site =>
    match v.rows[site]? with
    | some row => if row.instruction.opcode == 0x3c then
        (row.inputs[0]?).toList.flatMap fun ref =>
          (Reading.Finalize.refs (ctx.prepare (.ref ref))).map Reading.Finalize.Dependency.scalar
      else []
    | none => []
  words ++ sources ++ inputs.savedSites.map Reading.Finalize.Dependency.capture ++
    inputs.regionRefs.map Reading.Finalize.Dependency.region

private def regionOutgoingDependencies (v : View) (pc : Nat) : List ReadingDependency :=
  v.memoryDisplay.content.regionPhis.flatMap fun phi =>
    (phi.incoming.filter (·.source == pc)).flatMap (regionEdgeDependencies v)

private def rawDependencies (v : View) (row : Line) (positions : List Nat) : List ReadingDependency :=
  positions.flatMap fun index => (row.inputs[index]?).toList.flatMap fun ref =>
    referenceDependencies v ref

/-- Scalar and byte operands of the actual surviving operation. Captured store
    bytes own their one RHS evaluation; a visible store reads that capture.
    RETURNDATACOPY keeps its source bounds check even if its snapshot is dead. -/
private def operationDependenciesCore (v : View) (row : Line) : List ReadingDependency := Id.run do
  let pc := row.pc
  let op := row.instruction.opcode
  let plan := v.memoryDisplay
  let bindings := fun _ : Unit => if (v.scalarStore pc).isSome || plan.buffers.captures.contains pc ||
      plan.packedHashes.exportedWords.contains pc then rawDependencies v row [1] else []
  if plan.outputBuffers.consumers.contains pc then return row.inputs.flatMap (referenceDependencies v)
  if plan.outputBuffers.writes.contains pc && !plan.dynamicABI.headStores.contains pc && !plan.moves.moves.contains pc then
    return rawDependencies v row [0,1]
  if let some last := plan.dynamicABI.headStores[pc]? then
    let deps := rawDependencies v row [1]
    if last == pc then return deps ++ ((plan.dynamicABI.heads[last]?).toList.flatMap fun h => referenceDependencies v h.base)
    return deps
  if let some (site,role) := plan.dynamicABI.roles[pc]? then
    let f := plan.dynamicABI.packets[site]!
    match role with
    | .field => return rawDependencies v row [1]
    | .reload => return referenceDependencies v f.base
    | _ => return []
  if let some move := plan.moves.moves[pc]? then return move.refs.flatMap (referenceDependencies v)
  if plan.moves.internal.contains pc then return []
  if let some a := plan.arrays.reserves[pc]? then return [a.base,a.count].flatMap (referenceDependencies v)
  if plan.arrays.headers.contains pc then return bindings ()
  if let some (f,role) := plan.wordFrames.atSite pc then
    match role with
    | .field => return if f.fields.any (fun field => field.site == pc && (field.operand matches .word _))
        then rawDependencies v row [1] else bindings ()
    | .reload => return referenceDependencies v f.base
    | .consumer =>
      if !plan.content.consumers.contains pc && (v.memoryRule pc).bytes.isNone then
        if f.terminal then return []
        let i := (MemoryBytes.consumerIndex op).getD row.inputs.length
        let positions := (List.range row.inputs.length).filter fun j =>
          j < i || (i+2 ≤ j && !plan.frameOutputs.contains pc && !callOutputEmpty v pc && plan.callOutputVisible pc)
        return rawDependencies v row positions
  if let some (object,role) := plan.copyObjects.roleAt pc then
    if role != .payload then return bindings ()
    return [object.base,object.count,object.offset].flatMap (referenceDependencies v)
  if plan.copyObjects.zeroFills.contains pc then return rawDependencies v row [0,2]
  if let some (f,role) := plan.packedHashes.atSite pc then
    match role with
    | .reload => return f.refs.flatMap (referenceDependencies v)
    | .field => return if (v.scalarStore pc).isSome || plan.buffers.captures.contains pc || plan.packedHashes.exportedWords.contains pc then rawDependencies v row [1] else []
    | .header | .cursor | .length | .hash => return []
  if let some value := plan.content.loads[pc]? then return byteDependencies v pc value
  if let some value := plan.content.consumers[pc]? then
    let omitted := plan.omitInputs pc op
    let surviving := (List.range row.inputs.length).filter (!omitted.contains ·)
    return rawDependencies v row surviving ++ byteDependencies v pc value
  if plan.content.callResults.contains pc then
    -- The tuple-call fallback can still read its input from physical memory.
    -- Output liveness is independent: retain the raw input operands while
    -- dropping only the output fields that the same printer omits.
    let omitted := plan.omitInputs pc op
    return rawDependencies v row ((List.range row.inputs.length).filter (!omitted.contains ·))
  if plan.buffers.loads.contains pc || plan.loads.contains pc then return []
  if (v.scalarStore pc).isSome || plan.buffers.captures.contains pc then
    return rawDependencies v row (if plan.memory.contains pc then [0,1] else [1])
  if plan.stores.contains pc && !plan.memory.contains pc && !plan.content.captures.contains pc then
    return []
  if plan.content.captures.contains pc then
    if plan.memory.contains pc then
      if let some scalar := v.physicalStoreScalar pc then
        return rawDependencies v row [0] ++ expressionDependencies v scalar
      let physical := if op == 0x52 || op == 0x53 then [0] else List.range row.inputs.length
      return Reading.Finalize.Dependency.capture pc :: rawDependencies v row physical
    else if op == 0x3e then return rawDependencies v row [1,2]
    else return []
  if plan.hiddenStores.contains pc && plan.content.writes.contains pc then
    return if op == 0x3e then rawDependencies v row [1,2] else []
  let inputs := v.sourceOperationInputs.getD pc row.inputs
  let inputs := if v.dischargedTargets.contains pc then inputs.drop 1 else inputs
  return inputs.flatMap (referenceDependencies v)

private def operationDependencies (v : View) (row : Line) : List ReadingDependency :=
  let physical := operationDependenciesCore v row
  -- A view may expose the original scalar address or its two index
  -- operands after layout specialization. Keep both dependencies live.
  let index := if v.memoryDisplay.memory.contains row.pc then
    (v.memoryDisplay.arrays.elements[row.pc]?).toList.flatMap fun (base,i) =>
      referenceDependencies v base ++ referenceDependencies v i
    else []
  Reading.EmptyBranch.operationInputs v.emptyBranches row.pc (physical ++ index)

/-- All definition gates except current inlining depend solely on the
    frozen source and display. `none` requests a fresh inlining lookup. -/
private def definitionGate (v : View) (row : Line) : Option Bool :=
  let op := row.instruction.opcode
  if v.memoryDisplay.joinedBytes.sentinels.contains row.pc || v.memoryDisplay.outputBuffers.starts.contains row.pc || v.memoryDisplay.outputBuffers.writes.contains row.pc ||
      v.memoryDisplay.dynamicABI.headStores.contains row.pc || v.memoryDisplay.dynamicABI.roles.contains row.pc ||
      v.memoryDisplay.moves.moves.contains row.pc || v.memoryDisplay.arrays.headers.contains row.pc ||
      v.memoryDisplay.arrays.reserves.contains row.pc || v.memoryDisplay.wordFrames.roles.contains row.pc || v.memoryDisplay.copyObjects.roles.contains row.pc ||
      v.memoryDisplay.copyObjects.zeroFills.contains row.pc then some false else
  if let some (_,role) := v.memoryDisplay.packedHashes.atSite row.pc then some (role == .length) else
  if pureWord op || literal op || stackMove op || (environment op).isSome ||
    v.memoryDisplay.content.loads.contains row.pc || v.memoryDisplay.loads.contains row.pc ||
    v.memoryDisplay.buffers.loads.contains row.pc then some true
  else if v.flow.copies.contains row.pc || op == 0x20 || op == 0x35 || IR.DefUse.ordered op then
    none
  else some false

private structure FinalRow where
  key : Nat
  row : Line
  gate : Option Bool
  inside : Bool

private def FinalRow.definitionOnly (info : FinalRow) (v : View) : Bool :=
  match info.gate with
  | some fixed => fixed
  | none => v.values.contains info.row.pc

private def definitionDependencies (v : View) (row : Line) : List ReadingDependency :=
  let value := (v.values[row.pc]?.map Prod.fst) <|> v.locals[row.pc]?
  match value with
  | some (.sampledUnary pc _ argument) =>
    if pc == row.pc then expressionDependencies v argument else expressionDependencies v (.sampledUnary pc row.instruction.opcode argument)
  | some (.sampledHash pc) =>
    if pc == row.pc then (v.hashInputs.getD pc []).flatMap fun
      | .inl _ => []
      | .inr argument => expressionDependencies v argument
    else [.scalar (.word pc)]
  | some (.ref (.word pc)) =>
    if pc == row.pc then operationDependencies v row else [.scalar (.word pc)]
  | some expression =>
    if pureWord row.instruction.opcode && !(expression matches .lit _ | .ref _) then
      expressionDependencies v (pureExpression row (dependencyExpr v))
    else expressionDependencies v expression
  | none => operationDependencies v row

private def scalarDependencies (v : View) (items : List ReadingDependency) : Option (List Ref) :=
  let rec expand : Nat → List ReadingDependency → Option (List Ref)
    | 0,items => if items.isEmpty then some [] else none
    | n+1,items => do
      let parts ← items.mapM fun
        | .scalar ref => some [ref]
        | .capture pc => do
          let value ← v.memoryDisplay.content.captures[pc]?
          expand n (byteDependencies v pc value)
        | .region reference => do
          guard (v.memoryDisplay.content.regionPhis.any (·.slot.reference == reference))
          return []
      return parts.flatten
  expand (v.memoryDisplay.content.captures.size+1) items

def View.captureInputs (v : View) (pc : Nat) : Option (List Ref) :=
  scalarDependencies v [.capture pc]

/-- Loop and interface demand consume every displayed evaluation, including
    a retained byte capture when the physical memory operation is hidden.
    This reachability interface may revisit the same source; multiplicity is
    still computed from the separate operation/capture nodes in `finalGraph`.
    Deleted captures cannot root an obsolete address or loop cursor here. -/
def View.readingInputs (v : View) (row : Line) : Option (List Ref) := do
  let operation ← scalarDependencies v (operationDependencies v row)
  let capture ← if (v.retainedCapture row.pc).isSome then v.captureInputs row.pc else some []
  let outgoing ← scalarDependencies v (regionOutgoingDependencies v row.pc)
  return operation ++ capture ++ outgoing

/-- The production demand interface retains every input of an emitted
    capture. This includes dependencies absent from Value.exprs, such as the
    EXTCODECOPY source address recovered from the source checkpoint. -/
theorem View.readingInputs_retainedCapture (v : View) (row : Line)
    (capture inputs : List Ref) (retained : (v.retainedCapture row.pc).isSome = true)
    (captured : v.captureInputs row.pc = some capture)
    (read : v.readingInputs row = some inputs) (ref : Ref) (used : ref ∈ capture) :
    ref ∈ inputs := by
  cases operation : scalarDependencies v (operationDependencies v row) with
  | none => simp [View.readingInputs,operation] at read
  | some operands =>
    cases outgoing : scalarDependencies v (regionOutgoingDependencies v row.pc) with
    | none => simp [View.readingInputs,operation,retained,captured,outgoing] at read
    | some edges =>
      simp [View.readingInputs,operation,retained,captured,outgoing] at read
      subst inputs
      exact List.mem_append_right _ (List.mem_append_left _ used)

/-- Byte arguments evaluated on the outgoing edge retain their scalar
    operands even when the predecessor's physical write is hidden. -/
theorem View.readingInputs_regionEdge (v : View) (row : Line) (edge inputs : List Ref)
    (outgoing : scalarDependencies v (regionOutgoingDependencies v row.pc) = some edge)
    (read : v.readingInputs row = some inputs) (ref : Ref) (used : ref ∈ edge) :
    ref ∈ inputs := by
  cases operation : scalarDependencies v (operationDependencies v row) with
  | none => simp [View.readingInputs,operation] at read
  | some operands =>
    cases retained : (v.retainedCapture row.pc).isSome with
    | false =>
      simp [View.readingInputs,operation,retained,outgoing] at read
      subst inputs
      exact List.mem_append_right _ used
    | true =>
      cases capture : v.captureInputs row.pc with
      | none => simp [View.readingInputs,operation,retained,capture] at read
      | some captures =>
        simp [View.readingInputs,operation,retained,capture,outgoing] at read
        subst inputs
        exact List.mem_append_right _ (List.mem_append_right _ used)

def View.definitionInputs (v : View) (row : Line) : Option (List Ref) :=
  scalarDependencies v (definitionDependencies v row)

private def resolvedTarget (v : View) (row : Line) : Bool :=
  v.dischargedTargets.contains row.pc || (row.inputs[0]?).any fun ref =>
    match expr v ref with
    | .lit _ => true
    | .ref (.entry pc depth) =>
      (Reading.Operand.lookup (v.flow.entries.getD pc #[]) depth).any fun
        | .literal _ => true
        | .producer source => (v.values[source]?).any (fun (e,_) => e matches .lit _)
    | _ => false

/-- Each candidate asks about its join and possibly every statement in both
    arms. Index the live entry blocks once per round, on first demand. -/
private def liveEntryBlocks (live : Std.HashSet Ref) : Thunk (Std.HashSet Nat) :=
  ⟨fun _ => live.fold (fun sites ref => match ref with
    | .entry block _ => sites.insert block
    | .word _ => sites) {}⟩

theorem liveEntryBlocks_contains (live : Std.HashSet Ref) (pc : Nat) :
    (liveEntryBlocks live).get.contains pc = live.toList.any (fun
      | .entry block _ => block == pc
      | .word _ => false) := by
  let add := fun (sites : Std.HashSet Nat) (ref : Ref) => match ref with
    | .entry block _ => sites.insert block
    | .word _ => sites
  have fold (refs : List Ref) (sites : Std.HashSet Nat) :
      (refs.foldl add sites).contains pc = (sites.contains pc || refs.any (fun
        | .entry block _ => block == pc
        | .word _ => false)) := by
    induction refs generalizing sites with
    | nil => simp
    | cons ref rest ih =>
      rw [List.foldl_cons,ih]
      cases ref <;> simp [add,Bool.or_assoc,Bool.or_left_comm]
  change (live.fold add {}).contains pc = _
  rw [Std.HashSet.fold_eq_foldl_toList,fold]
  simp

/-- The emitted statement is the observation policy, so this checker cannot
    drift from instruction omission when a new byte/capture form is added.
    Labels additionally carry entry bindings and possible outside transfers;
    an extra incoming edge keeps their source destination visible. -/
private def refreshEmptyBranches (v : View) (jumps : List Line) : View :=
  let entries := liveEntryBlocks v.live
  let hasEntry := fun pc =>
    v.memoryDisplay.content.regionPhis.any (·.slot.reference.header == pc) ||
      entries.get.contains pc
  let hasOpaque := jumps.any (!resolvedTarget v ·)
  let observed := fun pc => if v.memoryDisplay.content.regionPhis.any
      (fun phi => phi.incoming.any (·.source == pc)) then true else match v.rows[pc]? with
    | none => true
    | some row =>
      if row.instruction.opcode == 0x5b then
        -- An opaque transfer can enter a physical label even when it needs
        -- no stack arguments. Such a destination remains an interface.
        hasOpaque || hasEntry pc || (v.incoming.getD pc #[]).size > 1
      else hasEntry pc || (instruction v row).isSome
  let conditionAt := fun pc => do
    let row ← v.rows[pc]?
    guard (row.instruction.opcode == 0x57)
    return operand v pc 1
  {v with emptyBranches := Reading.EmptyBranch.controls v.controlCandidates observed hasEntry conditionAt}

/-- Within one finalization the source edges are fixed. A collapsed header
    still uses only its admitted external edge, including the guarded-label
    fallback of `edge?`. -/
private def frameIncoming (v : View) (pc : Nat) : Array Incoming :=
  match v.collapsed[pc]? with
  | some summary => (v.edge? pc summary.entryPC).toArray
  | none => v.incoming.getD pc #[]

private abbrev TailInputs := Nat → Nat → Option (List ReadingDependency)

private def frameInputs (incomingAt : Nat → Array Incoming) (budget : Nat) : TailInputs := fun pc frontier => do
  let tail ← Reading.FrameDemand.closeProducers (fun at_ => (incomingAt at_).toList.map (·.stack))
    pc frontier budget
  -- Preserve producer order and multiplicity. Entry relays remain internal
  -- to the checked closure and do not create displayed parameters.
  return tail.sources.map Reading.Finalize.Dependency.scalar

theorem frameInputs_eq (a b : View) (budget : Nat)
    (collapsed : a.collapsed = b.collapsed) (incoming : a.incoming = b.incoming)
    (rows : a.rows = b.rows) (jumps : a.jumpStacks = b.jumpStacks) :
    frameInputs (frameIncoming a) budget = frameInputs (frameIncoming b) budget := by
  have same : frameIncoming a = frameIncoming b := by
    funext pc
    simp only [frameIncoming,View.edge?,collapsed,incoming,rows,jumps]
  rw [same]

/-- Retain just the previous round's checked inputs for each boundary,
    indexed by the exact source query (including budget) and block. -/
private structure CheckedTail (query : TailInputs) (pc : Nat) where
  frontier : Nat
  inputs : List ReadingDependency
  checked : query pc frontier = some inputs

private abbrev Tails (query : TailInputs) := Std.DHashMap Nat (CheckedTail query)

private def checkedTail (query : TailInputs) (pc frontier : Nat) : Option (CheckedTail query pc) :=
  match checked : query pc frontier with
  | none => none
  | some inputs => some ⟨frontier,inputs,checked⟩

private def reuseTail {query : TailInputs} (previous : Tails query) (pc frontier : Nat) :
    Option (CheckedTail query pc) :=
  match previous.get? pc with
  | some tail => if tail.frontier == frontier then some tail else checkedTail query pc frontier
  | none => checkedTail query pc frontier

theorem reuseTail_eq {query : TailInputs} (previous : Tails query) :
    reuseTail previous = checkedTail query := by
  funext pc frontier
  unfold reuseTail
  split
  · rename_i tail _
    split
    · rename_i equal
      rw [← beq_iff_eq.mp equal]
      unfold checkedTail
      split
      · rename_i refused
        have impossible := tail.checked.symm.trans refused
        contradiction
      · rename_i inputs computed
        have same := Option.some.inj (tail.checked.symm.trans computed)
        subst inputs
        rfl
    · rfl
  · rfl

private def sharedReturnSites (v : View) : Std.HashSet Nat := Id.run do
  -- A single physical return can serve callers with different stack heights.
  -- Its explicit returned prefix is still an ordinary value relation. The
  -- implicit tail belongs to the selected continuation's dynamic source
  -- frame; unioning every continuation's slots into every caller would invent
  -- parameters at an otherwise empty program entry.
  let mut firstDestination : Std.HashMap Nat Nat := {}
  let mut sharedReturns : Std.HashSet Nat := {}
  for (destination,edges) in v.incoming.toList do
    for edge in edges do
      if !(v.rows[edge.source]?).any (·.instruction.opcode == 0x56) then continue
      if let some first := firstDestination[edge.source]? then
        if first != destination then sharedReturns := sharedReturns.insert edge.source
      else firstDestination := firstDestination.insert edge.source destination
  return sharedReturns

/-- These inputs belong to one finalization. Scalar rewrites and pinning
    change the current bindings, never the physical source rows, edge stacks,
    collapsed regions or memory rules. Keep the map key separate from the
    row PC: the former orders rewrites and indexes the published graph. -/
private structure FinalizerSource where
  rows : List FinalRow
  jumps : List Line
  slots : Array (Nat × Nat)
  sharedReturns : Std.HashSet Nat
  incomingAt : Nat → Array Incoming

private def freezeSource (v : View) : FinalizerSource :=
  let source := v.rows.toList
  let collapsed := v.collapsed.toList
  let rows := source.map fun (key,row) =>
    {key,row,gate := definitionGate v row,inside := collapsed.any fun (_,summary) =>
      summary.header ≤ row.pc && row.pc < summary.exitPC : FinalRow}
  let jumps := source.filterMap fun (_,row) =>
    if [0x56,0x57].contains row.instruction.opcode then some row else none
  {rows,jumps,slots := scalarSlotRequests v source,
   sharedReturns := sharedReturnSites v,incomingAt := frameIncoming v}

/-- Build dependencies lazily for reached block parameters. Missing incoming
    wiring is an explicit physical source input, never a fabricated zero. An
    opaque transfer retains its existing implicit-tail interface in addition
    to explicit outgoing words. -/
private def finalGraph (v : View) (source : FinalizerSource) (budget : Nat)
    (lookup : (pc frontier : Nat) → Option (CheckedTail (frameInputs source.incomingAt budget) pc)) :
    Option (Reading.Finalize.Graph × Nat × Std.HashMap Nat Nat ×
      Tails (frameInputs source.incomingAt budget)) := Id.run do
  let mut graph : Reading.Finalize.Graph := {}
  -- A boundary stops recursive value equations, not dependency tracking.
  -- The finite tail domain follows upstream relays with the minimum needed
  -- frontier at each block and checks that every possible explicit producer
  -- is retained, including prefixes reached only after another source visit.
  let mut tailCache : Tails (frameInputs source.incomingAt budget) := {}
  for (pc,frontier) in v.frameBoundaries.toList do
    let some tail := lookup pc frontier | return none
    tailCache := tailCache.insert pc tail
  let mut opaqueOwners : List Nat := []
  -- Every retained region has one complete, edge-scoped definition. Missing
  -- definitions fail the closure; default empty lookup never authorizes one.
  let phis := v.memoryDisplay.content.regionPhis
  for header in (phis.map (·.slot.reference.header)).eraseDups do
    if (Reading.RegionBytes.group header phis).isNone || !v.rows.contains header then return none
  for phi in phis do
    if !(phi.incoming.all fun edge => v.rows.contains edge.source && v.regionEdgeAvailable edge) then
      return none
    let key := Reading.Finalize.Dependency.region phi.slot.reference
    let sites := phi.incoming.map fun edge => (edge.source,regionEdgeDependencies v edge)
    graph := {graph with
      roots := (phi.slot.reference.header,[key]) :: graph.roots
      inputs := graph.inputs.insert key (sites.flatMap Prod.snd)
      inputSites := graph.inputSites.insert key sites}
  for (pc,value) in v.memoryDisplay.content.captures.toList do
    graph := {graph with inputs := graph.inputs.insert (.capture pc) (byteDependencies v pc value)}
  for info in source.rows do
    if info.inside then continue
    let row := info.row
    let op := row.instruction.opcode
    let onlyDefinition := info.definitionOnly v
    if let some ref := row.output then
      let inputs := if onlyDefinition then definitionDependencies v row else []
      graph := {graph with inputs := graph.inputs.insert (.scalar ref) inputs}
    if !onlyDefinition && op != 0x5b then
      graph := {graph with roots := (row.pc,operationDependencies v row) :: graph.roots}
    if [0x56,0x57].contains op && !resolvedTarget v row then
      opaqueOwners := v.owners.getD row.pc row.pc :: opaqueOwners
      if let some stack := v.jumpStacks[row.pc]? then
        let owner := v.owners.getD row.pc row.pc
        -- Preserve the explicit operand order. Only the implicit tail
        -- has no discovery order to retain across closure rounds.
        let tail := Reading.stackDepths ((v.depths.getD owner []).filter (stack.skipped ≤ ·))
        let inputs := stack.words ++ tail.map (Ref.entry owner)
        graph := {graph with roots := (row.pc,inputs.flatMap fun ref =>
          referenceDependencies v ref) :: graph.roots}
  -- An unknown continuation consumes an implicit physical stack tail. Keep
  -- the existing interfaces of every predecessor that can feed it, not just
  -- the explicit words currently present in the last block's Stack.words.
  let mut owners := opaqueOwners
  let mut retainedOwners : Std.HashSet Nat := {}
  for _ in [:budget] do
    let owner :: rest := owners | break
    owners := rest
    if retainedOwners.contains owner then continue
    retainedOwners := retainedOwners.insert owner
    let inputs := (Reading.stackDepths (v.depths.getD owner [])).map fun depth => Reading.Finalize.Dependency.scalar (.entry owner depth)
    graph := {graph with roots := (owner,inputs) :: graph.roots}
    for edge in v.incoming.getD owner #[] do
      let some predecessor := v.owners[edge.source]? |
        return none
      owners := predecessor :: owners
  if !owners.isEmpty then
    return none
  for (_,summary) in v.collapsed.toList do
    -- A pure identity copy is retained only by a real reader. Producing its
    -- own destination cannot justify an otherwise unused assignment.
    if !v.identityByteCopy summary then
      graph := {graph with roots := (summary.header,[.capture summary.header]) :: graph.roots}
    for depth in (v.loopResults.map (·.getD summary.header [])).getD summary.changedDepths do
      if let some value := summary.exitStack[depth]? then
        graph := {graph with roots := (summary.header,expressionDependencies v value) :: graph.roots}
  for ref in v.demanded.toList do
    let pc := match ref with | .word pc | .entry pc _ => pc
    graph := {graph with roots := (pc,[.scalar (v.entryRef ref)]) :: graph.roots}
  for pc in v.pinnedWords.toList do
    graph := {graph with roots := (pc,[.scalar (.word pc)]) :: graph.roots}
  -- Keep ancestry only along implicit stack-tail mappings. An explicit stack
  -- word or a fixed scalar definition resets the path: a finite permutation
  -- of named slots can revisit a deeper slot without any frame-height drift.
  -- An implicit-only path maps depth to depth plus a fixed offset. A deeper
  -- revisit on that path exposes a growing tail, whose source visits must
  -- remain parameters rather than being equated across dynamic frames.
  let mut todo := graph.rootRefs.map (·,([] : List (Nat × Nat)))
  let mut seen : Std.HashSet ReadingDependency := {}
  let mut frontiers := v.frameBoundaries
  let mut boundaries := 0
  for _ in [:budget] do
    let (item,ancestry) :: rest := todo | break
    todo := rest
    if seen.contains item then continue
    seen := seen.insert item
    if let .capture _ := item then
      if !graph.inputs.contains item then
        return none
    if let .region _ := item then
      if !graph.inputs.contains item then
        return none
    if let .scalar (.word pc) := item then
      if !v.rows.contains pc then
        return none
      if !graph.inputs.contains item then
        let some (value,_) := v.values[pc]? |
          return none
        if value == .ref (.word pc) then
          return none
        graph := {graph with inputs := graph.inputs.insert item (expressionDependencies v value)}
    if let .scalar (.entry pc depth) := item then
      if (frontiers[pc]?).any (· ≤ depth) then
        let some tail := tailCache.get? pc | return none
        let inputs := tail.inputs
        graph := {graph with inputs := graph.inputs.insert item inputs}
        todo := inputs.map (·,([] : List (Nat × Nat))) ++ todo
        boundaries := boundaries+1
        continue
      let incoming := source.incomingAt pc
      let returnTail := incoming.any fun edge =>
        source.sharedReturns.contains edge.source && edge.stack.words.length ≤ depth
      let growing := (ancestry.find? (·.1 == pc)).filter (·.2 < depth)
      let boundary := if returnTail then some depth else growing.map Prod.snd
      if let some first := boundary then
        let frontier := min first (frontiers.getD pc first)
        frontiers := frontiers.insert pc frontier
        let some tail := lookup pc frontier | return none
        tailCache := tailCache.insert pc tail
        let earlierInputs := tail.inputs
        graph := {graph with inputs :=
          (graph.inputs.insert (.scalar (.entry pc frontier)) earlierInputs).insert item earlierInputs}
        todo := earlierInputs.map (·,([] : List (Nat × Nat))) ++ todo
        boundaries := boundaries+1
        continue
      if depth ≥ 1024 then
        return none
      if incoming.isEmpty then boundaries := boundaries+1
      let inputs := incoming.toList.flatMap fun edge =>
        referenceDependencies v (edge.stack.peek depth)
      graph := {graph with inputs := graph.inputs.insert item inputs}
      for edge in incoming do
        let source := edge.stack.peek depth
        let dependencies := referenceDependencies v source
        -- Occurrence bindings can replace an implicit entry by a fixed
        -- source too. Only an unchanged tail target inherits its path.
        let path := if dependencies == [.scalar source] then
            Reading.FrameDemand.tailAncestry edge.stack pc depth ancestry
          else []
        todo := dependencies.map (·,path) ++ todo
      continue
    todo := (graph.inputs.getD item []).map (·,([] : List (Nat × Nat))) ++ todo
  if !todo.isEmpty then
    return none
  -- A frontier can be discovered after another path visited a deeper slot.
  -- Replace only their old *value equations* with the finite conservative
  -- tail dependencies. Parameter nodes and their consumers remain present;
  -- the renderer binds them at the real source visit.
  graph := {graph with inputs := Std.HashMap.ofList (graph.inputs.toList.map fun (key,inputs) =>
    let boundaryInputs := match key with
      | .scalar (.entry pc depth) => if (frontiers[pc]?).any (· ≤ depth) then
          (tailCache.get? pc).map CheckedTail.inputs else none
      | _ => none
    (key,boundaryInputs.getD inputs))}
  return some (graph,boundaries,frontiers,tailCache)

/-- Even exhaustion and a previously unseen shallower frontier produce the
    same graph result as recomputing every closure in this round. -/
theorem finalGraph_reuse_eq (v : View) (source : FinalizerSource) (budget : Nat)
    (previous : Tails (frameInputs source.incomingAt budget)) :
    finalGraph v source budget (reuseTail previous) =
      finalGraph v source budget (checkedTail (frameInputs source.incomingAt budget)) := by
  rw [reuseTail_eq]

private def scalarOnly (v : View) : Expr → Bool
  | .sampledHash _ | .sampledUnary _ _ _ => false
  | .ref (.word pc) => !v.inlineSamples.contains pc
  | .unary _ a => scalarOnly v a
  | .binary _ a b => scalarOnly v a && scalarOnly v b
  | .ternary _ a b c => scalarOnly v a && scalarOnly v b && scalarOnly v c
  | _ => true

private def sameSet {α : Type} [BEq α] [Hashable α] (a b : Std.HashSet α) : Bool :=
  a.size == b.size && a.toList.all b.contains

private def sameMap {α β : Type} [BEq α] [Hashable α] [BEq β] (a b : Std.HashMap α β) : Bool :=
  a.size == b.size && a.toList.all (fun (key,value) => b[key]? == some value)

/-- Equality of the structural reading relations used by cleanup. Reports and
    hash-table iteration order are not semantic changes. -/
def View.sameFinalRelations (a b : View) : Bool :=
  sameMap a.values b.values && sameMap a.locals b.locals && sameMap a.depths b.depths &&
    sameMap a.readingCaptures b.readingCaptures && sameMap a.readingBytePlans b.readingBytePlans &&
    sameMap a.readingScalarNames b.readingScalarNames &&
    sameMap a.capturePlacement.targets b.capturePlacement.targets &&
    sameMap a.capturePlacement.inputs b.capturePlacement.inputs &&
    sameMap a.capturePlacement.initializers b.capturePlacement.initializers &&
    sameSet a.capturePlacement.joins b.capturePlacement.joins &&
    a.readingNormalizationLimited == b.readingNormalizationLimited &&
    sameMap a.names b.names && sameMap a.readingAliases b.readingAliases &&
    sameSet a.readingDead b.readingDead &&
    sameSet a.readingDeadCaptures b.readingDeadCaptures && sameSet a.inlineSamples b.inlineSamples &&
    sameSet a.emptyBranches b.emptyBranches &&
    sameSet a.live b.live &&
    sameSet a.pinnedWords b.pinnedWords && sameSet a.keepDefinitions b.keepDefinitions &&
    (match a.readingSlots,b.readingSlots with
      | none,none => true
      | some left,some right => sameSet left right
      | _,_ => false) &&
    sameMap a.frameBoundaries b.frameBoundaries &&
    sameSet a.demanded b.demanded && sameSet a.escapingParams b.escapingParams &&
    a.readingFallback == b.readingFallback && a.finalizeReport.status == b.finalizeReport.status &&
    match a.loopResults,b.loopResults with
    | none,none => true
    | some left,some right => sameMap left right
    | _,_ => false

private def finalSampleOK (v : View) (uses : Reading.Finalize.Uses) (pc : Nat) : Bool := Id.run do
  let some row := v.rows[pc]? | return false
  let key := Reading.Finalize.Dependency.scalar (.word pc)
  if uses.count.getD key 0 != 1 then return false
  let some consumer := uses.consumer[key]? | return false
  let mut finalUse := consumer
  let mut done := false
  for _ in [:v.rows.size+1] do
    if !v.values.contains finalUse then done := true; break
    let key := Reading.Finalize.Dependency.scalar (.word finalUse)
    if uses.count.getD key 0 != 1 then return false
    let some next := uses.consumer[key]? | return false
    if next ≤ finalUse then return false
    finalUse := next
  if !done then return false
  -- Once an input is an immutable byte/word value, its original memory
  -- writes are no longer reads of this expression. Keep the actual source
  -- operands stable; do not pin a pure keccak merely because MSTORE occurs
  -- between it and its single final consumer.
  if row.instruction.opcode == 0x20 then
    if let some parts := v.hashInputs[pc]? then
      -- Caller, payment and constant-offset calldata are fixed invocation
      -- inputs. Only an unresolved forwarding-slot operand still reads the
      -- physical memory timeline. The expression parts retain their sampled
      -- word identities, and all of those identities must remain unchanged.
      let immutable := parts.all fun
        | .inl (.argument _) => false
        | _ => true
      let dependencies := parts.filterMap fun
        | .inr expression => some (MemoryBytes.Value.word (Reading.CaptureValues.captureSamples expression))
        | .inl _ => none
      if immutable && captureUnchanged v pc finalUse (dependencies.foldr .concat .empty) then return true
  if row.instruction.opcode == 0x35 then
    if let some (.sampledUnary _ _ argument,_) := v.values[pc]? then
      if captureUnchanged v pc finalUse (.word (Reading.CaptureValues.captureSamples argument)) then return true
  if !done || finalUse ≤ pc || v.owners[pc]?.isNone ||
      v.owners[pc]? != v.owners[consumer]? || v.owners[pc]? != v.owners[finalUse]? then return false
  if row.instruction.opcode == 0x5a then
    return consumer == pc+row.instruction.size && finalUse == consumer
  let kind : Reading.SampleBarriers.Kind := if row.instruction.opcode == 0x20 then .memory
    else if IR.DefUse.ordered row.instruction.opcode then
      .ordered
    else .calls
  return !v.sampleBarrierBetween kind pc finalUse

/-- An entry used outside its defining block must survive occurrence-local
    substitution. Compute this from the same closed graph as final demand:
    the original physical pass cannot see slots discovered only by later
    implicit-tail propagation or by a rewritten byte consumer. Source-tail
    boundaries remain typed source parameters, not cross-frame assignments. -/
private def refreshEscaping (v : View) (graph : Reading.Finalize.Graph)
    (live : List ReadingDependency) : View := Id.run do
  let retain (used : Std.HashSet Ref) (ref : Ref) := match ref with
    | .entry pc depth => if !v.sourceBoundary pc depth &&
        (v.depths.getD pc []).contains depth then used.insert ref else used
    | _ => used
  let add (used : Std.HashSet Ref) (consumer : Nat) (inputs : List ReadingDependency) :=
    inputs.foldl (fun used input => match input with
      | .scalar ref@(.entry pc depth) =>
        if v.owners.getD consumer consumer != pc && !v.sourceBoundary pc depth &&
            (v.depths.getD pc []).contains depth then used.insert ref else used
      | _ => used) used
  -- The use graph preserves a nontrivial pure producer's identity for
  -- multiplicity. Its printed expression can nevertheless cross an edge;
  -- retain the entry leaves of that expression at their defining visit too.
  let exported (used : Std.HashSet Ref) (stack : Stack) := Id.run do
    let mut used := used
    for depth in v.depths.getD stack.block [] do
      if stack.skipped ≤ depth then used := retain used (.entry stack.block depth)
    for ref in stack.words do
      for input in Expr.entryRefs (expr v ref) do used := retain used input
    return used
  let mut used := v.demanded
  for item in live do
    if let some sites := graph.inputSites[item]? then
      for (pc,inputs) in sites do
        used := add used pc inputs
        -- The printed lazy arm is outside an occurrence-local scalar
        -- substitution. Preserve actual entry bindings for these old reads.
        for input in inputs do
          if let .scalar ref := input then used := retain used ref
    else
      let pc := match item with
        | .scalar (.word pc) | .scalar (.entry pc _) | .capture pc => pc
        | .region reference => reference.header
      used := add used pc (graph.inputs.getD item [])
  for (pc,inputs) in graph.roots do used := add used pc inputs
  for (_,edges) in v.incoming.toList do
    for edge in edges do used := exported used edge.stack
  for (_,stack) in v.jumpStacks.toList do used := exported used stack
  return {v with escapingParams := used}

/-- Cooperate until expression substitution, use multiplicity and definitions
    agree. A budget is a refusal boundary, never evidence of stability. The
    final dependency certificate is independently checked before any omission.
    Only pure same-block definitions are newly inlined; repeated source samples
    are restored at their original checkpoint rather than moved to a consumer. -/
private def finalizerRefusal (initial : View) (rounds : Nat) : View :=
  {initial with
    readingFallback := true
    readingDead := {}
    readingDeadCaptures := {}
    emptyBranches := {}
    capturePlacement := {}
    finalizeReport := {status := .incomplete,limited := true,rounds,unresolved := 1}}

private def finalizeCore (initial : View) (budget : Nat) : View := Id.run do
  if !initial.regionInterfacesAvailable then return finalizerRefusal initial 0
  if initial.readingFallback || !initial.flow.enabled || initial.allLive then return initial
  let budget := if budget == 0 then min 2000000 (128*initial.rows.size+2048) else budget
  let rounds := initial.rows.size*2+1
  let source := freezeSource initial
  let orderedRows := source.rows.mergeSort (fun a b => a.key ≤ b.key)
  let declarations := initial.locals.fold (fun table pc e => table.insert pc e) initial.definitions
  let mut v := {initial with locals := declarations,readingDead := {},readingDeadCaptures := {}}
  let mut tails : Tails (frameInputs source.incomingAt budget) := {}
  let mut pinnedTotal := 0
  let mut history : Reading.PinHistory := {retained := initial.keepDefinitions}
  for round in [:rounds] do
    let before := v
    -- Source definitions are ordered inside each block. Install a rewritten
    -- predecessor before rebuilding its consumers; a long chain must not
    -- require one whole-program round for every source instruction.
    for info in orderedRows do
      let row := info.row
      let pc := row.pc
      let existing := (v.values[pc]?.map Prod.fst) <|> v.locals[pc]?
      let some expression := existing | continue
      let value := Id.run do
        if pureWord row.instruction.opcode && !info.inside then
          if let some «alias» := v.memoryDisplay.content.scalarAliases[pc]? then
            return boundExpr v («alias».substitute fun ref => some (expr v ref))
          if let some source := v.flow.copies[pc]? then return boundExpr v (expr v source)
          return boundExpr v (pureExpression row (expr v))
        return boundExpr v (expression.substitute fun
          | .word producer => if producer == pc then none else (v.values[producer]?).map Prod.fst
          | _ => none)
      if let some (_,cost) := v.values[pc]? then
        v := {v with values := v.values.insert pc (value,cost)}
      if v.locals.contains pc then v := {v with locals := v.locals.insert pc value}
    v := refreshEmptyBranches (refreshScalarSlots (refreshBytePlans v) source.slots) source.jumps
    let some (graph,boundaries,frontiers,checked) := finalGraph v source budget (reuseTail tails) |
      return finalizerRefusal initial (round+1)
    tails := checked
    v := {v with frameBoundaries := frontiers}
    let some closed := Reading.Finalize.close graph budget |
      return finalizerRefusal initial (round+1)
    let live : Std.HashSet ReadingDependency := Std.HashSet.ofList closed.live
    let uses := Reading.Finalize.uses graph closed.live
    let regionWords := Std.HashSet.ofList <| v.memoryDisplay.content.regionPhis.flatMap fun phi =>
      phi.incoming.flatMap fun edge => (regionEdgeDependencies v edge).filterMap fun
        | .scalar (.word pc) => some pc | _ => none
    -- A newly selected layout/guard can make an old pure definition necessary.
    -- Restore its real operands instead of leaving an unbound source name.
    for item in closed.live do
      if let .scalar (.word pc) := item then
        if !v.values.contains pc && !v.locals.contains pc then
          if let some row := v.rows[pc]? then
            if pureWord row.instruction.opcode then
              let value := boundExpr v (pureExpression row (expr v))
              if value == .ref (.word pc) then
                return finalizerRefusal initial (round+1)
              v := {v with locals := v.locals.insert pc value}
    -- Publish this round's actual pure bindings before checking the sample
    -- frontier. A multiply-read pure result is evaluated once at its own
    -- assignment; its singly-read input sample must stop there. Checking
    -- samples while that result still looks inline would follow its uses,
    -- reject their multiplicity, and permanently pin an unnecessary alias.
    let mut purePins : Std.HashMap Nat Expr := {}
    for (pc,(value,_)) in v.values.toList do
      if !(value matches .sampledUnary _ _ _ | .sampledHash _ | .lit _ | .ref _) &&
          uses.count.getD (.scalar (.word pc)) 0 > 1 &&
          (v.rows[pc]?).any (fun row => pureWord row.instruction.opcode) then
        purePins := purePins.insert pc value
    if !purePins.isEmpty then
      -- Inlining can change which byte expressions consume this word.
      -- Remember a second demand for its definition in this run. A
      -- named value still has its original evaluation site and all
      -- subsequent dependency checks apply to the rebuilt graph.
      history := history.observe purePins.keys
      v := {v with
        values := v.values.filter (fun pc _ => !purePins.contains pc)
        locals := purePins.fold (fun locals pc e => locals.insert pc e) v.locals}
    let mut pin : Std.HashSet Nat := {}
    -- Edge arguments read frozen samples. Even a sole-use sample stays at
    -- its actual instruction rather than being re-evaluated by lazy phi code.
    for pc in regionWords.toList do
      if v.values.contains pc || v.inlineSamples.contains pc then pin := pin.insert pc
    for pc in v.inlineSamples.toList do
      if uses.count.getD (.scalar (.word pc)) 0 != 0 && !finalSampleOK v uses pc then pin := pin.insert pc
    for (pc,(value,_)) in v.values.toList do
      if value matches .sampledUnary _ _ _ | .sampledHash _ then
        if uses.count.getD (.scalar (.word pc)) 0 != 0 && !finalSampleOK v uses pc then
          pin := pin.insert pc
    if !pin.isEmpty then
      pinnedTotal := pinnedTotal+pin.size
      v := {v with
        values := Std.HashMap.ofList (v.values.toList.filterMap fun (pc,(e,cost)) =>
          if pin.contains pc then none else some (pc,(Reading.Finalize.pin pin e,cost)))
        locals := Std.HashMap.ofList (v.locals.toList.map fun (pc,e) => (pc,Reading.Finalize.pin pin e))
        hashInputs := Std.HashMap.ofList (v.hashInputs.toList.map fun (pc,parts) =>
          (pc,parts.map fun | .inl op => .inl op | .inr e => .inr (Reading.Finalize.pin pin e)))
        inlineSamples := v.inlineSamples.filter (!pin.contains ·)}
    let mut dead : Std.HashSet Nat := {}
    let mut deadCaptures : Std.HashSet Nat := {}
    let mut depths : Std.HashMap Nat (List Nat) := {}
    for item in closed.live do
      if let .scalar (.entry pc depth) := item then
        depths := depths.insert pc (depth :: depths.getD pc [])
    for (pc,_) in v.memoryDisplay.content.captures.toList do
      if !live.contains (.capture pc) then deadCaptures := deadCaptures.insert pc
    for info in source.rows do
      let row := info.row
      if row.output.isSome && info.definitionOnly v &&
          !live.contains (.scalar (.word row.pc)) then dead := dead.insert row.pc
    for (pc,e) in v.locals.toList do
      if history.retained.contains pc || v.pinnedWords.contains pc || regionWords.contains pc ||
          v.values.contains pc || !scalarOnly v e then continue
      if uses.count.getD (.scalar (.word pc)) 0 != 1 || v.flow.liveOut.contains pc then continue
      let some consumer := uses.consumer[Reading.Finalize.Dependency.scalar (.word pc)]? | continue
      if consumer == pc || v.owners[pc]?.isNone || v.owners[pc]? != v.owners[consumer]? then continue
      v := {v with values := v.values.insert pc (e,1)}
    let finalDepths := if v.collapsed.isEmpty then depths else v.depths
    v := {v with
      readingDead := dead
      readingDeadCaptures := deadCaptures
      depths := finalDepths
      live := Std.HashSet.ofList (closed.live.filterMap fun
        | .scalar ref => some ref | .capture _ | .region _ => none)}
    v := refreshEscaping v graph closed.live
    let stable := sameMap v.values before.values && sameMap v.locals before.locals &&
      sameMap v.readingCaptures before.readingCaptures &&
      sameMap v.readingBytePlans before.readingBytePlans &&
      sameMap v.readingScalarNames before.readingScalarNames &&
      v.readingNormalizationLimited == before.readingNormalizationLimited &&
      (match v.readingSlots,before.readingSlots with
        | none,none => true
        | some left,some right => sameSet left right
        | _,_ => false) &&
      sameSet v.readingDead before.readingDead && sameSet v.readingDeadCaptures before.readingDeadCaptures &&
      sameSet v.emptyBranches before.emptyBranches &&
      sameSet v.live before.live &&
      sameMap v.depths before.depths && sameMap v.frameBoundaries before.frameBoundaries &&
      sameSet v.escapingParams before.escapingParams &&
      pin.isEmpty && purePins.isEmpty
    if stable then
      let roots : Std.HashMap Nat (List ReadingDependency) := graph.roots.foldl
        (fun roots (pc,inputs) => roots.insert pc (roots.getD pc [] ++ inputs)) {}
      let inputs := Std.HashMap.ofList (source.rows.map fun info =>
        let pc := info.key
        (pc,(graph.inputs.getD (.scalar (.word pc)) [] ++
          roots.getD pc []).filterMap fun
            | .scalar ref => some ref | .capture _ | .region _ => none))
      let counts := Std.HashMap.ofList (uses.count.toList.filterMap fun
        | (.scalar (.word pc),count) => some (pc,count) | _ => none)
      let consumers := Std.HashMap.ofList (uses.consumer.toList.filterMap fun
        | (.scalar (.word pc),consumer) => some (pc,consumer) | _ => none)
      let scalarLive := closed.live.filterMap fun | .scalar ref => some ref | .capture _ | .region _ => none
      let retained := Reading.Finalize.retain scalarLive
        (v.locals.toList.map fun (pc,e) => (Ref.word pc,e))
      let locals := Std.HashMap.ofList (retained.filterMap fun
        | (.word pc,e) => some (pc,e) | _ => none)
      return {v with
        definitions := v.locals
        keepDefinitions := history.retained
        locals := locals
        live := Std.HashSet.ofList scalarLive
        uses := Std.HashMap.ofList (uses.count.toList.filterMap fun
          | (.scalar ref,count) => some (ref,count) | _ => none)
        flow := {v.flow with operationInputs := inputs,localUses := counts,localConsumer := consumers}
        finalizeReport := {
          status := .closed
          limited := boundaries != 0 || v.readingNormalizationLimited
          rounds := round+1
          definitions := closed.live.length
          removed := dead.size+deadCaptures.size
          pinned := pinnedTotal
          unresolved := boundaries}}
  return finalizerRefusal initial rounds

/-- Freeze the authoritative inputs before entering the cooperating cleanup.
    The snapshot is restored at this boundary on every return, including a
    budget refusal, so a later invocation cannot project its own output again. -/
def View.finalize (initial : View) (budget : Nat := 0) : View :=
  let inputs := initial.sourceOperationInputs
  let cached := match initial.snapshotTargets with
    | some cached => cached
    | none => Reading.SnapshotTargets.compute (incomingSources initial.incoming)
  let barriers := match initial.sampleBarriers with
    | some cached => cached
    | none => Reading.SampleBarriers.compute (rowInstructions initial.rows)
  let control := match initial.snapshotControl with
    | some cached => cached
    | none => Reading.SnapshotControl.compute initial.rows initial.dischargedTargets
        (incomingSources initial.incoming) cached
  let regions := match initial.regionAvailability with
    | some cached => cached
    | none => Reading.RegionAvailability.compute initial.rows initial.memoryDisplay.content
  let initial := {initial with
    snapshotTargets := some cached,sampleBarriers := some barriers
    snapshotControl := some control,regionAvailability := some regions}
  let result := finalizeCore {initial with sourceInputs := some inputs} budget
  {result with sourceInputs := some inputs,pinnedWords := initial.pinnedWords}

theorem View.finalize_sourceInputs (initial : View) (budget : Nat) :
    (initial.finalize budget).sourceInputs = some initial.sourceOperationInputs := rfl

theorem View.finalize_sourceOperationInputs (initial : View) (budget : Nat) :
    (initial.finalize budget).sourceOperationInputs = initial.sourceOperationInputs := rfl

theorem View.finalize_pinnedWords (initial : View) (budget : Nat) :
    (initial.finalize budget).pinnedWords = initial.pinnedWords := rfl

/-- Repeating the production finalizer uses the same source snapshot, even
    when the first pass changed definitions, uses, or a branch's target demand. -/
theorem View.finalize_sourceInputs_twice (initial : View) (first second : Nat) :
    ((initial.finalize first).finalize second).sourceInputs =
      (initial.finalize first).sourceInputs := rfl

/-- Publishing any derived use graph cannot mutate the frozen input facts.
    This is the exact update used by `finalizeCore` after checking closure. -/
theorem View.finalize_republish_sourceOperationInputs (initial : View) (budget : Nat)
    (published : Std.HashMap Nat (List Ref)) :
    let result := initial.finalize budget
    ({result with flow := {result.flow with operationInputs := published}} : View).sourceOperationInputs =
      initial.sourceOperationInputs := rfl

/-- Install source operands before formal interface demand is known. The
    structured renderer finalizes this basis with the requested formals. -/
def sourceView (tree : Region) (lines : Array Line) (placed : Graph.Hints)
    (discharged : Std.HashSet Nat) (mode : IR.MemoryMode) (flow : IR.DefUse)
    (ranges : Option MemoryRangeFlow.Plan) (display : Option (MemoryPresentation.Plan × IR.DefUse))
    (profile : Reading.Profile) : View :=
  let v := {buildInitial tree lines placed discharged mode flow ranges display with profile}
  let refs := (v.memoryDisplay.outputBuffers.starts.toList.map (fun (_,b) => b.initial)) ++ (v.memoryDisplay.dynamicABI.heads.toList.map (fun (_,h) => h.base)) ++
    (v.memoryDisplay.dynamicABI.packets.toList.map (fun (_,f) => f.base)) ++ v.memoryDisplay.arrays.reserves.toList.flatMap (fun (_,a) => [a.base,a.count]) ++
    v.memoryDisplay.moves.moves.toList.flatMap (fun (_,m) => m.refs)
  let v := refs.foldl (fun view r => match r with | .word pc => view.pinWord pc | _ => view) v
  let v := v.memoryDisplay.forwarding.values.fold (init := v) fun acc _ origin =>
    match origin with | .word src => acc.pinWord src | _ => acc
  let v := v.memoryDisplay.copyObjects.objects.fold (init := v) fun acc _ obj =>
    [obj.base,obj.count,obj.offset].foldl (fun view ref => match ref with | .word pc => view.pinWord pc | _ => view) acc
  let v := v.memoryDisplay.wordFrames.frames.fold (init := v) fun acc _ f =>
    match f.base with | .word pc => acc.pinWord pc | _ => acc
  v.memoryDisplay.packedHashes.packets.fold (init := v) fun acc _ f =>
    (f.hash :: (f.refs.filterMap fun | .word pc => some pc | _ => none)).foldl (fun view pc => view.pinWord pc) acc

def build (tree : Region) (lines : Array Line) (placed : Graph.Hints := {})
    (discharged : Std.HashSet Nat := {}) (mode : IR.MemoryMode := .concrete) (flow : IR.DefUse := {})
    (ranges : Option MemoryRangeFlow.Plan := none)
    (display : Option (MemoryPresentation.Plan × IR.DefUse) := none)
    (profile : Reading.Profile := .unrestricted) : View :=
  (sourceView tree lines placed discharged mode flow ranges display profile).finalize

structure ArgumentResult (prepare : View → View) (emit : View → Array BlockArguments.Fragment) where
  view : View
  document : Array BlockArguments.Fragment
  report : Reading.Finalize.Report
  /-- The checked parameters belong to the actual document being returned,
      rather than an earlier rendering or a separate dependency model. -/
  emitted : document = emit view
  /-- A `closed` result cannot discover another parameter demand by rerunning
      the production demand function on that same document. This certifies
      interface stability, independently of source-parameter completeness. -/
  checked : report.status = .closed →
    view.demandArguments (BlockArguments.parameters document) = none
  /-- Layout preparation, loop demand and pin selection have also stopped
      changing the actual view consumed by the returned document. -/
  prepared : report.status = .closed → (prepare view).sameFinalRelations view = true

/-- Reject the entire annotated reading document when its copy certificate
    cannot be checked. The existing executable renderer sees this flag and
    keeps the original source operations, rather than publishing a partially
    cleaned listing or silently discarding the failure fragment. -/
private def copyRefusal (prepare : View → View) (emit : View → Array BlockArguments.Fragment)
    (v : View) (round : Nat) : ArgumentResult prepare emit :=
  let report : Reading.Finalize.Report :=
    {limited := true,rounds := round,unresolved := max 1 v.finalizeReport.unresolved}
  let fallback := {v with readingFallback := true, trackCopies := false,finalizeReport := report}
  { view := fallback
    document := emit fallback
    report
    emitted := rfl
    checked := by intro impossible; cases impossible
    prepared := by intro impossible; cases impossible }

private def closeArgumentsLoop (prepare : View → View) (emit : View → Array BlockArguments.Fragment) :
    Nat → Nat → (v : View) → (document : Array BlockArguments.Fragment) →
      document = emit v → ArgumentResult prepare emit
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

/-- Each request is compiled from the same source view. The selected
    document therefore has an exact replay witness, independent of the
    sequence of earlier requests, and its own consumer demands are closed. -/
private structure InterfaceDocument
    (compile : Std.HashSet BlockArguments.Parameter → View)
    (emit : View → Array BlockArguments.Fragment) where
  request : Std.HashSet BlockArguments.Parameter
  document : Array BlockArguments.Fragment
  replay : document = emit (compile request)
  closed : (compile request).demandArguments (BlockArguments.parameters document) = none

private def compileInterfaces (compile : Std.HashSet BlockArguments.Parameter → View)
    (emit : View → Array BlockArguments.Fragment) :
    Nat → Std.HashSet BlockArguments.Parameter → Option (InterfaceDocument compile emit)
  | 0,_ => none
  | fuel+1,request => Id.run do
    let view := compile request
    let document := emit view
    if view.readingFallback || view.finalizeReport.status != .closed ||
        BlockArguments.copyFailed document then return none
    let needs := BlockArguments.parameters document
    match checked : view.demandArguments needs with
    | none => return some ⟨request,document,rfl,checked⟩
    | some _ =>
      let more := request.union needs
      if more.size == request.size then return none
      return compileInterfaces compile emit fuel more

/-- A canonical source request contains the complete set of discovered
    interface demands. Replaying an accepted request constructs the same
    view, pins, finalized dependencies and document. Refusal delegates to
    the historical incremental solver with the original budget. -/
def View.emitCanonicalArguments (root : View) (emit : View → Array BlockArguments.Fragment)
    (prepare : View → View) : String :=
  let source := {root with trackCopies := true}
  let compile := fun demand => prepare ((source.demandArguments demand).getD source)
  match compileInterfaces compile emit (min 65536 (4*source.rows.size+1024)) {} with
  | some accepted => BlockArguments.finish accepted.document
  | none => root.emitArguments emit prepare

end Decompiler.Projection
