import Decompiler.Projection
import Batteries.Tactic.OpenPrivate

/-!
Compare the production view optimizations with the original recursive
equations, source ordering, branch observations and slot insertions.
Reference definitions are confined to this proof module.
-/
namespace Decompiler.Projection

open EvmSemantics SSA

open private byteAliasM byteAliasExpr
  captureUnchanged pureWord
  invariantEntrySource predictScope
  captureDependencies from Decompiler.Projection

/-- Reference equations before recording nested snapshot queries. -/
private def originalAlias (v : View) : Nat → Nat → Expr → Expr
  | 0,_,e => e
  | fuel+1,consumer,.ref ref@(.word producer) =>
    let replacement := (v.values[producer]?.map Prod.fst) <|>
      (if (v.rows[producer]?).any (fun row => pureWord row.instruction.opcode) then
        v.locals[producer]? else none)
    match replacement with
    | some e =>
      let e := Reading.CaptureValues.captureSamples e
      if e == .ref ref then .ref ref
      else
        let candidate := originalAlias v fuel producer e
        if captureUnchanged v producer consumer (.word candidate) then candidate else .ref ref
    | none => .ref ref
  | fuel+1,consumer,.ref ref@(.entry block depth) =>
    if v.sourceBoundary block depth then .ref ref else
      let incoming := (v.incoming.getD block #[]).toList.map (fun edge => edge.stack.peek depth)
      let source := (SSA.common? incoming).map (·.val) <|> invariantEntrySource v block depth
      match source with
      | some source =>
        if source == ref then .ref ref else
          let candidate := originalAlias v fuel block (.ref source)
          if captureUnchanged v block consumer (.word candidate) then candidate else .ref ref
      | none => .ref ref
  | fuel+1,consumer,.unary op a => .unary op (originalAlias v fuel consumer a)
  | fuel+1,consumer,.binary op a b =>
      .binary op (originalAlias v (fuel/2) consumer a) (originalAlias v (fuel/2) consumer b)
  | fuel+1,consumer,.ternary op a b c =>
      .ternary op (originalAlias v (fuel/3) consumer a) (originalAlias v (fuel/3) consumer b)
        (originalAlias v (fuel/3) consumer c)
  | _+1,_,.sampledHash site | _+1,_,.sampledUnary site _ _ => .ref (.word site)
  | _+1,_,e => e

/-- The ordinary alias builder has the same expression, in particular the
    same sampled references and all fuel cutoffs, on arbitrary inputs. -/
theorem byteAliasExpr_eq_original (v : View) (fuel consumer : Nat) (expression : Expr) :
    byteAliasExpr v fuel consumer expression = originalAlias v fuel consumer expression := by
  unfold byteAliasExpr
  induction fuel using Nat.strongRecOn generalizing consumer expression with
  | ind fuel ih =>
    cases fuel with
    | zero => rw [byteAliasM,originalAlias]; rfl
    | succ fuel =>
      have next := ih fuel (by omega)
      have halves := ih (fuel/2) (by omega)
      have thirds := ih (fuel/3) (by omega)
      cases expression with
      | ref ref =>
        cases ref with
        | word p =>
          rw [byteAliasM,originalAlias]
          simp only [next]
          generalize ((v.values[p]?.map Prod.fst) <|>
            (if (v.rows[p]?).any (fun row => pureWord row.instruction.opcode)
             then v.locals[p]? else none)) = replacement
          cases replacement <;> rfl
        | entry block depth =>
          rw [byteAliasM,originalAlias]
          simp only [next]
          generalize ((SSA.common? ((v.incoming.getD block #[]).toList.map
            (fun edge => edge.stack.peek depth))).map (·.val) <|>
              invariantEntrySource v block depth) = source
          cases source <;> rfl
      | unary =>
        rw [byteAliasM,originalAlias]
        simp only [next]
        rfl
      | binary =>
        rw [byteAliasM,originalAlias]
        simp only [halves]
        rfl
      | ternary =>
        rw [byteAliasM,originalAlias]
        simp only [thirds]
        rfl
      | lit | sampledHash | sampledUnary => simp [byteAliasM,originalAlias]; rfl

theorem predictScope_eq {next : Reading.SnapshotScope.Next} (budget producer consumer : Nat)
    (value : MemoryBytes.Value) (table : Reading.SnapshotControl.Queries next) :
    ((predictScope budget producer consumer value).run table).1 =
      if !value.regionRefs.isEmpty then false else
        Reading.SnapshotScope.check next producer consumer (captureDependencies value) budget := by
  change (predictScope budget producer consumer value table).1 = _
  unfold predictScope
  split
  · rfl
  · dsimp only
    split
    · rename_i empty
      simp only [Reading.SnapshotScope.check,empty,Bool.true_or]
    · split
      · rename_i answer _
        exact answer.get.property
      · rfl

open private View.snapshotQuery prepareScopeQueries from Decompiler.Projection

/-- Even a changed prediction schedule gives the original checked answer
    for every request, including misses and exhausted traversals. -/
theorem prepared_query_eq (v : View) (q : Reading.SnapshotControl.Request) :
    View.snapshotQuery {v with snapshotControl := prepareScopeQueries v} q =
      View.snapshotQuery v q := by
  rw [View.snapshotQuery_eq,View.snapshotQuery_eq,
    funext (prepareScopeQueries_preserves_successors v)]

open private Tails CheckedTail.inputs reuseTail checkedTail frameInputs frameIncoming
  from Decompiler.Projection

/-- A hit carries the exact ordered dependency list from the original
    bounded closure. An exhausted or rejected query still yields no list. -/
theorem frameReuse_inputs (v : View) (budget pc frontier : Nat)
    (previous : Tails (frameInputs (frameIncoming v) budget)) :
    (reuseTail previous pc frontier).map CheckedTail.inputs =
      frameInputs (frameIncoming v) budget pc frontier := by
  rw [reuseTail_eq]
  unfold checkedTail
  split <;> rename_i checked <;> simp only [checked,Option.map_none,Option.map_some]

open private freezeSource FinalizerSource.rows FinalizerSource.jumps
  FinalRow FinalRow.mk FinalRow.key FinalRow.row FinalRow.inside FinalRow.definitionOnly
  FinalizerSource.slots
  definitionGate environment sharedReturnSites scalarSlotRequests
  refreshEmptyBranches liveEntryBlocks resolvedTarget from Decompiler.Projection

/-- Projection never relies on a coincidence between map keys and row PCs. -/
theorem freezeSource_rows (v : View) :
    (FinalizerSource.rows (freezeSource v)).map (fun info => (FinalRow.key info,FinalRow.row info)) =
      v.rows.toList := by
  simp [freezeSource,List.map_map,Function.comp_def]

theorem freezeSource_order (v : View) :
    ((FinalizerSource.rows (freezeSource v)).mergeSort
      (fun a b => FinalRow.key a ≤ FinalRow.key b)).map FinalRow.row =
      (v.rows.toList.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd := by
  simp only [freezeSource]
  rw [← List.map_mergeSort (r := fun a b => decide (a.1 ≤ b.1)) (fun _ _ _ _ => rfl),
    List.map_map]
  rfl

/-- All dynamic fields, including inlining, liveness, slot demand and frame
    frontiers, may vary while the underlying source and input rules agree. -/
theorem freezeSource_eq (a b : View) (rows : a.rows = b.rows)
    (display : a.memoryDisplay = b.memoryDisplay) (mode : a.memoryMode = b.memoryMode)
    (flow : a.flow = b.flow) (collapsed : a.collapsed = b.collapsed)
    (incoming : a.incoming = b.incoming) (jumps : a.jumpStacks = b.jumpStacks) :
    freezeSource a = freezeSource b := by
  have edges : frameIncoming a = frameIncoming b := by
    funext pc
    simp only [frameIncoming,View.edge?,rows,collapsed,incoming,jumps]
  have gates : definitionGate a = definitionGate b := by
    funext row
    simp only [definitionGate,display,flow]
  have returns : sharedReturnSites a = sharedReturnSites b := by
    simp only [sharedReturnSites,rows,incoming]
  have slots : scalarSlotRequests a = scalarSlotRequests b := by
    funext source
    simp only [scalarSlotRequests,View.memoryRule,display,mode,flow]
  unfold freezeSource
  rw [edges,gates,returns,slots,rows,collapsed]

private def originalDefinitionOnly (v : View) (row : Line) : Bool :=
  let op := row.instruction.opcode
  if v.memoryDisplay.joinedBytes.sentinels.contains row.pc || v.memoryDisplay.outputBuffers.starts.contains row.pc || v.memoryDisplay.outputBuffers.writes.contains row.pc ||
      v.memoryDisplay.dynamicABI.headStores.contains row.pc || v.memoryDisplay.dynamicABI.roles.contains row.pc ||
      v.memoryDisplay.moves.moves.contains row.pc || v.memoryDisplay.arrays.headers.contains row.pc ||
      v.memoryDisplay.arrays.reserves.contains row.pc || v.memoryDisplay.wordFrames.roles.contains row.pc || v.memoryDisplay.copyObjects.roles.contains row.pc ||
      v.memoryDisplay.copyObjects.zeroFills.contains row.pc then false else
  if let some (_,role) := v.memoryDisplay.packedHashes.atSite row.pc then role == .length else
  pureWord op || literal op || stackMove op || (environment op).isSome ||
    v.memoryDisplay.content.loads.contains row.pc || v.memoryDisplay.loads.contains row.pc ||
    v.memoryDisplay.buffers.loads.contains row.pc ||
    (v.values.contains row.pc && (v.flow.copies.contains row.pc || op == 0x20 ||
      op == 0x35 || IR.DefUse.ordered op))

/-- The gate consults the current inlining map, including when a pinned
    word has been restored between dependency construction and pruning. -/
theorem definitionGate_eq_original (v : View) (row : Line) (key : Nat) (inside : Bool) :
    FinalRow.definitionOnly (FinalRow.mk key row (definitionGate v row) inside) v =
      originalDefinitionOnly v row := by
  simp only [FinalRow.definitionOnly,definitionGate,originalDefinitionOnly]
  generalize v.memoryDisplay.packedHashes.atSite row.pc = packed
  split <;> rename_i eq
  all_goals split at eq <;> simp_all
  all_goals cases packed <;> simp_all
  all_goals split at eq <;> simp_all
  all_goals grind

/-- Both static decisions used by the graph and pruning loops, for each
    actual row in the frozen plan and the current dynamic bindings. -/
theorem frozen_row_checks (initial current : View) (same : freezeSource initial = freezeSource current)
    (info : FinalRow) (member : info ∈ FinalizerSource.rows (freezeSource initial)) :
    FinalRow.definitionOnly info current = originalDefinitionOnly current (FinalRow.row info) ∧
    FinalRow.inside info = current.collapsed.toList.any (fun (_,summary) =>
      summary.header ≤ (FinalRow.row info).pc && (FinalRow.row info).pc < summary.exitPC) := by
  rw [same] at member
  simp only [freezeSource,List.mem_map] at member
  obtain ⟨⟨key,row⟩,_,rfl⟩ := member
  exact ⟨definitionGate_eq_original current row key _,rfl⟩

private def originalEmptyBranches (v : View) : View :=
  let hasEntry := fun pc =>
    v.memoryDisplay.content.regionPhis.any (·.slot.reference.header == pc) ||
      v.live.toList.any fun
        | .entry block _ => block == pc
        | .word _ => false
  let hasOpaque := v.rows.toList.any fun (_,row) =>
    [0x56,0x57].contains row.instruction.opcode && !resolvedTarget v row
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

theorem refreshEmptyBranches_eq_original (v : View) :
    refreshEmptyBranches v (FinalizerSource.jumps (freezeSource v)) = originalEmptyBranches v := by
  have opaqueSites : (FinalizerSource.jumps (freezeSource v)).any (!resolvedTarget v ·) =
      v.rows.toList.any (fun (_,row) =>
        [0x56,0x57].contains row.instruction.opcode && !resolvedTarget v row) := by
    simp only [freezeSource,List.any_filterMap]
    apply congrArg (fun predicate => v.rows.toList.any predicate)
    funext pair
    cases h : [0x56,0x57].contains pair.2.instruction.opcode <;> rfl
  simp only [refreshEmptyBranches,opaqueSites,originalEmptyBranches,liveEntryBlocks_contains]
  rfl

/-! ## Delaying the dead and inlined checks to slot insertion -/

open private refreshScalarSlots from Decompiler.Projection

private def originalSlots (v : View) : View := Id.run do
  let mut slots : Std.HashSet Nat := {}
  for (pc,row) in v.rows.toList do
    if v.readingDead.contains pc || v.values.contains pc then continue
    if let some slot := v.memoryDisplay.loads[pc]? then slots := slots.insert slot
    let rule := v.memoryRule pc
    if !v.memoryDisplay.content.loads.contains pc then
      if let some (.argument slot) := rule.word then slots := slots.insert slot
    if !v.memoryDisplay.content.consumers.contains pc then
      for (operand,index) in (rule.bytes.getD []).zipIdx do
        if let .argument slot := operand then
          if ((v.flow.byteRefs.getD pc [])[index]?.join).isNone then slots := slots.insert slot
    -- CALL input/output structures continue to use the original source
    -- operands; only the scalar forwarding interface is being minimized.
    if row.instruction.opcode == 0x51 && v.memoryDisplay.memory.contains pc then
      if let some (.argument slot) := rule.word then slots := slots.insert slot
  return {v with readingSlots := some slots}

/-- Both production collection and the original enabled row reduce
    definitionally to this loop with different insertion functions. -/
private def emitSlots {α : Type} (v : View) (pc : Nat) (row : Line) (put : α → Nat → α)
    (init : α) : Id (ForInStep α) := do
  let mut slots := init
  if let some slot := v.memoryDisplay.loads[pc]? then slots := put slots slot
  let rule := v.memoryRule pc
  if !v.memoryDisplay.content.loads.contains pc then
    if let some (.argument slot) := rule.word then slots := put slots slot
  if !v.memoryDisplay.content.consumers.contains pc then
    for (operand,index) in (rule.bytes.getD []).zipIdx do
      if let .argument slot := operand then
        if ((v.flow.byteRefs.getD pc [])[index]?.join).isNone then slots := put slots slot
  if row.instruction.opcode == 0x51 && v.memoryDisplay.memory.contains pc then
    if let some (.argument slot) := rule.word then slots := put slots slot
  return .yield slots

private def disabled (v : View) (pc : Nat) := v.readingDead.contains pc || v.values.contains pc

private def readSlot (v : View) (item : Nat × Nat) (slots : Std.HashSet Nat) : Std.HashSet Nat :=
  if disabled v item.1 then slots else slots.insert item.2

private def selectedSlots (v : View) (items : Array (Nat × Nat)) : Std.HashSet Nat :=
  items.foldl (fun slots item => readSlot v item slots) {}

private theorem as_selected (v : View) (items : Array (Nat × Nat)) :
    refreshScalarSlots v items = {v with readingSlots := some (selectedSlots v items)} := by
  have step : (fun (item : Nat × Nat) (slots : Std.HashSet Nat) =>
      if disabled v item.1 then pure (ForInStep.yield slots) else pure (.yield (slots.insert item.2))
      : _ → _ → Id (ForInStep (Std.HashSet Nat))) =
      fun item slots => pure (.yield (readSlot v item slots)) := by
    funext item slots
    unfold readSlot
    split <;> rfl
  unfold selectedSlots
  rw [← show ∀ items : Array (Nat × Nat), (forIn items ({} : Std.HashSet Nat)
        (fun item slots => pure (.yield (readSlot v item slots))) : Id _).run =
          items.foldl (fun slots item => readSlot v item slots) {} from
    fun items => by rw [Array.forIn_pure_yield_eq_foldl]; rfl]
  rw [← step]
  rfl

private theorem as_queued (v : View) (rows : List (Nat × Line)) :
    scalarSlotRequests v rows = (forIn rows (#[] : Array (Nat × Nat)) fun (pc,row) slots =>
      emitSlots v pc row (fun acc slot => acc.push (pc,slot)) slots : Id _).run := by rfl

private theorem as_original (v : View) :
    originalSlots v = {v with readingSlots := some ((forIn v.rows.toList ({} : Std.HashSet Nat)
        fun (pc,row) slots => if disabled v pc then pure (.yield slots) else
          emitSlots v pc row Std.HashSet.insert slots : Id _).run)} := by rfl


private def byteRequest (v : View) (pc : Nat) (arg : IR.Flow.Operand × Nat) : Option Nat :=
  match arg.1 with
  | .argument slot => if ((v.flow.byteRefs.getD pc [])[arg.2]?.join).isNone then some slot else none
  | _ => none

private def byteStep {α : Type} (v : View) (pc : Nat) (put : α → Nat → α)
    (item : IR.Flow.Operand × Nat) (slots : α) : Id (ForInStep α) := do
  let mut slots := slots
  let (operand,index) := item
  if let .argument slot := operand then
    if ((v.flow.byteRefs.getD pc [])[index]?.join).isNone then slots := put slots slot
  return .yield slots

private theorem byteFold {α : Type} (v : View) (pc : Nat) (put : α → Nat → α)
    (args : List (IR.Flow.Operand × Nat)) (init : α) :
    (forIn args init (byteStep v pc put) : Id α).run =
      (args.filterMap (byteRequest v pc)).foldl put init := by
  induction args generalizing init with
  | nil => rfl
  | cons item rest ih =>
    rw [List.forIn_cons]
    rcases item with ⟨operand,index⟩
    cases operand <;> simp only [byteStep,byteRequest,List.filterMap_cons]
    all_goals try exact ih _
    split <;> exact ih _

private def argSlots (word : Option IR.Flow.Operand) : List Nat :=
  match word with | some (.argument n) => [n] | _ => []

private def emitArg {α β : Type} (word : Option IR.Flow.Operand) (put : α → Nat → α)
    (next : α → β) (slots : α) : β :=
  if let some (.argument n) := word then next (put slots n) else next slots

private theorem emitArg_eq {α β : Type} (word : Option IR.Flow.Operand) (put : α → Nat → α)
    (next : α → β) (slots : α) :
    emitArg word put next slots = next ((argSlots word).foldl put slots) := by
  unfold emitArg argSlots
  split <;> rfl

private def slotList (v : View) (pc : Nat) (row : Line) : List Nat :=
  let rule := v.memoryRule pc
  v.memoryDisplay.loads[pc]?.toList ++
    (if !v.memoryDisplay.content.loads.contains pc then argSlots rule.word else []) ++
    (if !v.memoryDisplay.content.consumers.contains pc then
       (rule.bytes.getD []).zipIdx.filterMap (byteRequest v pc) else []) ++
    (if row.instruction.opcode == 0x51 && v.memoryDisplay.memory.contains pc then
       argSlots rule.word else [])

private theorem emitSlots_eq {α : Type} (v : View) (pc : Nat) (row : Line) (put : α → Nat → α)
    (init : α) : emitSlots v pc row put init = pure (.yield ((slotList v pc row).foldl put init)) := by
  let rule := v.memoryRule pc
  let last (slots : α) : Id (ForInStep α) :=
    if row.instruction.opcode == 0x51 && v.memoryDisplay.memory.contains pc then
      emitArg rule.word put (fun s => pure (.yield s)) slots else pure (.yield slots)
  let bytes (slots : α) : Id (ForInStep α) :=
    if !v.memoryDisplay.content.consumers.contains pc then
      last ((forIn (rule.bytes.getD []).zipIdx slots (byteStep v pc put) : Id α).run)
    else last slots
  let word (slots : α) : Id (ForInStep α) :=
    if !v.memoryDisplay.content.loads.contains pc then emitArg rule.word put bytes slots
    else bytes slots
  change (if let some slot := v.memoryDisplay.loads[pc]? then word (put init slot)
    else word init) = _
  simp only [word,bytes,last,rule,emitArg_eq,byteFold,slotList,List.foldl_append]
  cases v.memoryDisplay.loads[pc]? <;> cases v.memoryDisplay.content.loads.contains pc <;>
    cases v.memoryDisplay.content.consumers.contains pc <;>
    cases (row.instruction.opcode == 0x51 && v.memoryDisplay.memory.contains pc) <;> rfl


private theorem selected_fold (v : View) (pc : Nat) (slots : List Nat)
    (init : Array (Nat × Nat)) :
    selectedSlots v (slots.foldl (fun acc slot => acc.push (pc,slot)) init) =
      if disabled v pc then selectedSlots v init
      else slots.foldl Std.HashSet.insert (selectedSlots v init) := by
  induction slots generalizing init with
  | nil => simp
  | cons slot rest ih =>
    rw [List.foldl_cons,ih]
    simp only [selectedSlots,Array.foldl_push,readSlot,List.foldl_cons]
    split <;> rfl

private theorem replaySlots (v : View) (rows : List (Nat × Line)) (init : Array (Nat × Nat)) :
    selectedSlots v ((forIn rows init fun (pc,row) slots =>
      emitSlots v pc row (fun acc slot => acc.push (pc,slot)) slots : Id _).run) =
    (forIn rows (selectedSlots v init) fun (pc,row) slots =>
      if disabled v pc then pure (.yield slots)
      else emitSlots v pc row Std.HashSet.insert slots : Id _).run := by
  induction rows generalizing init with
  | nil => rfl
  | cons item rows ih =>
    rcases item with ⟨pc,row⟩
    rw [List.forIn_cons,List.forIn_cons]
    simp only [emitSlots_eq,pure_bind] at ih ⊢
    cases h : disabled v pc <;>
      simp only [h,↓reduceIte,Bool.false_eq_true,pure_bind,ih,selected_fold]

/-- For every view, filtering the recorded occurrences replays the original
    insertions in order, including repeats from distinct operands. -/
theorem refreshScalarSlots_eq_original (v : View) :
    refreshScalarSlots v (FinalizerSource.slots (freezeSource v)) = originalSlots v := by
  change refreshScalarSlots v (scalarSlotRequests v v.rows.toList) = originalSlots v
  rw [as_selected,as_queued,replaySlots,as_original]
  rfl

/-- The actual composed checks in a finalization round reproduce the
    original view including both updated fields and all untouched fields. -/
theorem refresh_checks_eq_original (initial current : View)
    (same : freezeSource initial = freezeSource current) :
    refreshEmptyBranches
      (refreshScalarSlots current (FinalizerSource.slots (freezeSource initial)))
      (FinalizerSource.jumps (freezeSource initial)) = originalEmptyBranches (originalSlots current) := by
  rw [same,refreshScalarSlots_eq_original]
  have still : freezeSource current = freezeSource (originalSlots current) := by
    rw [as_original]
    exact freezeSource_eq _ _ rfl rfl rfl rfl rfl rfl rfl
  rw [still,refreshEmptyBranches_eq_original]

end Decompiler.Projection

namespace Decompiler.Reading.LayoutCache
open MemoryBytes
open private availableExpr from Decompiler.Reading.LayoutCache

private def originalAvailableExpr (samples : Std.HashSet Nat) : Expr → Bool
  | .ref (.word producer) | .sampledHash producer => samples.contains producer
  | .ref _ => false
  | .sampledUnary producer _ argument =>
      samples.contains producer && originalAvailableExpr samples argument
  | .lit _ => true
  | .unary _ argument => originalAvailableExpr samples argument
  | .binary _ left right => originalAvailableExpr samples left && originalAvailableExpr samples right
  | .ternary _ a b c =>
      originalAvailableExpr samples a && originalAvailableExpr samples b && originalAvailableExpr samples c

private def originalScope (request : Request) : LayoutSharing.Scope :=
  let samples := Std.HashSet.ofList request.samples
  let captures := Std.HashSet.ofList request.captures
  let returns := Std.HashSet.ofList request.returns
  let regions := Std.HashSet.ofList request.regions
  let words := fun expressions => expressions.all (originalAvailableExpr samples)
  let bytes := fun values => values.all fun (value : Value) =>
    value.sourceSites.all returns.contains && value.savedSites.all captures.contains &&
      value.regionRefs.all regions.contains
  {tests := fun tests => words (tests.flatMap ByteLift.Test.exprs) &&
      bytes (tests.flatMap ByteLift.Test.values)
   values := fun plan => words plan.exprs && bytes plan.values}

/-- The general membership callback also preserves the previous indexed
    scope used for layout recovery, for both tests and value plans. -/
theorem Request.scope_eq_original (request : Request) : request.scope = originalScope request := by
  have same (samples : Std.HashSet Nat) :
      availableExpr samples.contains = originalAvailableExpr samples := by
    funext expression
    induction expression with
    | ref r => cases r <;> rfl
    | _ => simp_all only [availableExpr,originalAvailableExpr]
  simp only [Request.scope,scopeBy,originalScope,same]

end Decompiler.Reading.LayoutCache
