import Decompiler.Memory.ByteState
import Decompiler.BoundedHistory
import Decompiler.CertifiedCache
import Decompiler.Memory.ByteScalar
import Decompiler.Memory.BytePathFactsSound
import Decompiler.Memory.ByteGuardQuery
import Decompiler.Memory.ByteCoordinatesFacts
import Decompiler.Memory.ByteCellInvariantFacts
import Decompiler.Memory.ByteMembership
import Decompiler.Memory.ByteImage
import Decompiler.Memory.ByteNormalize
import Decompiler.Memory.ByteHeapContextFacts
import Decompiler.Memory.ByteHeapIndex
import Decompiler.Memory.ByteScalarNames
import Decompiler.Memory.ByteAccess
import Decompiler.Memory.ByteCall
import Decompiler.Memory.ByteAvailability
import Decompiler.Memory.ByteLoops
import Decompiler.Memory.ByteSchedule
import Decompiler.Memory.ByteFrameFacts
import Decompiler.Memory.ByteIndexedRegionFacts
import Decompiler.Memory.ByteScheduleCutFacts
import Decompiler.Memory.ByteControlFacts
import Decompiler.Memory.ByteControlMacroFacts
import Decompiler.Memory.ByteRegionPlan
import Decompiler.Memory.ByteLoopRegionsFacts
import Decompiler.Memory.ByteDefinitionsFacts
import Decompiler.Memory.BytePreservedRegionsFacts
import Decompiler.Memory.ByteObservedWordFacts
import Decompiler.Memory.ByteResourceContext
import Decompiler.Reading.ValueAvailability
import Decompiler.Memory.CooperativeRange
import Decompiler.Graph.Flow

namespace Decompiler.MemoryBytes

open EvmSemantics SSA

/-- A call result is bound on normal caller resumption, after all input bytes
    have been sampled. It is deliberately separate from pre-instruction
    `captures`. These operands are the actual SSA output window, not a
    path-specific simplification or the full returndata length. -/
structure CallResultPlan where
  outputOffset : Expr
  outputCapacity : Expr
  deriving Repr, DecidableEq, Inhabited

/-- One independently charged trial of declarations retained from an earlier
    scalar round. The current solver supplies all costs and rejection data. -/
structure ProposalAttempt where
  withCells : Bool
  accepted : Bool
  cost : Nat
  failure : Option String
  regionsRejected : List RegionRef
  cellsRejected : List ByteCellInvariant.Seed

/-- Every claim is keyed by a source instruction. Values refer to immutable
    snapshots defined at their actual producer, never a later re-evaluation. -/
structure FlowPlan where
  consumers : Std.HashMap Nat Value := {}
  loads : Std.HashMap Nat Value := {}
  captures : Std.HashMap Nat Value := {}
  /-- Source-bound operands of every memory access, including unresolved
      readers. An operand is published only when every incoming alternative
      supplies the same expression. Residual demand must still check that its
      word/entry snapshots are not rebound while walking predecessor edges. -/
  accessArgs : Std.HashMap Nat (List (Option Expr)) := {}
  callResults : Std.HashMap Nat CallResultPlan := {}
  /-- RETURNDATASIZE samples linked to the most recent completed call on
      every incoming path. The value remains a word-sized length sample. -/
  returnDataSizes : Std.HashMap Nat Nat := {}
  /-- Complete simultaneous byte parameters, checked on every actual
      incoming edge before the reading view may reference a region. -/
  regionPhis : List RegionPhiPlan := []
  availableRegions : Std.HashMap Nat (List RegionRef) := {}
  /-- Candidate discovery has no execution or rendering effect. Only a
      separately closed second solve may promote these slots to regionPhis. -/
  regionCandidates : List ByteRegionPhi.Slot := []
  cellCandidates : List ByteCellInvariant.Seed := []
  cellInvariants : List ByteCellInvariant.Seed := []
  cellRejected : List ByteCellInvariant.Seed := []
  /-- The optional joint cell/region phase has its own eight-attempt bound.
      If it fails, the original region-only phase starts with its untouched
      candidates and allowance. Neither phase publishes a partial solve. -/
  cellAttempts : Nat := 0
  cellAttemptCost : Nat := 0
  cellRegionRejected : List RegionRef := []
  cellFailure : Option String := none
  /-- Mutable scalar positions already generalized by the closed first
      solve. The second solve forgets their first-arrival literals up front,
      so later loop guards do not meet an obsolete literal-only history. -/
  regionEntryDepths : Std.HashMap Nat (List Nat) := {}
  regionRejected : List RegionRef := []
  regionAttempts : Nat := 0
  regionAttemptCost : Nat := 0
  regionFailure : Option String := none
  /-- Repeated reads and complex pure computations may reuse a previously
      evaluated word. These are scalar identities, not new evaluations:
      consumers retain the original producer's sampling point. -/
  scalarAliases : Std.HashMap Nat Expr := {}
  /-- Pure expressions known to equal existing source definitions at each
      byte claim. Only common incoming identities survive merging. They are
      applied after closure, never to the heap used for range reasoning. -/
  scalarNames : Std.HashMap Nat ScalarNames.Names := {}
  /-- Numeric observations at actual source outputs, joined over every local
      incoming alternative. The cooperative range reducer feeds these back
      only after this entire byte analysis has passed its closure check. -/
  scalarBounds : CooperativeRange.Table := {}
  /-- Facts and earlier sampled reads common to every execution reaching a
      byte query. Layout reductions use these instead of rediscovering guards
      after def-use has already been frozen. -/
  commonFacts : Std.HashMap Nat (List Fact) := {}
  availableReads : Std.HashMap Nat (List Nat) := {}
  availableSamples : Std.HashMap Nat (List Nat) := {}
  availableCaptures : Std.HashMap Nat (List Nat) := {}
  /-- Successful earlier MSTOREs common to every incoming path. Resource
      refinement requires a declared gas context and a separate semantic
      certificate; these observations alone impose no gas restriction. -/
  availableAccesses : Std.HashMap Nat (List CompletedStore) := {}
  /-- Preserve the alternatives behind the common availability intersection.
      A nested byte choice may use them only after excluding contradictory
      paths; it may never union mutually exclusive bindings. -/
  availablePaths : Std.HashMap Nat (List AvailablePath) := {}
  writes : Std.HashSet Nat := {}
  loops : Std.HashMap Nat MemoryByteLoops.Summary := {}
  complete : Bool := true
  /-- No claims are published until all propagated inputs have been rechecked
      against fresh transfers. This is closure of this finite frontend, not
      an end-to-end theorem about the rendered text. -/
  closed : Bool := false
  /-- Dependency closure may be reached with a deliberately coarse byte
      expression. Report normalization exhaustion separately from closure. -/
  normalizationLimited : Bool := false
  processed : Nat := 0
  /-- Actual scheduling graph diagnostics; context expansion comes only from
      the checked range certificate and is independent of printed helpers. -/
  contextualControl : Bool := false
  controlNodes : Nat := 0
  controlEdges : Nat := 0
  controlFallback : Bool := false
  analysisCost : Nat := 0
  failure : Option String := none
  contextAttemptCost : Nat := 0
  contextFailure : Option String := none
  proposalAttempt : Option ProposalAttempt := none
  deriving Inhabited

/-- One interface for every byte consumer. CALL inputs are inspected before
    its output writes and storage effects; CREATE reads initcode similarly. -/
def consumerIndex : UInt8 → Option Nat
  | 0x20 | 0xf3 | 0xfd | 0xa0 | 0xa1 | 0xa2 | 0xa3 | 0xa4 => some 0
  | 0xf1 | 0xf2 => some 3
  | 0xf4 | 0xfa => some 2
  | 0xf0 | 0xf5 => some 1
  | _ => none

def copyOpcode (op : UInt8) : Bool := [0x37,0x39,0x3e,0x3c,0x5e].contains op

/-- Access metadata is useful even when no byte-content claim can be made.
    Keep this separate from a successful query: otherwise precisely the raw
    readers that seed residual demand lose their symbolic operand identities. -/
def memoryAccessOpcode (op : UInt8) : Bool :=
  (consumerIndex op).isSome || copyOpcode op || [0x51,0x52,0x53,0x59].contains op

private def exprNodes : Nat → Expr → Nat
  | 0,_ => 129
  | _+1,.ref _ | _+1,.lit _ | _+1,.sampledHash _ => 1
  | n+1,.unary _ a | n+1,.sampledUnary _ _ a => 1+exprNodes n a
  | n+1,.binary _ a b => 1+exprNodes n a+exprNodes n b
  | n+1,.ternary _ a b c => 1+exprNodes n a+exprNodes n b+exprNodes n c

private def boundedExpr (fallback : Expr) (e : Expr) : Expr :=
  if exprNodes 24 e ≤ 128 then e else fallback

structure PathGuard where
  site : Nat
  condition : Expr
  taken : Bool
  deriving DecidableEq, Repr

structure BranchEdge where
  site : Nat
  condition : Expr
  takenPC : Nat
  fallPC : Nat
  deriving DecidableEq, Repr

structure FlowState where
  heap : Heap := {}
  /-- Current contents of the few explicitly carried regions. Unlike a
      growing whole-memory image, these are frozen again at every checked
      header edge and have a fixed parameter identity within an iteration. -/
  carriedRegions : List ByteLoopRegions.Current := []
  boundRegions : List RegionRef := []
  entryScopes : List Nat := []
  image : Option ByteImage.Image := none
  stack : List Expr := []
  storage : List (Expr × Expr) := []
  /-- Current live EVM return buffer. Older call snapshots remain immutable;
      this field selects only the buffer read by a new size/copy operation. -/
  returnData : Option Nat := none
  /-- Partial call-output regions survive without a complete memory image.
      Their lengths become usable only after a matching size sample/guard. -/
  returnedWindows : List ByteCall.ReturnedWindow := []
  /-- Availability of actual pure producers, capped to bound comparison and
      join cost. Checked loop cuts retire component-local producers, so a PC
      alone never identifies values from successive dynamic iterations. -/
  scalarNames : ScalarNames.Names := []
  /-- Exact equations for completed MLOAD samples. Region coordinates may
      use their common physical names across different caller expressions;
      these equations retire with either side's dynamic source bindings. -/
  readNames : ByteCoordinates.Names := []
  /-- Validated current-memory predicates and facts obtained from their real
      MLOAD outputs. These are independent from historical branch guards. -/
  cells : List ByteCellInvariant.Cell := []
  provenFacts : List Fact := []
  saved : List (Nat × Value) := []
  reads : List Nat := []
  samples : List Nat := []
  accesses : List CompletedStore := []
  guards : List PathGuard := []
  branch : Option BranchEdge := none
  jump : Option Nat := none
  /-- An output with no known stack wiring is renamed to the destination's
      actual entry parameters when it crosses an edge. -/
  unknownExit : Bool := false
  deriving Inhabited, DecidableEq, Repr

/-- A shared immutable field needs no structural traversal. The fallback is
    the complete original comparison, and the runtime shortcut is admitted
    only with its reflexivity proof. Distinct allocations are never identified
    by an address, a source PC, or a hash. Supply the primitive at the
    call site so the compiler checks each concrete field type. -/
@[inline] private def sameSharedField {α : Type} [DecidableEq α] (left right : α)
    (fast : (a b : α) → (k : Unit → Bool) → (a = b → k () = true) → Bool := withPtrEq) : Bool :=
  fast left right (fun _ => decide (left = right))
    (by intro same; simp only [same,decide_true])

private theorem sameSharedField_iff {α : Type} [DecidableEq α] (left right : α) :
    sameSharedField left right = true ↔ left = right := by
  simp only [sameSharedField,withPtrEq,decide_eq_true_eq]

/-- Queue, join and exact-memo comparisons inspect all state fields. The
    fields are immutable and often shared even when the enclosing state was
    rebuilt by one instruction. Test that sharing separately for each field;
    an unequal field still takes its full structural comparison. -/
private def sameStateFields (left right : FlowState) : Bool :=
  sameSharedField left.heap right.heap &&
  sameSharedField left.carriedRegions right.carriedRegions &&
  sameSharedField left.boundRegions right.boundRegions &&
  sameSharedField left.entryScopes right.entryScopes &&
  sameSharedField left.image right.image &&
  sameSharedField left.stack right.stack &&
  sameSharedField left.storage right.storage &&
  sameSharedField left.returnData right.returnData &&
  sameSharedField left.returnedWindows right.returnedWindows &&
  sameSharedField left.scalarNames right.scalarNames &&
  sameSharedField left.readNames right.readNames &&
  sameSharedField left.cells right.cells &&
  sameSharedField left.provenFacts right.provenFacts &&
  sameSharedField left.saved right.saved &&
  sameSharedField left.reads right.reads &&
  sameSharedField left.samples right.samples &&
  sameSharedField left.accesses right.accesses &&
  sameSharedField left.guards right.guards &&
  sameSharedField left.branch right.branch &&
  sameSharedField left.jump right.jump &&
  sameSharedField left.unknownExit right.unknownExit

private theorem sameStateFields_iff (left right : FlowState) :
    sameStateFields left right = true ↔ left = right := by
  cases left
  cases right
  simp only [sameStateFields,Bool.and_eq_true,sameSharedField_iff,FlowState.mk.injEq,and_assoc]

/-- This instance changes the execution cost of equality only. Its result
    remains Lean's decidable equality proposition for the entire state, so
    existing memo certificates and closure conditions retain their inputs. -/
private def sharedStateDecEq (left right : FlowState) : Decidable (left = right) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) left right fun _ =>
    if checked : sameStateFields left right = true then
      isTrue ((sameStateFields_iff left right).mp checked)
    else isFalse (fun same => checked ((sameStateFields_iff left right).mpr same))

private theorem sharedStateDecEq_eq (left right : FlowState) :
    sharedStateDecEq left right = instDecidableEqFlowState left right :=
  Subsingleton.elim _ _

local instance (priority := high) : DecidableEq FlowState := sharedStateDecEq

private def unknown (pc : Nat) : FlowState :=
  {stack := (List.range 96).map fun d => Expr.ref (.entry pc d),entryScopes := [pc]}

/-- Facts are attached to the sampled expression tested by the branch. They
    never constrain a later execution merely because it has the same opcode. -/
private def pathFacts (guards : List PathGuard) (initial : List Fact := []) : List Fact :=
  FactIndex.pathReference initial (guards.map fun guard => (guard.condition,guard.taken))

private def contextualIndex (ranges : CooperativeRange.Table) (guards : List PathGuard)
    (expressions : List Expr) : FactIndex.Context :=
  (FactIndex.Context.ofFacts (CooperativeRange.forExprs ranges
    (expressions ++ guards.map (·.condition)))).path
      (guards.map fun guard => (guard.condition,guard.taken))

private abbrev ContextQuery := List PathGuard → List Expr → FactIndex.Context

/-- Prepare one guard prefix for a complete incoming block state. Requests
    with different guards keep the independent reference query; every hit
    still selects all of that instruction's operand facts in original order. -/
private def preparedQuery (ranges : CooperativeRange.Table) (expected : List PathGuard)
    (prepared : ByteGuardQuery.Prepared ranges
      (expected.map fun guard => (guard.condition,guard.taken))) : ContextQuery :=
  fun guards expressions =>
    if withPtrEq guards expected (fun _ => guards == expected)
        (by intro same; simp only [same,BEq.rfl]) then prepared.query expressions
    else contextualIndex ranges guards expressions

private theorem preparedQuery_eq (ranges : CooperativeRange.Table) (expected : List PathGuard)
    (prepared : ByteGuardQuery.Prepared ranges
      (expected.map fun guard => (guard.condition,guard.taken))) :
    preparedQuery ranges expected prepared = contextualIndex ranges := by
  funext guards expressions
  by_cases same : guards = expected
  · subst guards
    simp only [preparedQuery,withPtrEq,BEq.rfl,↓reduceIte,ByteGuardQuery.Prepared.query_eq]
    simp only [ByteGuardQuery.reference,contextualIndex,List.map_map,Function.comp_def]
  · simp only [preparedQuery,withPtrEq,beq_iff_eq,same,↓reduceIte]

private theorem pathFacts_reference (guards : List PathGuard) (initial : List Fact) :
    pathFacts guards initial = FactIndex.pathReference initial
      (guards.map fun guard => (guard.condition,guard.taken)) := rfl

/-- The cached lookup preserves the complete ordered publication, not just
    its semantic validity. No path predicate or operand fact is dropped. -/
private theorem contextualIndex_facts (ranges : CooperativeRange.Table)
    (guards : List PathGuard) (expressions : List Expr) :
    (contextualIndex ranges guards expressions).facts = pathFacts guards
      (CooperativeRange.forExprs ranges (expressions ++ guards.map (·.condition))) := by
  rw [contextualIndex,FactIndex.Context.path_facts,← pathFacts_reference]
  rfl

private def contextualFacts (ranges : CooperativeRange.Table) (guards : List PathGuard)
    (expressions : List Expr) : List Fact :=
  (contextualIndex ranges guards expressions).facts

/-- Facts learned from completed MLOADs extend each current query. Their
    source expressions participate in operand selection before the prepared
    guard prefix is replayed; the learned facts themselves stay outside that
    reusable guard-only prefix and are prepended in their original order. -/
private def stateIndexWith (query : ContextQuery) (state : FlowState)
    (expressions : List Expr) : FactIndex.Context :=
  (query state.guards (expressions ++ state.provenFacts.map (·.1))).prependAll state.provenFacts

private def stateIndex (ranges : CooperativeRange.Table) (state : FlowState)
    (expressions : List Expr) : FactIndex.Context :=
  stateIndexWith (contextualIndex ranges) state expressions

private def feasible (ranges : CooperativeRange.Table) (guards : List PathGuard) : Bool :=
  let context := contextualIndex ranges guards []
  context.facts.all fun (e,_) => !(context.index.bounds e).isEmpty

/-- One fixed range table and one exact ordered guard list determine both the
    reusable operand-query prefix and the edge feasibility decision. Keep the
    latter lazy because a block input can need only the former. -/
private structure GuardEvaluation (ranges : CooperativeRange.Table) (guards : List PathGuard) where
  prepared : ByteGuardQuery.Prepared ranges (guards.map fun guard => (guard.condition,guard.taken))
  possible : Thunk Bool
  correct : possible.get = feasible ranges guards

private def GuardEvaluation.prepare (ranges : CooperativeRange.Table) (guards : List PathGuard) :
    GuardEvaluation ranges guards :=
  let prepared := ByteGuardQuery.prepare ranges (guards.map fun guard => (guard.condition,guard.taken))
  let possible := Thunk.mk fun _ =>
    let context := prepared.query []
    context.facts.all fun (e,_) => !(context.index.bounds e).isEmpty
  ⟨prepared,possible,by
    have same : prepared.query [] = contextualIndex ranges guards [] := by
      rw [ByteGuardQuery.Prepared.query_eq]
      simp only [ByteGuardQuery.reference,contextualIndex,List.map_map,Function.comp_def]
    exact congrArg (fun context : FactIndex.Context =>
      context.facts.all fun (e,_) => !(context.index.bounds e).isEmpty) same⟩

/-- Hash only the inexpensive branch site and direction. The dependent map
    compares complete lists, including every scalar expression, before it can
    return evidence at the requested key. Hash collisions cannot share a fact. -/
private instance : Hashable PathGuard where
  hash guard := mixHash (hash guard.site) (hash guard.taken)

private abbrev GuardMemo (ranges : CooperativeRange.Table) :=
  Std.DHashMap (List PathGuard) (GuardEvaluation ranges)

private def resolveGuard (ranges : CooperativeRange.Table) (guards : List PathGuard)
    (memo : GuardMemo ranges) : GuardEvaluation ranges guards × GuardMemo ranges :=
  match memo.get? guards with
  | some entry => (entry,memo)
  | none =>
    let entry := GuardEvaluation.prepare ranges guards
    (entry,memo.insert guards entry)

private def exactUnder (facts : List Fact) (e : Expr) : Expr :=
  let range := boundsWith facts e
  if range.lo == range.hi then numeral range.lo else e

/-- Refine subexpressions as well as the result. For example a proved-positive
    word count makes its nested ISZERO equal zero before the surrounding ADD
    is normalized. All folding remains conditional on this path's facts. -/
private def simplify (facts : List Fact) : Expr → Expr
  | e@(.ref _) | e@(.lit _) | e@(.sampledHash _) | e@(.sampledUnary _ _ _) => exactUnder facts e
  | .unary op a =>
      let a := simplify facts a
      exactUnder facts ((scalar op [a]).getD (.unary op a))
  | .binary op a b =>
      let a := simplify facts a
      let b := simplify facts b
      let reduced := if op == 0x16 then maskUnder facts a b
        else (scalar op [a,b]).getD (.binary op a b)
      exactUnder facts reduced
  | .ternary op a b c =>
      let a := simplify facts a
      let b := simplify facts b
      let c := simplify facts c
      exactUnder facts ((scalar op [a,b,c]).getD (.ternary op a b c))

private theorem indexedSimplify_eq (facts : List Fact) (index : FactIndex.Index facts) (expression : Expr) :
    index.simplify expression = simplify facts expression := by
  induction expression <;>
    simp_all only [FactIndex.Index.simplify,simplify,FactIndex.Index.exact_eq,
      FactIndex.exactReference,exactUnder,FactIndex.Index.mask_eq]

/-- Arithmetic/address/length formulas can benefit from a source name.
    Predicates keep their expression spelling, even when their operands are
    large: naming every boolean intermediate makes guards harder to read. -/
private def namingShape : Expr → Bool
  | .unary op _ => op == 0x19
  | .binary op _ _ => ![0x10,0x11,0x12,0x13,0x14].contains op
  | .ternary .. => true
  | _ => false

private def availableNamesWith (query : ContextQuery) (state : FlowState) (site : Nat) : ScalarNames.Names :=
  let context := stateIndexWith query state (state.scalarNames.map (·.1))
  -- Availability follows the executed CFG, not numeric PC order. A helper
  -- at an earlier byte address can consume a value computed by its caller
  -- at a larger PC. Cyclic/unknown inputs already clear the relation; only
  -- a self-reference at this exact checkpoint must be excluded here.
  let original := state.scalarNames.filter fun (_,pc) => pc != site
  let refined := original.filterMap fun (e,pc) =>
    let refined := context.index.simplify e
    if refined != e && namingShape refined then some (refined,pc) else none
  original ++ refined

private abbrev NameResolver := FlowState → Nat → ScalarNames.Names

private def refinedName (context : FactIndex.Context) (entry : Expr × Nat) : Option (Expr × Nat) :=
  let value := context.index.simplify entry.1
  if value != entry.1 && namingShape value then some (value,entry.2) else none

private theorem refinedName_filter (context : FactIndex.Context) (names : ScalarNames.Names) (site : Nat) :
    (names.filterMap (refinedName context)).filter (fun x => x.2 != site) =
      (names.filter fun x => x.2 != site).filterMap (refinedName context) := by
  induction names with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨expression,pc⟩
    by_cases kept : pc = site <;> by_cases named :
      context.index.simplify expression != expression && namingShape (context.index.simplify expression) <;>
      simp [refinedName,kept,named,ih]

/-- A scalar naming query reads only these three ordered state fields. Capture those
    fields alone so propagation can still release the rest of its input state. -/
private def prepareNames (query : ContextQuery) (names : ScalarNames.Names)
    (facts : List Fact) (guards : List PathGuard) : ScalarNames.Names :=
  let context := (query guards (names.map (·.1) ++ facts.map (·.1))).prependAll facts
  names ++ names.filterMap (refinedName context)

private theorem prepareNames_eq (query : ContextQuery) (state : FlowState) (site : Nat) :
    (prepareNames query state.scalarNames state.provenFacts state.guards).filter (fun x => x.2 != site) =
      availableNamesWith query state site := by
  unfold prepareNames availableNamesWith stateIndexWith
  rw [List.filter_append,refinedName_filter]
  rfl

/-- A name is usually retained at later instructions. Reuse the prepared list
    when every entry survives, including entries at a numerically later PC. -/
private def omitOwnName (names : ScalarNames.Names) (site : Nat) : ScalarNames.Names :=
  if names.all (fun x => x.2 != site) then names else names.filter (fun x => x.2 != site)

private theorem omitOwnName_eq (names : ScalarNames.Names) (site : Nat) :
    omitOwnName names site = names.filter (fun x => x.2 != site) := by
  unfold omitOwnName
  split
  next kept => exact (List.filter_eq_self.mpr (List.all_eq_true.mp kept)).symm
  next => rfl

/-- The thunk is a field of a concrete block object. Passing the snapshot to the
    block runner keeps one allocated thunk alive across all its instruction calls. -/
private structure NameSnapshot (query : ContextQuery) where
  names : ScalarNames.Names
  facts : List Fact
  guards : List PathGuard
  values : Thunk ScalarNames.Names
  values_eq : values.get = prepareNames query names facts guards

@[noinline] private def captureNames (query : ContextQuery) (names : ScalarNames.Names)
    (facts : List Fact) (guards : List PathGuard) : NameSnapshot query :=
  ⟨names,facts,guards,⟨fun _ => prepareNames query names facts guards⟩,rfl⟩

private def NameSnapshot.resolve {query : ContextQuery} (snapshot : NameSnapshot query) : NameResolver :=
  fun state site =>
    if state.scalarNames.isEmpty then [] else
    if sameSharedField state.scalarNames snapshot.names && sameSharedField state.provenFacts snapshot.facts &&
        sameSharedField state.guards snapshot.guards then
      omitOwnName snapshot.values.get site
    else availableNamesWith query state site

private theorem NameSnapshot.resolve_eq {query : ContextQuery} (snapshot : NameSnapshot query) :
    snapshot.resolve = availableNamesWith query := by
  funext state site
  unfold NameSnapshot.resolve
  split
  next empty =>
    have emptyNames := List.isEmpty_iff.mp empty
    simp [availableNamesWith,emptyNames]
  next =>
    split
    next hit =>
      simp only [Bool.and_eq_true,sameSharedField_iff] at hit
      simp only [omitOwnName_eq,snapshot.values_eq,← hit.1.1,← hit.1.2,← hit.2,prepareNames_eq]
    next => rfl

private abbrev CheckedNames (query : ContextQuery) :=
  {resolve : NameResolver // resolve = availableNamesWith query}

/-- This boundary consumes the snapshot itself before invoking the block loop.
    A partially applied state/site function would allow the compiler to push
    snapshot creation inside every call to that function. -/
@[noinline] private def withNameSnapshot {α : Type} {query : ContextQuery} (snapshot : NameSnapshot query)
    (run : CheckedNames query → α) : α :=
  run ⟨snapshot.resolve,snapshot.resolve_eq⟩

private def withBlockNames {α : Type} (query : ContextQuery) (input : FlowState)
    (run : CheckedNames query → α) : α :=
  withNameSnapshot (captureNames query input.scalarNames input.provenFacts input.guards) run

private theorem withBlockNames_eq {α : Type} (query : ContextQuery) (input : FlowState)
    (run : CheckedNames query → α) :
    withBlockNames query input run = run ⟨availableNamesWith query,rfl⟩ := by
  unfold withBlockNames withNameSnapshot
  apply congrArg run
  exact Subtype.ext (NameSnapshot.resolve_eq _)

private def onlyLiteral : Expr → Option Expr
  | .lit value => some (.lit value)
  | _ => none

private theorem onlyLiteral_scalar (names : ScalarNames.Names) (word : Expr) :
    onlyLiteral (ScalarNames.scalar names word) =
      (if (ScalarNames.lookup names word).isSome then none else onlyLiteral word) := by
  cases word <;> rw [ScalarNames.scalar] <;>
    split <;> simp_all [onlyLiteral]

private theorem lookup_names_append (left right : ScalarNames.Names) (word : Expr) :
    ScalarNames.lookup (left ++ right) word =
      (match ScalarNames.lookup left word with
       | some pc => some pc
       | none => ScalarNames.lookup right word) := by
  induction left with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key,pc⟩
    simp only [List.cons_append,ScalarNames.lookup]
    split <;> simp_all only

private theorem lookup_refined_literal (context : FactIndex.Context) (value : UInt256)
    (names : ScalarNames.Names) :
    ScalarNames.lookup (names.filterMap (refinedName context)) (.lit value) = none := by
  induction names with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key,pc⟩
    by_cases eligible :
        context.index.simplify key != key && namingShape (context.index.simplify key)
    · have different : context.index.simplify key ≠ .lit value := by
        intro h
        simp [h,namingShape] at eligible
      simp [refinedName,eligible,ScalarNames.lookup,different,ih]
    · simp [refinedName,eligible,ih]

private theorem lookup_available_literal (query : ContextQuery) (state : FlowState)
    (site : Nat) (value : UInt256) :
    ScalarNames.lookup (availableNamesWith query state site) (.lit value) =
      ScalarNames.lookup (state.scalarNames.filter fun x => x.2 != site) (.lit value) := by
  unfold availableNamesWith
  let context := stateIndexWith query state (state.scalarNames.map (·.1))
  let names := state.scalarNames.filter fun x => x.2 != site
  change ScalarNames.lookup (names ++ names.filterMap (refinedName context)) (.lit value) =
    ScalarNames.lookup names (.lit value)
  rw [lookup_names_append,lookup_refined_literal]
  cases ScalarNames.lookup names (.lit value) <;> rfl

/-- The load publishes a scalar alias only for a literal. A source name at a
    different checkpoint may replace that exact literal by a sampled word.
    Every refined name has an arithmetic shape, so it cannot replace a literal. -/
private def loadLiteral (state : FlowState) (site : Nat) : Expr → Option Expr
  | .lit value =>
    if (ScalarNames.lookup (state.scalarNames.filter fun x => x.2 != site) (.lit value)).isSome then
      none
    else some (.lit value)
  | _ => none

private theorem loadLiteral_eq (query : ContextQuery) (state : FlowState) (site : Nat) (word : Expr) :
    loadLiteral state site word = onlyLiteral (ScalarNames.scalar (availableNamesWith query state site) word) := by
  rw [onlyLiteral_scalar]
  cases word <;> simp [loadLiteral,onlyLiteral,lookup_available_literal]

private abbrev LoadChoice :=
  {α : Type} → ContextQuery → FlowState → Nat → Expr → (Expr → α) → α → α

private def chooseNamedLoad : LoadChoice := fun query state site word publish prior =>
  let named := ScalarNames.scalar (availableNamesWith query state site) word
  match named with
  | .lit _ => publish named
  | _ => prior

private def chooseLiteralLoad : LoadChoice := fun _query state site word publish prior =>
  match loadLiteral state site word with
  | some named => publish named
  | none => prior

private theorem chooseLiteralLoad_eq : @chooseLiteralLoad = @chooseNamedLoad := by
  funext α query state site word publish prior
  unfold chooseLiteralLoad chooseNamedLoad
  rw [loadLiteral_eq query]
  cases ScalarNames.scalar (availableNamesWith query state site) word <;> rfl

private def availableNames (state : FlowState) (site : Nat)
    (ranges : CooperativeRange.Table := {}) : ScalarNames.Names :=
  availableNamesWith (contextualIndex ranges) state site

/-- Query one complete word from the newest captured word run. Starts use
    UInt256 arithmetic, but each word occupies its ordinary 32-byte natural
    window. We deliberately do not look through a later write or select:
    doing so would need a separate proof that it cannot cover this query.

    The partial-tail case recognizes `(D+L)-(L&31)` as the last emitted word
    of a rounded run. Its path fact must establish a nonzero remainder; an
    aligned length addresses the word *after* the run and is not admitted.
    Totality is checked on the original expressions before path simplification:
    a candidate must not discard a failed older producer, unsupported scalar,
    or the original whole-word length check. `ByteWordQueryFacts` proves the
    modular address and byte-slice bridges; correctness of this full frontend
    checker, including path facts and simplification, remains a separate task. -/
def wordRunQuery (facts : List Fact) (image : ByteImage.Image) (start size : Expr) :
    Option Value := do
  let index := FactIndex.Index.ofFacts facts
  guard (ByteQuery.scalarTotal start && ByteQuery.scalarTotal size)
  guard (index.simplify size == numeral 32)
  let .imageWrite previous destination true data := image.value | none
  let .saved _ width := data | none
  guard (ByteQuery.total previous && ByteQuery.scalarTotal destination &&
    ByteQuery.scalarTotal width && ByteQuery.wordSized data)
  let destination := index.simplify destination
  let start := index.simplify start
  let width := index.simplify width
  if let some d := constant destination then
    if let some p := constant start then
      if let some n := constant width then
        let offset := (p+UInt256.size-d)%UInt256.size
        guard (n%32 == 0 && n < UInt256.size && offset%32 == 0 && offset+32 ≤ n)
        return .slice data (numeral offset) (numeral 32)
  let .binary 3 summed remainder := start | none
  let length ← match remainder with
    | .binary 0x16 a b =>
      if a == numeral 31 then some b else if b == numeral 31 then some a else none
    | _ => none
  guard (0 < (index.bounds remainder).lo)
  guard (summed == index.simplify (add destination length) ||
    summed == index.simplify (add length destination))
  let upper := (index.bounds length).hi
  guard (upper+31 < UInt256.size && ((upper+31)/32)*32 < UInt256.size)
  let rounded := index.simplify (.binary 2 (.binary 4 (add length (numeral 31)) (numeral 32)) (numeral 32))
  guard (width == rounded)
  return .slice data (index.simplify (.binary 3 width (numeral 32))) (numeral 32)

private def resolveReportWith (query : ContextQuery) (s : FlowState) (p n : Expr)
    (profile : Reading.Profile) :
    Option (Value × Bool) :=
  let carried := ByteLoopRegions.currentHeap s.carriedRegions
  let context := stateIndexWith query s
    ([p,n] ++ (s.heap.segments ++ carried.segments).flatMap (fun segment =>
      segment.start :: segment.size :: segment.value.exprs) ++
      (s.image.map (·.value.exprs)).getD [] ++
      s.returnedWindows.flatMap (fun window => window.start :: window.capacity :: window.lengths))
  let facts := (ResourceFacts.extend profile context s.accesses).facts
  let result := ByteCall.resolve s.returnedWindows facts p n <|>
    s.image.bind (fun image => wordRunQuery facts image p n) <|>
    s.heap.resolveUnder facts p n <|> ByteIndexedRegion.query facts s.heap p n <|>
    carried.resolveUnder facts p n <|> ByteIndexedRegion.query facts carried p n <|>
    s.image.bind (fun image => ByteImage.resolvePruned image p n)
  -- Normalize the recovered value before scalar recovery and def-use analysis.
  -- Merely cleaning printed strings would leave obsolete captures alive and
  -- would not let a later load reuse the simplified byte result.
  result.map fun value =>
    let value := ByteIndexedRegion.consumer value n
    let report := ByteNormalize.normalizeUnderReport facts value
    (report.accepted value,report.stable)

private def FlowState.resolveReport (s : FlowState) (p n : Expr)
    (ranges : CooperativeRange.Table := {}) (profile : Reading.Profile := .unrestricted) :
    Option (Value × Bool) :=
  resolveReportWith (contextualIndex ranges) s p n profile

private def FlowState.capture (s : FlowState) (pc : Nat) (value : Value) : FlowState :=
  {s with saved := ((pc,value) :: s.saved.filter (fun item => item.1 != pc)).take 128}

/-- A repeated dynamic visit rebinds its call-result name. Discard direct
    references to the previous visit before inserting the new result. Frozen
    `saved` arrays have their own binding and retain their old bytes; their
    source equations may no longer be expanded through this redefinition. -/
private def FlowState.retireReturn (s : FlowState) (pc : Nat) : FlowState :=
  {s with
    heap := ⟨s.heap.segments.filter fun segment => !segment.value.sourceSites.contains pc⟩
    carriedRegions := s.carriedRegions.filter fun region => !region.value.sourceSites.contains pc
    image := s.image.filter fun image => !image.value.sourceSites.contains pc
    returnedWindows := s.returnedWindows.filter (·.site != pc)}

private def sampled (line : Line) : Expr := .ref (line.output.getD (.word line.pc))

private def scalarValue (captures : List (Nat × Value)) : Nat → Value → Option Expr :=
  ByteWordDecoder.decode (fun pc => (captures.find? (fun item => item.1 == pc)).map (·.2))

private def sourceKind : UInt8 → Option Source
  | 0x37 => some .calldata
  | 0x39 => some .code
  | 0x3e => some .returndata
  | 0x3c => some .externalCode
  | _ => none

private def accept (value : Option Value) : Option Value :=
  value.filter fun v => v.nodes ≤ 128

/-- These instructions leave this byte-domain step unchanged. Stack wiring
    and branch routing are still performed by the enclosing block transfer;
    this classification does not erase instructions from the executable. -/
private def passiveOpcode (opcode : UInt8) : Bool :=
  (0x80 ≤ opcode && opcode ≤ 0x9f) ||
    [0x00,0x50,0x56,0x57,0x5b,0xfe,0xff].contains opcode

/-- No well-formedness assumption is hidden in the shortcut. An artificial
    output still retires samples, and a pre-existing claim at this PC still
    requests the original metadata update, so both force the full step. -/
private def passiveStep (line : Line) (plan : FlowPlan) : Bool :=
  line.output.isNone && passiveOpcode line.instruction.opcode &&
    !plan.captures.contains line.pc && !plan.consumers.contains line.pc &&
    !plan.loads.contains line.pc && !plan.callResults.contains line.pc &&
    !plan.returnDataSizes.contains line.pc

private def PassiveOpcodeChecks (opcode : UInt8) : Prop :=
  (consumerIndex opcode).isNone = true ∧ memoryAccessOpcode opcode = false ∧
  (sourceKind opcode).isNone = true ∧ (Graph.callOutputIndex? opcode).isNone = true ∧
  (Word.unary opcode).isNone = true ∧ (Word.binary opcode).isNone = true ∧
  opcode ≠ 0x51 ∧ opcode ≠ 0x52 ∧ opcode ≠ 0x53 ∧ opcode ≠ 0x5e ∧
  opcode ≠ 0x54 ∧ opcode ≠ 0x55 ∧ opcode ≠ 0xf0 ∧ opcode ≠ 0xf5 ∧
  opcode ≠ 0x3d ∧ opcode ≠ 0x38 ∧ opcode ≠ 8 ∧ opcode ≠ 9 ∧
  ¬ (0x5f ≤ opcode ∧ opcode ≤ 0x7f)

set_option maxRecDepth 4096 in
/-- Exhaust the finite opcode space against the actual consumers, writers,
    CALL family and scalar definitions used by the reference body. This is
    kernel evaluation of the stated proposition, not a native test oracle. -/
private theorem passiveOpcode_checks (opcode : UInt8) (checked : passiveOpcode opcode = true) :
    PassiveOpcodeChecks opcode := by
  have complete : ∀ number : Fin 256,
      passiveOpcode (UInt8.ofNat number.val) = true →
        PassiveOpcodeChecks (UInt8.ofNat number.val) := by
    unfold PassiveOpcodeChecks
    decide
  have specific := complete ⟨opcode.toNat,UInt8.toNat_lt opcode⟩
  have converted : passiveOpcode opcode = true → PassiveOpcodeChecks opcode := by
    simpa only [UInt8.ofNat_toNat] using specific
  exact converted checked

/-- Both operations receive the exact context already constructed for this
    memory checkpoint, including any profile-specific resource facts. The
    reference selects its ordered list and the production path reuses its index. -/
private structure HeapUpdates where
  erase : Heap → FactIndex.Context → Expr → Expr → Heap
  write : Heap → FactIndex.Context → Expr → Expr → Value → Heap

private def HeapUpdates.reference : HeapUpdates :=
  ⟨fun heap context => heap.eraseUnder context.facts,
   fun heap context => heap.writeUnder context.facts⟩

private def HeapUpdates.indexed : HeapUpdates :=
  ⟨fun heap context => heap.eraseWithIndex context.index,
   fun heap context => heap.writeWithIndex context.index⟩

private theorem HeapUpdates.indexed_eq_reference : HeapUpdates.indexed = HeapUpdates.reference := by
  simp only [HeapUpdates.indexed,HeapUpdates.reference,HeapUpdates.mk.injEq]
  constructor
  · funext heap context position size
    exact Heap.eraseWithIndex_eq heap context.index position size
  · funext heap context position size value
    exact Heap.writeWithIndex_eq heap context.index position size value

/-- The original instruction transfer, retained as one reference body.
    `stepWith_eq` connects the production shortcut to this complete function
    for arbitrary queries, lines, arguments, states and accumulated claims. -/
@[specialize updates] private def stepWithBodyNames (updates : HeapUpdates) (resolveNames : NameResolver) (chooseLoad : LoadChoice) (query : ContextQuery) (source : ByteArray) (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (line : Line) (args : List Expr)
    (state : FlowState) (plan : FlowPlan) : FlowState × FlowPlan × Expr := Id.run do
  let op := line.instruction.opcode
  let context := stateIndexWith query state
    (args ++ state.heap.segments.flatMap fun segment => [segment.start,segment.size])
  -- Resource bounds belong to this reached memory checkpoint. Pure scalar
  -- operations keep their independent range context, and the current store
  -- is added only to the outgoing state at the end of this transfer.
  let context := if memoryAccessOpcode op then
    ResourceFacts.extend profile context state.accesses else context
  let facts := context.facts
  let get (k : Nat) := context.index.simplify (args[k]?.getD (.ref (.entry line.pc k)))
  -- A capture is defined at this physical operation using its actual SSA
  -- operands. Path-local simplifications are analysis facts; they must not
  -- turn a shared capture into a definition valid on only one incoming arm.
  let actual (k : Nat) := Expr.ref (line.inputs[k]?.getD (.entry line.pc k))
  let a := get 0
  let b := get 1
  let c := get 2
  -- A physical PC may be sampled again. Retire observations depending on
  -- its old result before exposing this checkpoint to later consumers.
  let accesses := if line.output.isSome then CompletedStore.retire line.pc state.accesses
    else state.accesses
  let returnedWindows := if line.output.isSome then ByteCall.retire state.returnedWindows line.pc
    else state.returnedWindows
  let mut s := {state with accesses,returnedWindows}
  let mut p := plan
  let mut result := sampled line
  if let some idx := consumerIndex op then
    let resolution := resolveReportWith query s (get idx) (get (idx+1)) profile
    p := {p with normalizationLimited := p.normalizationLimited || resolution.any (!·.2)}
    if let some value := accept (resolution.map (·.1)) then
      p := {p with consumers := p.consumers.insert line.pc value}
  if op == 0x51 then
    let resolution := resolveReportWith query s a (numeral 32) profile
    p := {p with normalizationLimited := p.normalizationLimited || resolution.any (!·.2)}
    if let some value := accept (resolution.map (·.1)) then
      p := {p with loads := p.loads.insert line.pc value}
      if let some e := scalarValue s.saved 8 value then
        result := context.index.simplify e
        if result != sampled line && !(result matches .lit _) then
          s := {s with readNames := ByteCoordinates.remember s.readNames line.pc result}
        -- Publish the identity already used by byte propagation, so reading
        -- consumers do not recreate a live MLOAD -> memN -> be32 alias chain.
        -- Only a literal is exported globally here. Reference aliases need
        -- the reading projector's consumer/lifetime check; source-PC sample
        -- availability alone does not identify every later dynamic visit.
        p := chooseLoad query state line.pc result (fun named =>
          {p with scalarAliases := p.scalarAliases.insert line.pc named}) p
      else
        -- The bytes may already be exact while decoding their word needs a
        -- real scalar result (for example a short CALL prefix or an overlay).
        -- Keep this load's original byte expression, but let continuations
        -- reuse its sampled word. Otherwise two unchanged reads acquire
        -- unrelated scalars and a length guard cannot constrain the latter.
        s := {s with heap := ByteObservedWord.remember s.heap a (sampled line)}
    else
      -- A successful raw read itself observes all 32 bytes, including EVM
      -- zero padding. Record its actual scalar sample only after querying
      -- the old heap: the producer must remain a physical MLOAD, while later
      -- reads can reuse this immutable observation until a write or sample
      -- rebinding invalidates it. This is a read, so overlapping known
      -- regions remain valid and must not be erased as if it were a store.
      s := {s with heap := ByteObservedWord.remember s.heap a (sampled line)}
  else if op == 0x52 || op == 0x53 then
    let size := numeral (if op == 0x52 then 32 else 1)
    let value := if op == 0x52 then Value.word b else .byte b
    let capture := if op == 0x52 then Value.word (actual 1) else .byte (actual 1)
    p := {p with captures := p.captures.insert line.pc capture, writes := p.writes.insert line.pc}
    s := s.capture line.pc value
    let regionContext := stateIndexWith query s
      (args ++ (s.heap.segments ++ (ByteLoopRegions.currentHeap s.carriedRegions).segments).flatMap
        (fun segment => [segment.start,segment.size]))
    let regionFacts := (ResourceFacts.extend profile regionContext s.accesses).facts
    s := {s with
      heap := BytePreservedRegions.writeObserved s.reads s.heap
        (ByteIndexedRegion.write regionFacts s.heap
          (updates.write s.heap context a size (.saved line.pc size)) a size (.saved line.pc size))
        a (.saved line.pc size)
      carriedRegions := ByteLoopRegions.write regionFacts s.carriedRegions a size (.saved line.pc size)
      cells := if op == 0x52 then ByteCellInvariant.writeWord regionFacts s.cells a b
        else ByteCellInvariant.erase regionFacts s.cells a size
      returnedWindows := ByteCall.erase s.returnedWindows facts a size
      image := s.image.bind (fun image => ByteImage.write image a size (.saved line.pc size))}
  else if let some kind := sourceKind op then
    let offset := if op == 0x3c then c else b
    let size := if op == 0x3c then get 3 else c
    let dst := if op == 0x3c then b else a
    let site := if kind == .returndata then s.returnData.getD line.pc else line.pc
    let value := Value.source kind site offset size
    -- The public capture belongs to this actual copy checkpoint, including
    -- when different call contexts reach one shared helper. Internally the
    -- latest completed call remains a useful immutable source equation.
    -- `Value.returndata_copy_snapshot` states the byte/operand agreement
    -- needed to relate those two names without weakening the bounds check.
    let capture := Value.source kind line.pc (actual (if op == 0x3c then 2 else 1))
      (actual (if op == 0x3c then 3 else 2))
    p := {p with captures := p.captures.insert line.pc capture, writes := p.writes.insert line.pc}
    s := s.capture line.pc value
    s := {s with
      heap := BytePreservedRegions.write s.heap
        (updates.write s.heap context dst size (.saved line.pc size)) dst (.saved line.pc size)
      carriedRegions := ByteLoopRegions.write facts s.carriedRegions dst size (.saved line.pc size)
      cells := ByteCellInvariant.erase facts s.cells dst size
      returnedWindows := ByteCall.erase s.returnedWindows facts dst size
      image := s.image.bind (fun image => ByteImage.write image dst size (.saved line.pc size))}
  else if op == 0x5e then
    -- Read the entire MCOPY input before replacing any destination bytes.
    let resolution := resolveReportWith query s b c profile
    p := {p with normalizationLimited := p.normalizationLimited || resolution.any (!·.2)}
    let copied := accept (resolution.map (·.1))
    let oldImage := s.image
    let oldRegions := s.carriedRegions
    let oldHeap := s.heap
    s := {s with
      heap := updates.erase s.heap context a c
      cells := ByteCellInvariant.erase facts s.cells a c
      image := none
      carriedRegions := []
      returnedWindows := ByteCall.erase s.returnedWindows facts a c}
    if let some value := copied then
      p := {p with captures := p.captures.insert line.pc value, writes := p.writes.insert line.pc}
      s := s.capture line.pc value
      s := {s with
        heap := BytePreservedRegions.write oldHeap
          (updates.write s.heap context a c (.saved line.pc c)) a (.saved line.pc c)
        carriedRegions := ByteLoopRegions.write facts oldRegions a c (.saved line.pc c)
        image := oldImage.bind (fun image => ByteImage.write image a c (.saved line.pc c))}
  else if op == 0x54 then
    if let some (_,v) := s.storage.find? (fun (key,_) => key == a) then
      result := v
      -- Publish only identities with an explicit earlier sample (or a
      -- literal). Arbitrary expressions and loop-entry parameters remain
      -- internal facts; they do not establish a reading-scope definition.
      match v with
      | .ref (.word producer) =>
        if producer < line.pc then
          p := {p with scalarAliases := p.scalarAliases.insert line.pc v}
      | .lit _ => p := {p with scalarAliases := p.scalarAliases.insert line.pc v}
      | _ => pure ()
    else s := {s with storage := ((a,result) :: s.storage).take 32}
  else if op == 0x55 then
    let kept := s.storage.filter fun (key,_) =>
      match constant key,constant a with
      | some x,some y => x != y
      | _,_ => false
    s := {s with storage := ((a,b) :: kept).take 32}
  else if let some idx := Graph.callOutputIndex? op then
    let width := get (idx+1)
    -- Input resolution above uses the entire pre-call memory, including when
    -- input and output overlap. Only now bind the post-call return buffer.
    p := {p with callResults := p.callResults.insert line.pc {
      outputOffset := actual idx,outputCapacity := actual (idx+1)}}
    s := s.retireReturn line.pc
    let surviving := ByteCall.erase s.returnedWindows facts (get idx) width
    s := {s with
      heap := BytePreservedRegions.returned s.heap
        (updates.erase s.heap context (get idx) width) line.pc (get idx) width
      carriedRegions := ByteLoopRegions.returned s.carriedRegions line.pc (get idx) width
      cells := ByteCellInvariant.erase facts s.cells (get idx) width
      image := s.image.bind (fun image => ByteImage.returned image line.pc (get idx) width)
      returnData := some line.pc
      returnedWindows := if width == numeral 0 then surviving else
        (⟨line.pc,get idx,width,[]⟩ :: surviving).take 32
      storage := if op == 0xfa then s.storage else []}
  else if op == 0xf0 || op == 0xf5 then
    s := {s with storage := [],returnData := none}
  else if op == 0x3d then
    if let some site := s.returnData then
      p := {p with returnDataSizes := p.returnDataSizes.insert line.pc site}
      s := {s with returnedWindows := ByteCall.observeLength s.returnedWindows site (sampled line)}
  else if op == 0x38 then
    result := numeral source.size
  else if 0x5f ≤ op && op ≤ 0x7f then
    result := numeral line.instruction.pushedValue
  else if let some value := scalar op args then
    result := boundedExpr result (context.index.simplify value)
    if namingShape result && 5 ≤ exprNodes 24 result then
      -- The ordinary scalar projection is built in physical source order,
      -- unlike byte consumers. Keep its alias rule limited to earlier PCs;
      -- the byte-name relation below supports backward helper calls too.
      if let some producer := ScalarNames.lookup
          ((resolveNames state line.pc).filter fun (_,pc) => pc < line.pc) result then
        -- Keep the expanded abstract result. Replacing it in state.stack or
        -- the heap would hide arithmetic bounds from later byte queries.
        p := {p with scalarAliases := p.scalarAliases.insert line.pc (.ref (.word producer))}
      else
        s := {s with scalarNames := ((result,line.pc) :: s.scalarNames).take 32}
  -- Only this completed read can bind these current-cell predicates to its
  -- actual output. Its own pre-instruction query never sees the new facts.
  let learned := if op == 0x51 then ByteCellInvariant.readFacts state.cells a result else []
  if !learned.isEmpty then
    s := {s with provenFacts := (learned ++ s.provenFacts.filter (!learned.contains ·)).take 128}
  if memoryAccessOpcode op then
    p := {p with
      accessArgs := p.accessArgs.insert line.pc
        ((List.range args.length).map fun k => some (get k))}
  if memoryAccessOpcode op || p.captures.contains line.pc ||
      p.consumers.contains line.pc || p.loads.contains line.pc ||
      p.callResults.contains line.pc || p.returnDataSizes.contains line.pc then
    p := {p with
      scalarNames := p.scalarNames.insert line.pc (resolveNames state line.pc)
      commonFacts := p.commonFacts.insert line.pc facts
      availableReads := p.availableReads.insert line.pc state.reads
      availableSamples := p.availableSamples.insert line.pc state.samples
      availableCaptures := p.availableCaptures.insert line.pc (state.saved.map Prod.fst)
      availableRegions := p.availableRegions.insert line.pc state.boundRegions
      availableAccesses := p.availableAccesses.insert line.pc accesses
      availablePaths := p.availablePaths.insert line.pc [{
        conditions := state.guards.map fun guard => (guard.condition,guard.taken)
        captures := state.saved.map Prod.fst
        reads := state.reads
        samples := state.samples
        regions := state.boundRegions}]}
  -- The current query cannot use its own successful access: an exceptional
  -- instruction has no continuation. Only outgoing states receive this fact.
  if op == 0x52 then
    -- Keep the actual SSA operand as well as its path-refined spelling. The
    -- same dynamic store can have different refined addresses in incoming
    -- length cases; its SSA operand still survives their common intersection.
    let raw : CompletedStore := ⟨line.pc,actual 0⟩
    let refined : CompletedStore := ⟨line.pc,a⟩
    let fresh := if raw == refined then [raw] else [raw,refined]
    s := {s with accesses := (fresh ++ s.accesses.filter (!fresh.contains ·)).take 64}
  if line.output.isSome then
    let bound := ((context.index.append learned).append (CooperativeRange.facts ranges result)).bounds result
    p := {p with scalarBounds := p.scalarBounds.insert line.pc bound}
    s := {s with samples := (line.pc :: s.samples.filter (· != line.pc)).take 256}
  if op == 0x51 then
    s := {s with reads := (line.pc :: s.reads.filter (· != line.pc)).take 128}
  return (s,p,result)

private abbrev stepWithBody (query : ContextQuery) :=
  stepWithBodyNames .reference (availableNamesWith query) chooseNamedLoad query

private theorem passiveScalar_none (opcode : UInt8) (args : List Expr)
    (unary : (Word.unary opcode).isNone = true)
    (binary : (Word.binary opcode).isNone = true)
    (notAddMod : opcode ≠ 8) (notMulMod : opcode ≠ 9) : scalar opcode args = none := by
  have unary : Word.unary opcode = none := Option.isNone_iff_eq_none.mp unary
  have binary : Word.binary opcode = none := Option.isNone_iff_eq_none.mp binary
  match args with
  | [] => rfl
  | [_] => simp [scalar,unary,guard,failure]
  | [_,_] => simp [scalar,binary,guard,failure]
  | [_,_,_] => simp [scalar,notAddMod,notMulMod,guard,failure]
  | _::_::_::_::_ => rfl

private theorem stepWithBody_passive (query : ContextQuery) (source : ByteArray)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (line : Line) (args : List Expr) (state : FlowState) (plan : FlowPlan)
    (checked : passiveStep line plan = true) :
    stepWithBody query source ranges profile line args state plan = (state,plan,sampled line) := by
  simp only [passiveStep,Bool.and_eq_true,Bool.not_eq_true'] at checked
  obtain ⟨⟨⟨⟨⟨⟨output,opcode⟩,captures⟩,consumers⟩,loads⟩,calls⟩,sizes⟩ := checked
  have output : line.output = none := Option.isNone_iff_eq_none.mp output
  obtain ⟨consumer,memory,sourceUnknown,callOutput,unary,binary,
    noLoad,noStore,noByte,noCopy,noSload,noSstore,noCreate,noCreate2,
    noReturnSize,noCodeSize,noAddMod,noMulMod,noPush⟩ := passiveOpcode_checks _ opcode
  have consumer : consumerIndex line.instruction.opcode = none := Option.isNone_iff_eq_none.mp consumer
  have sourceNone : sourceKind line.instruction.opcode = none := Option.isNone_iff_eq_none.mp sourceUnknown
  have callOutput : Graph.callOutputIndex? line.instruction.opcode = none := Option.isNone_iff_eq_none.mp callOutput
  have scalarNone := passiveScalar_none line.instruction.opcode args unary binary noAddMod noMulMod
  simp [stepWithBody,stepWithBodyNames,consumer,memory,sourceNone,callOutput,noLoad,noStore,noByte,noCopy,
    noSload,noSstore,noCreate,noCreate2,noReturnSize,noCodeSize,noPush,scalarNone,
    output,captures,consumers,loads,calls,sizes]

private def stepWithNames (resolveNames : NameResolver) (chooseLoad : LoadChoice) (query : ContextQuery) (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (line : Line) (args : List Expr)
    (state : FlowState) (plan : FlowPlan) : FlowState × FlowPlan × Expr :=
  if passiveStep line plan then (state,plan,sampled line)
  else stepWithBodyNames .indexed resolveNames chooseLoad query source ranges profile line args state plan

private abbrev stepWith (query : ContextQuery) :=
  stepWithNames (availableNamesWith query) chooseNamedLoad query

private theorem stepWith_eq (query : ContextQuery) (source : ByteArray)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (line : Line) (args : List Expr) (state : FlowState) (plan : FlowPlan) :
    stepWith query source ranges profile line args state plan =
      stepWithBody query source ranges profile line args state plan := by
  by_cases checked : passiveStep line plan = true
  · rw [stepWith,stepWithNames,ite_eq_left checked,stepWithBody_passive query source ranges profile line args state plan checked]
  · simp [stepWith,stepWithNames,checked,HeapUpdates.indexed_eq_reference]

/-- Fields inspected by the step or updated alongside the state transition. Keeping
    these exact also preserves the metadata trigger for arbitrary repeated source PCs. -/
private structure StepClaims where
  consumers : Std.HashMap Nat Value
  loads : Std.HashMap Nat Value
  captures : Std.HashMap Nat Value
  callResults : Std.HashMap Nat CallResultPlan
  returnDataSizes : Std.HashMap Nat Nat
  scalarAliases : Std.HashMap Nat Expr
  writes : Std.HashSet Nat
  loops : Std.HashMap Nat MemoryByteLoops.Summary
  normalizationLimited : Bool

@[inline] private def StepClaims.read (p : FlowPlan) : StepClaims :=
  ⟨p.consumers,p.loads,p.captures,p.callResults,p.returnDataSizes,p.scalarAliases,
   p.writes,p.loops,p.normalizationLimited⟩

@[inline] private def StepClaims.install (c : StepClaims) (p : FlowPlan) : FlowPlan :=
  {p with
    consumers := c.consumers, loads := c.loads, captures := c.captures,
    callResults := c.callResults, returnDataSizes := c.returnDataSizes,
    scalarAliases := c.scalarAliases, writes := c.writes, loops := c.loops,
    normalizationLimited := c.normalizationLimited}

@[inline] private def FlowPlan.transferCore (p : FlowPlan) : FlowPlan :=
  (StepClaims.read p).install {}

/-- Propagation carries the same heap, sampled word, and source-bound claims as the full
    step. Operand, bound, naming and availability publication never feeds this state
    transition. The projection theorem below checks the unchanged full instruction body. -/
@[specialize updates] private def stepCoreBodyNames (updates : HeapUpdates) (resolveNames : NameResolver) (chooseLoad : LoadChoice) (query : ContextQuery) (source : ByteArray)
    (profile : Reading.Profile) (line : Line)
    (args : List Expr) (state : FlowState) (plan : StepClaims) : FlowState × StepClaims × Expr := Id.run do
  let op := line.instruction.opcode
  let context := stateIndexWith query state
    (args ++ state.heap.segments.flatMap fun segment => [segment.start,segment.size])
  -- Resource bounds belong to this reached memory checkpoint. Pure scalar
  -- operations keep their independent range context, and the current store
  -- is added only to the outgoing state at the end of this transfer.
  let context := if memoryAccessOpcode op then
    ResourceFacts.extend profile context state.accesses else context
  let facts := context.facts
  let get (k : Nat) := context.index.simplify (args[k]?.getD (.ref (.entry line.pc k)))
  -- A capture is defined at this physical operation using its actual SSA
  -- operands. Path-local simplifications are analysis facts; they must not
  -- turn a shared capture into a definition valid on only one incoming arm.
  let actual (k : Nat) := Expr.ref (line.inputs[k]?.getD (.entry line.pc k))
  let a := get 0
  let b := get 1
  let c := get 2
  -- A physical PC may be sampled again. Retire observations depending on
  -- its old result before exposing this checkpoint to later consumers.
  let accesses := if line.output.isSome then CompletedStore.retire line.pc state.accesses
    else state.accesses
  let returnedWindows := if line.output.isSome then ByteCall.retire state.returnedWindows line.pc
    else state.returnedWindows
  let mut s := {state with accesses,returnedWindows}
  let mut p := plan
  let mut result := sampled line
  if let some idx := consumerIndex op then
    let resolution := resolveReportWith query s (get idx) (get (idx+1)) profile
    p := {p with normalizationLimited := p.normalizationLimited || resolution.any (!·.2)}
    if let some value := accept (resolution.map (·.1)) then
      p := {p with consumers := p.consumers.insert line.pc value}
  if op == 0x51 then
    let resolution := resolveReportWith query s a (numeral 32) profile
    p := {p with normalizationLimited := p.normalizationLimited || resolution.any (!·.2)}
    if let some value := accept (resolution.map (·.1)) then
      p := {p with loads := p.loads.insert line.pc value}
      if let some e := scalarValue s.saved 8 value then
        result := context.index.simplify e
        if result != sampled line && !(result matches .lit _) then
          s := {s with readNames := ByteCoordinates.remember s.readNames line.pc result}
        -- Publish the identity already used by byte propagation, so reading
        -- consumers do not recreate a live MLOAD -> memN -> be32 alias chain.
        -- Only a literal is exported globally here. Reference aliases need
        -- the reading projector's consumer/lifetime check; source-PC sample
        -- availability alone does not identify every later dynamic visit.
        p := chooseLoad query state line.pc result (fun named =>
          {p with scalarAliases := p.scalarAliases.insert line.pc named}) p
      else
        -- The bytes may already be exact while decoding their word needs a
        -- real scalar result (for example a short CALL prefix or an overlay).
        -- Keep this load's original byte expression, but let continuations
        -- reuse its sampled word. Otherwise two unchanged reads acquire
        -- unrelated scalars and a length guard cannot constrain the latter.
        s := {s with heap := ByteObservedWord.remember s.heap a (sampled line)}
    else
      -- A successful raw read itself observes all 32 bytes, including EVM
      -- zero padding. Record its actual scalar sample only after querying
      -- the old heap: the producer must remain a physical MLOAD, while later
      -- reads can reuse this immutable observation until a write or sample
      -- rebinding invalidates it. This is a read, so overlapping known
      -- regions remain valid and must not be erased as if it were a store.
      s := {s with heap := ByteObservedWord.remember s.heap a (sampled line)}
  else if op == 0x52 || op == 0x53 then
    let size := numeral (if op == 0x52 then 32 else 1)
    let value := if op == 0x52 then Value.word b else .byte b
    let capture := if op == 0x52 then Value.word (actual 1) else .byte (actual 1)
    p := {p with captures := p.captures.insert line.pc capture, writes := p.writes.insert line.pc}
    s := s.capture line.pc value
    let regionContext := stateIndexWith query s
      (args ++ (s.heap.segments ++ (ByteLoopRegions.currentHeap s.carriedRegions).segments).flatMap
        (fun segment => [segment.start,segment.size]))
    let regionFacts := (ResourceFacts.extend profile regionContext s.accesses).facts
    s := {s with
      heap := BytePreservedRegions.writeObserved s.reads s.heap
        (ByteIndexedRegion.write regionFacts s.heap
          (updates.write s.heap context a size (.saved line.pc size)) a size (.saved line.pc size))
        a (.saved line.pc size)
      carriedRegions := ByteLoopRegions.write regionFacts s.carriedRegions a size (.saved line.pc size)
      cells := if op == 0x52 then ByteCellInvariant.writeWord regionFacts s.cells a b
        else ByteCellInvariant.erase regionFacts s.cells a size
      returnedWindows := ByteCall.erase s.returnedWindows facts a size
      image := s.image.bind (fun image => ByteImage.write image a size (.saved line.pc size))}
  else if let some kind := sourceKind op then
    let offset := if op == 0x3c then c else b
    let size := if op == 0x3c then get 3 else c
    let dst := if op == 0x3c then b else a
    let site := if kind == .returndata then s.returnData.getD line.pc else line.pc
    let value := Value.source kind site offset size
    -- The public capture belongs to this actual copy checkpoint, including
    -- when different call contexts reach one shared helper. Internally the
    -- latest completed call remains a useful immutable source equation.
    -- `Value.returndata_copy_snapshot` states the byte/operand agreement
    -- needed to relate those two names without weakening the bounds check.
    let capture := Value.source kind line.pc (actual (if op == 0x3c then 2 else 1))
      (actual (if op == 0x3c then 3 else 2))
    p := {p with captures := p.captures.insert line.pc capture, writes := p.writes.insert line.pc}
    s := s.capture line.pc value
    s := {s with
      heap := BytePreservedRegions.write s.heap
        (updates.write s.heap context dst size (.saved line.pc size)) dst (.saved line.pc size)
      carriedRegions := ByteLoopRegions.write facts s.carriedRegions dst size (.saved line.pc size)
      cells := ByteCellInvariant.erase facts s.cells dst size
      returnedWindows := ByteCall.erase s.returnedWindows facts dst size
      image := s.image.bind (fun image => ByteImage.write image dst size (.saved line.pc size))}
  else if op == 0x5e then
    -- Read the entire MCOPY input before replacing any destination bytes.
    let resolution := resolveReportWith query s b c profile
    p := {p with normalizationLimited := p.normalizationLimited || resolution.any (!·.2)}
    let copied := accept (resolution.map (·.1))
    let oldImage := s.image
    let oldRegions := s.carriedRegions
    let oldHeap := s.heap
    s := {s with
      heap := updates.erase s.heap context a c
      cells := ByteCellInvariant.erase facts s.cells a c
      image := none
      carriedRegions := []
      returnedWindows := ByteCall.erase s.returnedWindows facts a c}
    if let some value := copied then
      p := {p with captures := p.captures.insert line.pc value, writes := p.writes.insert line.pc}
      s := s.capture line.pc value
      s := {s with
        heap := BytePreservedRegions.write oldHeap
          (updates.write s.heap context a c (.saved line.pc c)) a (.saved line.pc c)
        carriedRegions := ByteLoopRegions.write facts oldRegions a c (.saved line.pc c)
        image := oldImage.bind (fun image => ByteImage.write image a c (.saved line.pc c))}
  else if op == 0x54 then
    if let some (_,v) := s.storage.find? (fun (key,_) => key == a) then
      result := v
      -- Publish only identities with an explicit earlier sample (or a
      -- literal). Arbitrary expressions and loop-entry parameters remain
      -- internal facts; they do not establish a reading-scope definition.
      match v with
      | .ref (.word producer) =>
        if producer < line.pc then
          p := {p with scalarAliases := p.scalarAliases.insert line.pc v}
      | .lit _ => p := {p with scalarAliases := p.scalarAliases.insert line.pc v}
      | _ => pure ()
    else s := {s with storage := ((a,result) :: s.storage).take 32}
  else if op == 0x55 then
    let kept := s.storage.filter fun (key,_) =>
      match constant key,constant a with
      | some x,some y => x != y
      | _,_ => false
    s := {s with storage := ((a,b) :: kept).take 32}
  else if let some idx := Graph.callOutputIndex? op then
    let width := get (idx+1)
    -- Input resolution above uses the entire pre-call memory, including when
    -- input and output overlap. Only now bind the post-call return buffer.
    p := {p with callResults := p.callResults.insert line.pc {
      outputOffset := actual idx,outputCapacity := actual (idx+1)}}
    s := s.retireReturn line.pc
    let surviving := ByteCall.erase s.returnedWindows facts (get idx) width
    s := {s with
      heap := BytePreservedRegions.returned s.heap
        (updates.erase s.heap context (get idx) width) line.pc (get idx) width
      carriedRegions := ByteLoopRegions.returned s.carriedRegions line.pc (get idx) width
      cells := ByteCellInvariant.erase facts s.cells (get idx) width
      image := s.image.bind (fun image => ByteImage.returned image line.pc (get idx) width)
      returnData := some line.pc
      returnedWindows := if width == numeral 0 then surviving else
        (⟨line.pc,get idx,width,[]⟩ :: surviving).take 32
      storage := if op == 0xfa then s.storage else []}
  else if op == 0xf0 || op == 0xf5 then
    s := {s with storage := [],returnData := none}
  else if op == 0x3d then
    if let some site := s.returnData then
      p := {p with returnDataSizes := p.returnDataSizes.insert line.pc site}
      s := {s with returnedWindows := ByteCall.observeLength s.returnedWindows site (sampled line)}
  else if op == 0x38 then
    result := numeral source.size
  else if 0x5f ≤ op && op ≤ 0x7f then
    result := numeral line.instruction.pushedValue
  else if let some value := scalar op args then
    result := boundedExpr result (context.index.simplify value)
    if namingShape result && 5 ≤ exprNodes 24 result then
      -- The ordinary scalar projection is built in physical source order,
      -- unlike byte consumers. Keep its alias rule limited to earlier PCs;
      -- the byte-name relation below supports backward helper calls too.
      if let some producer := ScalarNames.lookup
          ((resolveNames state line.pc).filter fun (_,pc) => pc < line.pc) result then
        -- Keep the expanded abstract result. Replacing it in state.stack or
        -- the heap would hide arithmetic bounds from later byte queries.
        p := {p with scalarAliases := p.scalarAliases.insert line.pc (.ref (.word producer))}
      else
        s := {s with scalarNames := ((result,line.pc) :: s.scalarNames).take 32}
  -- Only this completed read can bind these current-cell predicates to its
  -- actual output. Its own pre-instruction query never sees the new facts.
  let learned := if op == 0x51 then ByteCellInvariant.readFacts state.cells a result else []
  if !learned.isEmpty then
    s := {s with provenFacts := (learned ++ s.provenFacts.filter (!learned.contains ·)).take 128}
  -- The current query cannot use its own successful access: an exceptional
  -- instruction has no continuation. Only outgoing states receive this fact.
  if op == 0x52 then
    -- Keep the actual SSA operand as well as its path-refined spelling. The
    -- same dynamic store can have different refined addresses in incoming
    -- length cases; its SSA operand still survives their common intersection.
    let raw : CompletedStore := ⟨line.pc,actual 0⟩
    let refined : CompletedStore := ⟨line.pc,a⟩
    let fresh := if raw == refined then [raw] else [raw,refined]
    s := {s with accesses := (fresh ++ s.accesses.filter (!fresh.contains ·)).take 64}
  if line.output.isSome then
    s := {s with samples := (line.pc :: s.samples.filter (· != line.pc)).take 256}
  if op == 0x51 then
    s := {s with reads := (line.pc :: s.reads.filter (· != line.pc)).take 128}
  return (s,p,result)

private abbrev stepCoreBody (query : ContextQuery) :=
  stepCoreBodyNames .reference (availableNamesWith query) chooseNamedLoad query

/-- The remaining opcodes have only the scalar/PUSH cases in the transfer. Classify
    using the actual byte consumer, source, access, and call predicates so a future
    opcode change invalidates this proof instead of silently skipping a new effect. -/
private def specialStepOpcodes : List UInt8 :=
  [0x20,0xf3,0xfd,0xa0,0xa1,0xa2,0xa3,0xa4,0xf1,0xf2,0xf4,0xfa,0xf0,0xf5,
   0x37,0x39,0x3e,0x3c,0x5e,0x51,0x52,0x53,0x59,0x54,0x55,0x3d,0x38]

private def PlainStepOpcode (op : UInt8) : Prop :=
  consumerIndex op = none ∧ memoryAccessOpcode op = false ∧ sourceKind op = none ∧
  Graph.callOutputIndex? op = none ∧ op ≠ 0x51 ∧ op ≠ 0x52 ∧ op ≠ 0x53 ∧
  op ≠ 0x5e ∧ op ≠ 0x54 ∧ op ≠ 0x55 ∧ op ≠ 0xf0 ∧ op ≠ 0xf5 ∧ op ≠ 0x3d ∧ op ≠ 0x38

set_option maxRecDepth 8192 in
private theorem plainStepOpcode (op : UInt8) (ordinary : op ∉ specialStepOpcodes) :
    PlainStepOpcode op := by
  have all : ∀ n : Fin 256, UInt8.ofNat n.val ∉ specialStepOpcodes →
      PlainStepOpcode (UInt8.ofNat n.val) := by
    unfold specialStepOpcodes PlainStepOpcode
    decide
  have specific := all ⟨op.toNat,UInt8.toNat_lt op⟩
  exact (by simpa only [UInt8.ofNat_toNat] using specific : op ∉ specialStepOpcodes → PlainStepOpcode op) ordinary

/-- This is the only optional instruction table needed to validate an empty-region
    baseline. Every new capture, load, consumer or call binding is already a memory
    access. RETURNDATASIZE can add a size binding separately. Checking the prior
    domains as well preserves metadata published on repeated source PCs. -/
private def StepClaims.updateNamesWith (claims : StepClaims) (resolveNames : NameResolver)
    (state : FlowState) (line : Line) (names : Std.HashMap Nat ScalarNames.Names) :
    Std.HashMap Nat ScalarNames.Names :=
  if memoryAccessOpcode line.instruction.opcode || claims.captures.contains line.pc ||
      claims.consumers.contains line.pc || claims.loads.contains line.pc ||
      claims.callResults.contains line.pc || claims.returnDataSizes.contains line.pc ||
      (line.instruction.opcode == 0x3d && state.returnData.isSome) then
    names.insert line.pc (resolveNames state line.pc)
  else names

private abbrev StepClaims.updateNames (claims : StepClaims) (query : ContextQuery) :=
  claims.updateNamesWith (availableNamesWith query)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 9000000 in
/-- Compare directly to the pre-staging instruction body, with arbitrary prior claims,
    block-local PC reuse, malformed operands and optional outputs. Both sides retain
    the same returned word in addition to the state and propagation claims. -/
private theorem stepCoreBody_validation_eq (query : ContextQuery) (source : ByteArray)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (line : Line) (args : List Expr) (state : FlowState) (plan : FlowPlan) :
    (let (next,claims,word) := stepCoreBody query source profile line args state (.read plan)
     (next,claims,(StepClaims.read plan).updateNames query state line plan.scalarNames,word)) =
      let (next,claims,word) := stepWithBody query source ranges profile line args state plan
      (next,StepClaims.read claims,claims.scalarNames,word) := by
  rcases line with ⟨pc,⟨code,immediate⟩,inputs,output⟩
  by_cases special : code ∈ specialStepOpcodes
  · simp only [specialStepOpcodes,List.mem_cons,List.not_mem_nil,or_false] at special
    rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      cases output <;>
        simp [stepCoreBody,stepCoreBodyNames,stepWithBody,stepWithBodyNames,StepClaims.read,
          StepClaims.updateNames,StepClaims.updateNamesWith,chooseNamedLoad,consumerIndex,memoryAccessOpcode,
          copyOpcode,sourceKind,Graph.callOutputIndex?] <;>
        repeat' first | rfl | (split <;> try simp_all)
    all_goals cases returned : state.returnData <;> simp_all
  · obtain ⟨consumer,memory,sourceNone,noCall,noLoad,noStore,noByte,noCopy,noSload,
      noSstore,noCreate,noCreate2,noReturnSize,noCodeSize⟩ := plainStepOpcode code special
    cases output <;>
      simp [stepCoreBody,stepCoreBodyNames,stepWithBody,stepWithBodyNames,StepClaims.read,
          StepClaims.updateNames,StepClaims.updateNamesWith,chooseNamedLoad,consumer,memory,sourceNone,noCall,
        noLoad,noStore,noByte,noCopy,noSload,noSstore,noCreate,noCreate2,noReturnSize,noCodeSize] <;>
      repeat' first | rfl | (split <;> try simp_all)
    all_goals
      rw [memory]
      generalize named : boundedExpr _ _ = word
      by_cases shape : namingShape word = true ∧ 5 ≤ exprNodes 24 word <;>
        simp only [shape,↓reduceIte,pure,Bind.bind] <;>
        repeat' first | rfl | (split <;> try simp_all only)
    all_goals
      simp_all [Id.run]
      repeat' first | rfl | constructor | (split <;> try simp_all)

private theorem stepCoreBody_eq (query : ContextQuery) (source : ByteArray)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (line : Line) (args : List Expr) (state : FlowState) (plan : FlowPlan) :
    stepCoreBody query source profile line args state (StepClaims.read plan) =
      let (next,claims,word) := stepWithBody query source ranges profile line args state plan
      (next,StepClaims.read claims,word) := by
  have same := stepCoreBody_validation_eq query source ranges profile line args state plan
  generalize stepCoreBody query source profile line args state (.read plan) = core at *
  generalize stepWithBody query source ranges profile line args state plan = full at *
  rcases core with ⟨state,claims,word⟩
  rcases full with ⟨other,all,value⟩
  exact congrArg (fun (r : FlowState × StepClaims × Std.HashMap Nat ScalarNames.Names × Expr) =>
    (r.1,r.2.1,r.2.2.2)) same

/-- PUSH has a literal word independent of the range query. Even an artificial output
    must perform both dynamic-name retirements and replace its sampled-PC entry. -/
@[inline] private def pushCore (line : Line) (state : FlowState) (claims : StepClaims) :
    FlowState × StepClaims × Expr :=
  let next := if line.output.isSome then
    {state with
      accesses := CompletedStore.retire line.pc state.accesses
      returnedWindows := ByteCall.retire state.returnedWindows line.pc
      samples := (line.pc :: state.samples.filter (· != line.pc)).take 256}
    else state
  (next,claims,numeral line.instruction.pushedValue)

set_option maxRecDepth 8192 in
private theorem pushIsPlain (code : UInt8) (push : 0x5f ≤ code ∧ code ≤ 0x7f) :
    PlainStepOpcode code := by
  apply plainStepOpcode
  have checked : ∀ n : Fin 256, 0x5f ≤ UInt8.ofNat n.val ∧ UInt8.ofNat n.val ≤ 0x7f →
      UInt8.ofNat n.val ∉ specialStepOpcodes := by
    unfold specialStepOpcodes
    decide
  have one := checked ⟨code.toNat,UInt8.toNat_lt code⟩
  exact (by simpa only [UInt8.ofNat_toNat] using one :
    0x5f ≤ code ∧ code ≤ 0x7f → code ∉ specialStepOpcodes) push

private theorem pushCore_eq (query : ContextQuery) (source : ByteArray)
    (profile : Reading.Profile) (line : Line) (args : List Expr)
    (state : FlowState) (claims : StepClaims)
    (push : 0x5f ≤ line.instruction.opcode ∧ line.instruction.opcode ≤ 0x7f) :
    pushCore line state claims = stepCoreBody query source profile line args state claims := by
  obtain ⟨consumer,memory,sourceNone,noCall,noLoad,noStore,noByte,noCopy,noSload,
    noSstore,noCreate,noCreate2,noReturnSize,noCodeSize⟩ := pushIsPlain _ push
  cases out : line.output <;>
    simp [pushCore,stepCoreBody,stepCoreBodyNames,consumer,sourceNone,noCall,noLoad,noStore,noByte,
      noCopy,noSload,noSstore,noCreate,noCreate2,noReturnSize,noCodeSize,push,out]

@[inline] private def StepClaims.passive (claims : StepClaims) (line : Line) : Bool :=
  line.output.isNone && passiveOpcode line.instruction.opcode &&
    !claims.captures.contains line.pc && !claims.consumers.contains line.pc &&
    !claims.loads.contains line.pc && !claims.callResults.contains line.pc &&
    !claims.returnDataSizes.contains line.pc

/-- The five presence tests may observe a claim from an earlier visit to the same PC.
    They inspect only fields preserved by the projection. -/
private theorem passiveStep_core (line : Line) (plan : FlowPlan) :
    (StepClaims.read plan).passive line = passiveStep line plan := rfl

@[inline] private def stepCoreWithNames (resolveNames : NameResolver) (chooseLoad : LoadChoice) (query : ContextQuery) (source : ByteArray)
    (profile : Reading.Profile)
    (line : Line) (args : List Expr) (state : FlowState) (claims : StepClaims) :
    FlowState × StepClaims × Expr :=
  if claims.passive line then (state,claims,sampled line)
  else if 0x5f ≤ line.instruction.opcode ∧ line.instruction.opcode ≤ 0x7f then
    pushCore line state claims
  else stepCoreBodyNames .indexed resolveNames chooseLoad query source profile line args state claims

private abbrev stepCoreWith (query : ContextQuery) :=
  stepCoreWithNames (availableNamesWith query) chooseNamedLoad query

private theorem stepCoreWith_eq (query : ContextQuery) (source : ByteArray)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (line : Line) (args : List Expr) (state : FlowState) (plan : FlowPlan) :
    stepCoreWith query source profile line args state (.read plan) =
      let (next,claims,word) := stepWith query source ranges profile line args state plan
      (next,StepClaims.read claims,word) := by
  unfold stepCoreWith stepWith stepCoreWithNames stepWithNames
  simp only [HeapUpdates.indexed_eq_reference,passiveStep_core]
  split
  · rfl
  · split
    · rename_i push
      rw [pushCore_eq query source profile line args state _ push]
      exact stepCoreBody_eq query source ranges profile line args state plan
    · exact stepCoreBody_eq query source ranges profile line args state plan

private def FlowPlan.validationCore (p : FlowPlan) : FlowPlan := {
  consumers := p.consumers, loads := p.loads, captures := p.captures
  callResults := p.callResults, returnDataSizes := p.returnDataSizes
  scalarAliases := p.scalarAliases, writes := p.writes, loops := p.loops
  normalizationLimited := p.normalizationLimited, scalarNames := p.scalarNames }

private def guardedValidationCore (part : List PathGuard × FlowPlan) : List PathGuard × FlowPlan :=
  (part.1,part.2.validationCore)

private abbrev ValidationClaims := StepClaims × Std.HashMap Nat ScalarNames.Names

private def readValidationClaims (plan : FlowPlan) : ValidationClaims :=
  (StepClaims.read plan,plan.scalarNames)

private def stepValidationWithNames (resolveNames : NameResolver) (chooseLoad : LoadChoice) (query : ContextQuery) (source : ByteArray)
    (profile : Reading.Profile) (line : Line) (args : List Expr) (state : FlowState)
    (before : ValidationClaims) : FlowState × ValidationClaims × Expr :=
  let (next,claims,word) := stepCoreWithNames resolveNames chooseLoad query source profile line args state before.1
  (next,(claims,before.1.updateNamesWith resolveNames state line before.2),word)

private abbrev stepValidationWith (query : ContextQuery) :=
  stepValidationWithNames (availableNamesWith query) chooseNamedLoad query

private theorem stepValidationWith_eq (query : ContextQuery) (source : ByteArray)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (line : Line) (args : List Expr) (state : FlowState) (plan : FlowPlan) :
    stepValidationWith query source profile line args state (readValidationClaims plan) =
      let (next,claims,word) := stepWith query source ranges profile line args state plan
      (next,readValidationClaims claims,word) := by
  unfold stepValidationWith stepValidationWithNames readValidationClaims
  change (let (next,claims,word) := stepCoreWith query source profile line args state (StepClaims.read plan)
          (next,(claims,(StepClaims.read plan).updateNames query state line plan.scalarNames),word)) = _
  rw [stepCoreWith_eq query source ranges profile,stepWith_eq]
  have same := stepCoreBody_validation_eq query source ranges profile line args state plan
  generalize stepWithBody query source ranges profile line args state plan = full at *
  generalize stepCoreBody query source profile line args state (StepClaims.read plan) = core at same
  rcases core with ⟨s,c,w⟩
  rcases full with ⟨next,claims,word⟩
  have names := congrArg (fun (r : FlowState × StepClaims × Std.HashMap Nat ScalarNames.Names × Expr) =>
    r.2.2.1) same
  dsimp only at names ⊢
  rw [names]

private def step (source : ByteArray) (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (line : Line) (args : List Expr) (state : FlowState) (plan : FlowPlan) :
    FlowState × FlowPlan × Expr :=
  stepWithBody (contextualIndex ranges) source ranges profile line args state plan

private def blockSuccessors (img : Graph.Image) (block : Graph.Block)
    (ranges : Option MemoryRangeFlow.Plan) : List Nat := Id.run do
  let some last := block.lines.back? | return []
  if let some r := ranges then
    return (r.edges[last.pc]?.getD []).filterMap fun pc => img.blockIndex[pc]?
  let op := last.instruction.opcode
  if op == 0x56 || op == 0x57 then
    let targets := match block.literal? with
      | some (_,pc) => if img.labels.contains pc then (img.blockIndex[pc]?).toList else []
      | none => img.sortedLabels.toList.filterMap fun pc => img.blockIndex[pc]?
    if op == 0x57 then
      -- The graph's labels are already unique. Only the added fallthrough can
      -- duplicate a target; a full quadratic duplicate-elimination pass would
      -- make unknown conditional jumps needlessly expensive.
      if let some fall := img.blockIndex[block.nextPC]? then
        return fall :: targets.filter (· != fall)
    return targets
  if boundaryAfter last.instruction then return []
  return (img.blockIndex[block.nextPC]?).toList

private def instantiate (header : Nat) (stack : List Expr) (e : Expr) : Expr :=
  normalize (e.substitute fun r => match r with
    | .entry pc depth => if pc == header then stack[depth]? else none
    | _ => none)

/-- The shape detector supplies stack/control evidence. These additional
    checks establish finite induction, safe source snapshots and the exact
    byte placement. Destination word starts may wrap for a pretest loop; the
    total image models those placements rather than treating them as one
    unwrapped interval. -/
@[specialize updates] private def summarizeUsing (updates : HeapUpdates) (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (summary : MemoryByteLoops.Summary) (state : FlowState) :
    Option (FlowState × FlowPlan) := do
  let context := stateIndex ranges state state.stack
  let context := ResourceFacts.extend profile context state.accesses
  let facts := context.facts
  let subst := fun e => context.index.simplify (instantiate summary.header state.stack e)
  if summary.kind == .pre then
    guard ((state.stack[summary.indexDepth]?).map (context.index.simplify) == some (numeral 0))
  let len := subst summary.length
  if summary.indexStep == 32 then guard ((context.index.bounds len).hi+31 < UInt256.size)
  let count := subst summary.count
  let span := context.index.simplify (add (numeral 0) (.binary 2 count (numeral 32)))
  guard ((context.index.bounds count).hi*32 < UInt256.size)
  let dst := subst summary.destination
  let src := subst summary.source
  if summary.kind == .post then
    let stop ← summary.stop.map subst
    -- A posttest executes at least once. Reaching exactly the word modulus
    -- would reset its cursor and may enter another iteration, so this final
    -- cursor check is deliberately strict.
    guard ((context.index.bounds dst).hi+(context.index.bounds len).hi < UInt256.size &&
      normalize (add dst len) == normalize stop)
    guard ((context.index.bounds dst).hi+(context.index.bounds span).hi < UInt256.size)
  let resolution := if summary.sourceKind == .memory then state.resolveReport src span ranges profile else none
  let value ← match summary.sourceKind with
    | .memory => do
      guard ((context.index.bounds src).hi+(context.index.bounds span).hi ≤ UInt256.size)
      -- Forward copying is snapshot-safe either below the source, or above
      -- its entire window. In the latter case a wrapped destination moves
      -- below already-read source bytes; it cannot clobber a future read.
      -- ByteCopyFacts.copyWordsAlong_wrapped_snapshot proves this criterion.
      guard (src == dst || (context.index.bounds dst).hi ≤ (context.index.bounds src).lo ||
        before src span dst ||
        (context.index.bounds src).hi+(context.index.bounds span).hi ≤ (context.index.bounds dst).lo)
      accept (resolution.map (·.1))
    | .storage => some (.storageWords summary.header src count)
  let saved := Value.saved summary.header span
  let fits := ByteCellInvariant.wordWindowFits facts dst span
  let heap := if fits then
    updates.write state.heap context dst span saved else {}
  let after := (state.capture summary.header value)
  let after := {after with
    heap
    carriedRegions := if fits then
      ByteLoopRegions.write facts state.carriedRegions dst span saved else []
    image := state.image.bind (fun image => ByteImage.writeWords image dst saved)
    returnedWindows := []
    stack := summary.exitStack.map subst ++ state.stack.drop 32
    -- Repeated producers cannot keep observations of their previous dynamic
    -- values. Addresses captured entirely before this loop remain valid.
    accesses := CompletedStore.retireRange summary.header summary.exitPC state.accesses
    cells := ByteCellInvariant.eraseWords facts
      (ByteCellInvariant.retireRange summary.header summary.exitPC state.cells) dst span
    provenFacts := []
    branch := none,jump := none}
  let index := Expr.ref (.entry summary.header summary.indexDepth)
  let byteIndex := if summary.kind == .post then normalize (.binary 3 index dst)
    else if summary.indexStep == 1 then normalize (.binary 2 index (numeral 32)) else index
  let copiedWord := Value.slice saved byteIndex (numeral 32)
  let plan : FlowPlan := {
    normalizationLimited := resolution.any (!·.2)
    captures := ({} : Std.HashMap Nat Value).insert summary.header value
    loads := ({} : Std.HashMap Nat Value).insert summary.readPC copiedWord
    -- A macro can use names computed before entering it, but publishes no
    -- names for per-iteration arithmetic whose dynamic identity it hides.
    scalarNames := ({} : Std.HashMap Nat ScalarNames.Names)
      |>.insert summary.header (availableNames state summary.header)
      |>.insert summary.readPC (availableNames state summary.header)
    availablePaths := ({} : Std.HashMap Nat (List AvailablePath)).insert summary.header [{
      conditions := state.guards.map fun guard => (guard.condition,guard.taken)
      captures := state.saved.map Prod.fst
      reads := state.reads
      samples := state.samples
      regions := state.boundRegions}]
    loops := ({} : Std.HashMap Nat MemoryByteLoops.Summary).insert summary.header summary
    writes := ({} : Std.HashSet Nat).insert summary.writePC}
  return (after,plan)

private abbrev summarize := summarizeUsing .indexed

/-- The copy macro keeps the complete historical admission, refusal and
    outgoing plan for every source summary and input state. -/
private theorem summarize_eq_reference : summarize = summarizeUsing .reference :=
  congrArg summarizeUsing HeapUpdates.indexed_eq_reference

def retainCaptures (plan : FlowPlan) : FlowPlan := Id.run do
  let mut needed : Std.HashSet Nat := {}
  let mut regions : Std.HashSet RegionRef := {}
  let loopOwners := Std.HashMap.ofList (plan.loops.toList.map fun (pc,s) => (s.readPC,pc))
  let externalLoads := plan.loads.toList.filter fun (pc,_) => !loopOwners.contains pc
  let mut todo := (plan.consumers.toList ++ externalLoads).map (·.2)
  for _ in [:plan.captures.size+plan.regionPhis.length+1] do
    if todo.isEmpty then break
    let batch := todo
    todo := []
    for value in batch do
      for pc in value.savedSites do
        if needed.contains pc then continue
        needed := needed.insert pc
        if let some value := plan.captures[pc]? then todo := value :: todo
      for reference in value.regionRefs do
        if regions.contains reference then continue
        regions := regions.insert reference
        if let some phi := plan.regionPhis.find? (·.slot.reference == reference) then
          todo := phi.incoming.map (·.value) ++ todo
  let captures := Std.HashMap.ofList (plan.captures.toList.filter fun (pc,_) => needed.contains pc)
  let loops := Std.HashMap.ofList (plan.loops.toList.filter fun (pc,_) => needed.contains pc)
  let loads := Std.HashMap.ofList (plan.loads.toList.filter fun (pc,_) =>
    (loopOwners[pc]?).all needed.contains)
  return {plan with
    captures,loops,loads
    regionPhis := plan.regionPhis.filter (regions.contains ∘ (·.slot.reference))}

/-- Only the selected physical edge may refine a sampled branch. An unknownExit
    macro result acquires fresh destination parameters; it never pretends that
    its pre-loop stack is also its post-loop stack. -/
private def routeArrival (state : FlowState)
    (pc : Nat) : Option FlowState := do
  if let some destination := state.jump then guard (pc == destination)
  let mut next := if state.unknownExit then {unknown pc with guards := state.guards} else state
  next := {next with
    branch := none
    jump := none
    unknownExit := false
    returnedWindows := ByteCall.retireEntry next.returnedWindows pc}
  if let some branch := state.branch then
    if branch.takenPC == branch.fallPC then
      guard (pc == branch.takenPC)
    else
      let taken ← if pc == branch.takenPC then some true
        else if pc == branch.fallPC then some false else none
      let (condition,taken) := branch.condition.predicate taken
      let evidence : PathGuard := ⟨branch.site,condition,taken⟩
      if next.guards.any (fun g => g.site == evidence.site &&
          g.condition == evidence.condition && g.taken != evidence.taken) then failure
      if !next.guards.contains evidence then
        -- A path-condition budget is not a memory write or a new source
        -- binding. Forget old predicates without erasing content facts
        -- already established on this execution. If the remaining paths
        -- overlap, joinAlternatives will intersect their states; chooseValue
        -- cannot select a branch using a predicate that was forgotten here.
        next := {next with guards := BoundedHistory.push32 next.guards evidence}
  return next

private def arriving (ranges : CooperativeRange.Table) (state : FlowState)
    (pc : Nat) : Option FlowState :=
  (routeArrival state pc).filter fun next => feasible ranges next.guards

/-- Route the current state on its actual edge before consulting the cache.
    Only the guard-only predicate is reused. The entire resulting state still
    proceeds through the original destination binding and region checks. -/
private def cachedArrivals (ranges : CooperativeRange.Table) (pc : Nat) :
    List FlowState → GuardMemo ranges → List FlowState × GuardMemo ranges
  | [],memo => ([],memo)
  | state :: rest,memo =>
    match routeArrival state pc with
    | none => cachedArrivals ranges pc rest memo
    | some next =>
      let (entry,memo) := resolveGuard ranges next.guards memo
      let (tail,memo) := cachedArrivals ranges pc rest memo
      (if entry.possible.get then next :: tail else tail,memo)

private theorem cachedArrivals_eq (ranges : CooperativeRange.Table) (pc : Nat)
    (states : List FlowState) (memo : GuardMemo ranges) :
    (cachedArrivals ranges pc states memo).1 = states.filterMap (arriving ranges · pc) := by
  induction states generalizing memo with
  | nil => rfl
  | cons state rest ih =>
    cases routed : routeArrival state pc with
    | none => simp [cachedArrivals,arriving,routed,ih]
    | some next =>
      simp only [cachedArrivals,routed,List.filterMap_cons,arriving,Option.filter]
      generalize find : resolveGuard ranges next.guards memo = entry
      obtain ⟨entry,more⟩ := entry
      simp only [GuardEvaluation.correct]
      by_cases possible : feasible ranges next.guards = true <;>
        simp [possible,ih,arriving,Option.filter]

private def disjointPaths (a b : FlowState) : Bool :=
  a.guards.any fun x => b.guards.any fun y =>
    x.site == y.site && x.condition == y.condition && x.taken != y.taken

private def commonStackReference (pc : Nat) (left right : List Expr) : List Expr :=
  (List.range (max left.length right.length)).map fun depth =>
    let ref := Expr.ref (.entry pc depth)
    let l := left[depth]?.getD ref
    let r := right[depth]?.getD ref
    if l == r then l else ref

@[inline] private def commonSlot (pc depth : Nat) : Option Expr → Option Expr → Expr
  | some left, some right =>
    if sameSharedField left right then left else .ref (.entry pc depth)
  | _, _ => .ref (.entry pc depth)

private theorem commonSlot_eq (pc depth : Nat) (left right : Option Expr) :
    commonSlot pc depth left right =
      let ref := Expr.ref (.entry pc depth)
      let l := left.getD ref
      let r := right.getD ref
      if l == r then l else ref := by
  cases left <;> cases right <;> simp [commonSlot, sameSharedField_iff, beq_iff_eq] <;>
    exact fun equal => equal.symm

/-- Consume both input lists from their heads. A missing side yields the
    destination parameter at that same depth, including every unmatched tail
    slot. The accumulator keeps the traversal tail recursive. -/
private def commonStackLoop (pc : Nat) : Nat → Nat → List Expr → List Expr → Array Expr → Array Expr
  | 0, _, _, _, result => result
  | count + 1, depth, left, right, result =>
    commonStackLoop pc count (depth + 1) left.tail right.tail
      (result.push (commonSlot pc depth left.head? right.head?))

private theorem commonStackLoop_eq (pc count depth : Nat) (left right : List Expr)
    (result : Array Expr) :
    (commonStackLoop pc count depth left right result).toList =
      result.toList ++ (List.range count).map fun i => commonSlot pc (depth+i) left[i]? right[i]? := by
  induction count generalizing depth left right result with
  | zero => simp [commonStackLoop]
  | succ n ih =>
    rw [commonStackLoop, ih, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, List.head?_eq_getElem?, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm]

private def commonStack (pc : Nat) (left right : List Expr) : List Expr :=
  if sameSharedField left right then left else
  let n := max left.length right.length
  (commonStackLoop pc n 0 left right (Array.emptyWithCapacity n)).toList

private theorem commonStack_eq (pc : Nat) (left right : List Expr) :
    commonStack pc left right = commonStackReference pc left right := by
  unfold commonStack
  split
  next same =>
    obtain rfl := (sameSharedField_iff left right).mp same
    apply List.ext_getElem
    · simp [commonStackReference]
    · intro i hi hj
      simp [commonStackReference, List.getElem?_eq_getElem hi]
  next => simp [commonStackLoop_eq, commonSlot_eq, commonStackReference]

/-- Shared or equal lists already give the ordered intersection. For the
    remaining many-query case, index the right list once and filter the left
    list, preserving every surviving occurrence. -/
private def commonSites (left right : List Nat) : List Nat :=
  if sameSharedField left right then left else
  match left, right with
  | [], _ | _, [] => []
  | [site], _ => if right.contains site then [site] else []
  | _, _ =>
    let index := Std.HashSet.ofList right
    left.filter index.contains

private theorem commonSites_eq (left right : List Nat) :
    commonSites left right = left.filter right.contains := by
  unfold commonSites
  split
  next same =>
    obtain rfl := (sameSharedField_iff left right).mp same
    exact (List.filter_eq_self.mpr (fun _ member => List.contains_iff_mem.mpr member)).symm
  next =>
    cases left with
    | nil => rfl
    | cons site tail =>
      cases right with
      | nil => simp [List.filter_eq_nil_iff]
      | cons other rest =>
        cases tail with
        | nil => simp [List.filter_cons]
        | cons next remaining =>
          apply List.filter_congr
          intro candidate _
          exact Std.HashSet.contains_ofList

/-- Joining overlapping path descriptions keeps only facts valid on both.
    An empty sparse heap means unknown content, not an unreachable state.
    Total images survive only when their complete histories agree. -/
@[inline] private def commonStateWith (mergeStack : Nat → List Expr → List Expr → List Expr)
    (mergeSites : List Nat → List Nat → List Nat) (pc : Nat) (a b : FlowState) : FlowState :=
  let guards := a.guards.filter b.guards.contains
  if a.unknownExit || b.unknownExit then {unknown pc with guards} else
  {heap := ⟨a.heap.segments.filter b.heap.segments.contains⟩
   carriedRegions := a.carriedRegions.filter b.carriedRegions.contains
   boundRegions := a.boundRegions.filter b.boundRegions.contains
   entryScopes := mergeSites a.entryScopes b.entryScopes
   image := if a.image == b.image then a.image else none
   stack := mergeStack pc a.stack b.stack
   storage := a.storage.filter b.storage.contains
   returnData := if a.returnData == b.returnData then a.returnData else none
   returnedWindows := a.returnedWindows.filter b.returnedWindows.contains
   scalarNames := a.scalarNames.filter b.scalarNames.contains
   readNames := a.readNames.filter b.readNames.contains
   cells := a.cells.filter b.cells.contains
   provenFacts := a.provenFacts.filter b.provenFacts.contains
   saved := a.saved.filter b.saved.contains
   reads := mergeSites a.reads b.reads
   samples := mergeSites a.samples b.samples
   accesses := a.accesses.filter b.accesses.contains
   guards}

private def commonState (pc : Nat) (a b : FlowState) : FlowState :=
  commonStateWith commonStack commonSites pc a b

/-- The actual join returns the complete original state, for unequal stack
    lengths, repeated sites and unknown exits as well as ordinary inputs. -/
private theorem commonState_eq (pc : Nat) (a b : FlowState) :
    commonState pc a b = commonStateWith commonStackReference
      (fun left right => left.filter right.contains) pc a b := by
  simp only [commonState, commonStateWith, commonStack_eq, commonSites_eq]

private def addAlternative (pc : Nat) : Nat → List FlowState → FlowState → List FlowState
  | 0,_,_ => [unknown pc]
  | fuel+1,states,incoming =>
      if states.contains incoming then states else
      match states.find? (fun prior => !disjointPaths prior incoming) with
      | some prior =>
          let merged := commonState pc prior incoming
          if merged == prior then states else
          addAlternative pc fuel (states.filter (· != prior)) merged
      | none => if states.length < 16 then states ++ [incoming] else [unknown pc]

private def joinAlternatives (pc : Nat) (old incoming : List FlowState) : List FlowState :=
  incoming.foldl (fun states next => addAlternative pc 17 states next) old

/-- Build the real remaining-component footprint after checked copy loops
    have become macro edges. A macro inside an outer component contributes
    every hidden producer and writer, not only its exposed header. Missing
    range rows make the footprint unknown instead of silently write-free. -/
private def componentFrames (sourceSize : Nat) (blocks : Array Graph.Block) (lines : Array Line)
    (components : Array (Option Nat)) (summaries : Std.HashMap Nat MemoryByteLoops.Summary)
    (ranges : Option MemoryRangeFlow.Plan) (regionSlots : List ByteRegionPhi.Slot := []) :
    Std.HashMap Nat ByteFrame.Frame := Id.run do
  let mut frames := {}
  let rows := ranges.map (·.rows)
  for (block,id) in blocks.toList.zipIdx do
    let some component := (components[id]?).join | continue
    let members := match summaries[block.pc]? with
      | some summary => lines.toList.filter fun line =>
          summary.header ≤ line.pc && line.pc < summary.exitPC
      | none => block.lines.toList
    let previous := frames.getD component {sourceSize,writes := some []}
    let rebound := members.foldl (fun sites line => sites.insert line.pc) previous.rebound
    let regionRebound := regionSlots.foldl (fun refs slot =>
      if slot.reference.header == block.pc then refs.insert slot.reference else refs) previous.regionRebound
    let writes := do return (← previous.writes) ++ (← ByteFrame.footprint rows members)
    frames := frames.insert component {rebound,regionRebound,sourceSize,writes}
  return frames

/-- Keep only facts that can survive any number of component iterations.
    Mutable stack positions acquire this destination's real entry symbols.
    Captured values from outside the component keep their original identity;
    component-local snapshots are retired in every binding space. -/
private def projectComponent (ranges : CooperativeRange.Table) (pc : Nat)
    (frame : ByteFrame.Frame) (state : FlowState)
    (parameters : List ByteRegionPhi.Slot := [])
    (cellParameters : List ByteCellInvariant.Seed := []) : FlowState := Id.run do
  let stable := ByteFrame.stableExpr frame.rebinds
  let outside := fun site => !frame.rebinds site
  let guards := state.guards.filter fun guard => outside guard.site && stable guard.condition
  let expressions := state.heap.segments.flatMap fun segment => [segment.start,segment.size]
  let facts := ByteCellInvariant.retireFacts frame.rebinds state.provenFacts ++
    contextualFacts ranges guards expressions
  let stack := state.stack.zipIdx.map fun (value,depth) =>
    if stable value then value else .ref (.entry pc depth)
  let fresh := ByteLoopRegions.parameters parameters
  let carried := state.carriedRegions.filter fun region =>
    frame.keeps facts region.segment
  return {
    heap := ⟨(cellParameters.filterMap (·.cell.segment?)) ++
      (ByteLoopRegions.currentHeap fresh).segments ++ (frame.projectHeap facts state.heap).segments⟩
    carriedRegions := fresh ++ carried
    boundRegions := ((parameters.map (·.reference)) ++
      state.boundRegions.filter (!frame.rebindsRegion ·)).eraseDups
    entryScopes := pc :: state.entryScopes.filter (fun site => site != pc && outside site)
    image := frame.projectImage state.image
    stack
    -- A stored SLOAD result can be an immutable outside value, but the map
    -- asserting that the current storage slot still equals it is not one.
    storage := []
    scalarNames := state.scalarNames.filter fun (value,site) => outside site && stable value
    readNames := ByteCoordinates.stable frame state.readNames
    cells := (cellParameters.map (·.cell) ++ state.cells.filter (·.stable frame)).eraseDups
    provenFacts := ByteCellInvariant.retireFacts frame.rebinds state.provenFacts
    saved := state.saved.filter fun (site,value) =>
      outside site && ByteFrame.stableValueWith frame.rebinds frame.rebindsRegion value
    reads := state.reads.filter outside
    samples := state.samples.filter outside
    accesses := state.accesses.filter fun observation =>
      outside observation.site && stable observation.address
    guards}

/-- Only checked feedback cuts retire iteration-local facts. Other edges
    retain the current traversal's regions, captures and path alternatives,
    allowing a store in one block to reach a load in another loop-body block.
    At a cut the incoming invariant candidates are intersected instead of
    growing path partitions. The checked rank certificate proves that a block
    cannot be revisited without a cut; the final closure replay uses exactly
    this same join, including every optimistic predecessor contribution. -/
private def joinInputs (ranges : CooperativeRange.Table)
    (cuts : Schedule.CutPlan) (components : Array (Option Nat))
    (frames : Std.HashMap Nat ByteFrame.Frame)
    (target pc : Nat) (old incoming : List FlowState)
    (regionSlots : List ByteRegionPhi.Slot := [])
    (cellSeeds : List ByteCellInvariant.Seed := []) : List FlowState :=
  if !cuts.cutsAt target then joinAlternatives pc old incoming else
  match (components[target]?).join with
  | none => [unknown pc]
  | some component =>
      match frames[component]? with
      | none => [unknown pc]
      | some frame =>
          match old ++ incoming.map (fun state => projectComponent ranges pc frame state
              (regionSlots.filter (·.reference.header == pc))
              (cellSeeds.filter (·.header == pc))) with
          | [] => []
          | first :: rest => [rest.foldl (commonState pc) first]

/-- Build a lazy decision tree, testing only guards present on every path in
    the current subtree. A condition sampled only in one arm is never evaluated
    while selecting a different arm. Pairwise-disjoint path partitions and the
    final edge closure check justify exhaustive coverage at the consumer. -/
private def chooseValue : Nat → List (List PathGuard × Value) → Option Value
  | 0,_ => none
  | _+1,[] => none
  | fuel+1,(guards,value)::rest => do
      if rest.all (fun item => item.2 == value) then return value
      let all := (guards,value)::rest
      let split ← guards.find? fun candidate =>
        (all.all fun (path,_) => path.any fun g =>
          g.site == candidate.site && g.condition == candidate.condition) &&
        (all.any fun (path,_) => path.any fun g =>
          g.site == candidate.site && g.condition == candidate.condition && g.taken) &&
        (all.any fun (path,_) => path.any fun g =>
          g.site == candidate.site && g.condition == candidate.condition && !g.taken)
      let arm (bit : Bool) := all.filterMap fun (path,value) => do
        let evidence ← path.find? fun g => g.site == split.site && g.condition == split.condition
        guard (evidence.taken == bit)
        return (path.filter (fun g => g.site != split.site || g.condition != split.condition),value)
      let yes ← chooseValue fuel (arm true)
      let no ← chooseValue fuel (arm false)
      let value := if yes == no then yes else Value.select split.condition yes no
      guard (value.nodes ≤ 128)
      return value

private def mergeValues (plans : List (List PathGuard × FlowPlan))
    (field : FlowPlan → Std.HashMap Nat Value) : Std.HashMap Nat Value := Id.run do
  let some first := plans.head? | return {}
  let mut result := {}
  for (pc,_) in (field first.2).toList do
    let choices := plans.mapM fun (guards,plan) => do return (guards,← (field plan)[pc]?)
    if let some choices := choices then
      if let some value := chooseValue 33 choices then result := result.insert pc value
  return result

/-- Captures are mandatory definitions for every outgoing saved reference.
    A failed conditional capture invalidates the whole local result instead of
    publishing a later expression that refers to an undefined bytes variable. -/
private def mergePlans (plans : List (List PathGuard × FlowPlan)) : Option FlowPlan := do
  let captures := mergeValues plans (·.captures)
  guard (plans.all fun (_,plan) => plan.captures.toList.all fun (pc,_) => captures.contains pc)
  let consumers := mergeValues plans (·.consumers)
  let loads := mergeValues plans (·.loads)
  -- Preserve each operand independently. A varying CALL target, for example,
  -- must not discard a common input window. Missing predecessor metadata is
  -- unknown, never an excuse to publish one path's address as unconditional.
  let firstArgs := (plans.head?.map (·.2.accessArgs)).getD {}
  let accessArgs := Std.HashMap.ofList (firstArgs.toList.map fun (pc,args) =>
    (pc,args.zipIdx.map fun (arg,k) =>
      arg.filter fun e => plans.all fun (_,plan) =>
        ((plan.accessArgs[pc]?).bind (·[k]?)).join == some e))
  let firstCalls := (plans.head?.map (·.2.callResults)).getD {}
  let callResults := Std.HashMap.ofList (firstCalls.toList.filter fun (pc,result) =>
    plans.all fun (_,plan) => plan.callResults[pc]? == some result)
  -- Outgoing images can mention these post-call definitions just as they
  -- mention captures. Never publish an image with a missing call binding.
  guard (plans.all fun (_,plan) => plan.callResults.toList.all fun (pc,_) => callResults.contains pc)
  let firstSizes := (plans.head?.map (·.2.returnDataSizes)).getD {}
  let returnDataSizes := Std.HashMap.ofList (firstSizes.toList.filter fun (pc,site) =>
    plans.all fun (_,plan) => plan.returnDataSizes[pc]? == some site)
  -- An alias is available only when every reached incoming state agrees on
  -- the same sampled producer. Unlike byte values, aliases cannot be lifted
  -- through a conditional because that would change definition scope.
  let aliases := (plans.head?.map (·.2.scalarAliases)).getD {}
  let scalarAliases := Std.HashMap.ofList (aliases.toList.filter fun (pc,value) =>
    plans.all fun (_,plan) => plan.scalarAliases[pc]? == some value)
  let scalarNames := ByteMergeLists.commonIndexed plans (fun (_,plan) => plan.scalarNames)
  let firstBounds := (plans.head?.map (·.2.scalarBounds)).getD {}
  let scalarBounds := firstBounds.fold (fun all pc bound =>
    let bounds := plans.map fun (_,plan) => plan.scalarBounds.getD pc MemoryRange.Range.top
    all.insert pc (bounds.foldl MemoryRange.Range.join bound)) ({} : CooperativeRange.Table)
  let commonFacts := ByteMembership.commonFactTables plans (fun (_,plan) => plan.commonFacts)
  let availableReads := ByteMergeLists.commonIndexed plans (fun (_,plan) => plan.availableReads)
  let availableSamples := ByteMergeLists.commonIndexed plans (fun (_,plan) => plan.availableSamples)
  let availableCaptures := ByteMergeLists.commonIndexed plans (fun (_,plan) => plan.availableCaptures)
  let availableRegions := ByteMergeLists.commonIndexed plans (fun (_,plan) => plan.availableRegions)
  let availableAccesses :=
    letI : Hashable CompletedStore := ByteMembership.completedStoreHash
    ByteMergeLists.commonIndexed plans (fun (_,plan) => plan.availableAccesses)
  let firstPaths := (plans.head?.map (·.2.availablePaths)).getD {}
  let availablePaths := Std.HashMap.ofList (firstPaths.toList.map fun (pc,_) =>
    (pc,(plans.flatMap fun (_,plan) => plan.availablePaths.getD pc [{}]).eraseDups))
  let writes : Std.HashSet Nat := plans.foldl
    (fun all (_,plan) => plan.writes.fold (fun set pc => set.insert pc) all) {}
  let loops := (plans.head?.map (·.2.loops)).getD {}
  guard (plans.all fun (_,plan) => plan.loops.toList.all fun (pc,_) => loops.contains pc)
  let normalizationLimited := plans.any (·.2.normalizationLimited)
  return {consumers,loads,captures,callResults,returnDataSizes,accessArgs,scalarAliases,scalarNames,scalarBounds,commonFacts,availableReads,availableSamples,availableCaptures,availableRegions,availableAccesses,availablePaths,writes,loops,normalizationLimited}

/-- Local propagation needs exactly the refusal decisions for mandatory
    definitions. The other merged fields describe publications and cannot
    turn a failed mandatory merge into a successful one. Keep every capture,
    call-result and loop-definition check from `mergePlans` before an output
    state may enter the queue. -/
private def mandatoryMergeCheck (plans : List (List PathGuard × FlowPlan)) : Bool :=
  let captures := mergeValues plans (·.captures)
  let firstCalls := (plans.head?.map (·.2.callResults)).getD {}
  let callResults := Std.HashMap.ofList (firstCalls.toList.filter fun (pc,result) =>
    plans.all fun (_,plan) => plan.callResults[pc]? == some result)
  let loops := (plans.head?.map (·.2.loops)).getD {}
  (plans.all fun (_,plan) => plan.captures.toList.all fun (pc,_) => captures.contains pc) &&
  ((plans.all fun (_,plan) => plan.callResults.toList.all fun (pc,_) => callResults.contains pc) &&
   (plans.all fun (_,plan) => plan.loops.toList.all fun (pc,_) => loops.contains pc))

private theorem mandatoryGuards_isSome (a b c : Bool) (result : FlowPlan) :
    ((do guard a; guard b; guard c; pure result) : Option FlowPlan).isSome =
      (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- This is equality with the success test of the actual full merge for
    arbitrary guarded plans, including malformed and incomplete definitions.
    It is not a well-formedness assumption about plans produced by a fixture. -/
private theorem mandatoryMergeCheck_eq (plans : List (List PathGuard × FlowPlan)) :
    mandatoryMergeCheck plans = (mergePlans plans).isSome := by
  unfold mandatoryMergeCheck mergePlans
  exact (mandatoryGuards_isSome _ _ _ _).symm

private def mergeValidationPlans (plans : List (List PathGuard × FlowPlan)) : Option FlowPlan := do
  let captures := mergeValues plans (·.captures)
  guard (plans.all fun (_,plan) => plan.captures.toList.all fun (pc,_) => captures.contains pc)
  let consumers := mergeValues plans (·.consumers)
  let loads := mergeValues plans (·.loads)
  let firstCalls := (plans.head?.map (·.2.callResults)).getD {}
  let callResults := Std.HashMap.ofList (firstCalls.toList.filter fun (pc,result) =>
    plans.all fun (_,plan) => plan.callResults[pc]? == some result)
  -- Outgoing images can mention these post-call definitions just as they
  -- mention captures. Never publish an image with a missing call binding.
  guard (plans.all fun (_,plan) => plan.callResults.toList.all fun (pc,_) => callResults.contains pc)
  let firstSizes := (plans.head?.map (·.2.returnDataSizes)).getD {}
  let returnDataSizes := Std.HashMap.ofList (firstSizes.toList.filter fun (pc,site) =>
    plans.all fun (_,plan) => plan.returnDataSizes[pc]? == some site)
  -- An alias is available only when every reached incoming state agrees on
  -- the same sampled producer. Unlike byte values, aliases cannot be lifted
  -- through a conditional because that would change definition scope.
  let aliases := (plans.head?.map (·.2.scalarAliases)).getD {}
  let scalarAliases := Std.HashMap.ofList (aliases.toList.filter fun (pc,value) =>
    plans.all fun (_,plan) => plan.scalarAliases[pc]? == some value)
  let scalarNames := ByteMergeLists.commonIndexed plans (fun (_,plan) => plan.scalarNames)
  let writes : Std.HashSet Nat := plans.foldl
    (fun all (_,plan) => plan.writes.fold (fun set pc => set.insert pc) all) {}
  let loops := (plans.head?.map (·.2.loops)).getD {}
  guard (plans.all fun (_,plan) => plan.loops.toList.all fun (pc,_) => loops.contains pc)
  let normalizationLimited := plans.any (·.2.normalizationLimited)
  return {consumers,loads,captures,callResults,returnDataSizes,scalarAliases,scalarNames,writes,loops,normalizationLimited}

private theorem validateGuards_some (a b c : Bool) (full : FlowPlan) :
    (do guard a; guard b; guard c; pure full : Option FlowPlan).map FlowPlan.validationCore =
      (do guard a; guard b; guard c; pure full.validationCore : Option FlowPlan) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem mergeValidationPlans_eq (plans : List (List PathGuard × FlowPlan)) :
    mergeValidationPlans plans = (mergePlans plans).map FlowPlan.validationCore := by
  unfold mergeValidationPlans mergePlans
  rw [validateGuards_some]
  rfl

private theorem mergeValues_mapped (plans : List (List PathGuard × FlowPlan))
    (field : FlowPlan → Std.HashMap Nat Value)
    (same : ∀ p, field p.validationCore = field p) :
    mergeValues (plans.map guardedValidationCore) field = mergeValues plans field := by
  cases plans with
  | nil => rfl
  | cons first rest =>
    simp only [mergeValues,List.map_cons,List.head?_cons,List.mapM_cons,List.mapM_map,
      guardedValidationCore,Function.comp_def,same]

private theorem mergeValidationPlans_map (plans : List (List PathGuard × FlowPlan)) :
    mergeValidationPlans (plans.map guardedValidationCore) = mergeValidationPlans plans := by
  unfold mergeValidationPlans
  rw [mergeValues_mapped _ (·.captures) (fun _ => rfl),
    mergeValues_mapped _ (·.consumers) (fun _ => rfl),
    mergeValues_mapped _ (·.loads) (fun _ => rfl)]
  simp only [ByteMergeLists.commonIndexed_eq,ByteMergeLists.common,List.head?_map,Option.map_map,
    List.all_map,List.foldl_map,List.any_map,← List.map_tail,guardedValidationCore,Function.comp_def,
    FlowPlan.validationCore]

private theorem mergeGuardedValidationCore (plans : List (List PathGuard × FlowPlan)) :
    mergeValidationPlans (plans.map guardedValidationCore) =
      (mergePlans plans).map FlowPlan.validationCore :=
  (mergeValidationPlans_map plans).trans (mergeValidationPlans_eq plans)

private def guardedTransferCore (item : List PathGuard × FlowPlan) : List PathGuard × FlowPlan :=
  (item.1,item.2.transferCore)

private theorem mergeCaptures_transferCore (plans : List (List PathGuard × FlowPlan)) :
    mergeValues (plans.map guardedTransferCore) (·.captures) = mergeValues plans (·.captures) := by
  cases plans with
  | nil => rfl
  | cons first rest =>
    simp only [mergeValues,List.map_cons,List.head?_cons,List.mapM_cons,List.mapM_map,
      guardedTransferCore,Function.comp_def,FlowPlan.transferCore,StepClaims.read,StepClaims.install]

/-- Local propagation accepts exactly the same mandatory capture, call, and loop
    definitions when the guarded plans carry only the per-step core. This includes
    empty inputs and failures to construct a conditional capture. -/
private theorem mandatoryMergeCheck_transferCore (plans : List (List PathGuard × FlowPlan)) :
    mandatoryMergeCheck (plans.map guardedTransferCore) = mandatoryMergeCheck plans := by
  unfold mandatoryMergeCheck
  rw [mergeCaptures_transferCore]
  simp only [List.head?_map,Option.map_map,List.all_map,guardedTransferCore,Function.comp_def,
    FlowPlan.transferCore,StepClaims.read,StepClaims.install]

private abbrev StepRunner (α : Type) := Line → List Expr → FlowState → α → FlowState × α × Expr
private abbrev BlockProgress (α : Type) := FlowState × α × Std.HashMap Ref Expr

@[inline] private def blockLookup (pc : Nat) (entries : Array Expr)
    (defs : Std.HashMap Ref Expr) (ref : Ref) : Expr :=
  match ref with
  | .entry owner depth => if owner == pc then entries[depth]?.getD (.ref ref) else .ref ref
  | _ => defs.getD ref (.ref ref)

@[inline] private def blockRoute (query : ContextQuery) (line : Line) (args : List Expr)
    (next : FlowState) : FlowState := Id.run do
  let mut state := next
  if line.instruction.opcode == 0x56 then
    let jump := args[0]?.bind (constant ∘ (stateIndexWith query state args).index.simplify)
    state := {state with jump}
  else if line.instruction.opcode == 0x57 then
    if let some target := args[0]?.bind
        (constant ∘ (stateIndexWith query state args).index.simplify) then
      state := {state with branch := some ⟨line.pc,args[1]?.getD (numeral 0),target,line.pc+line.instruction.size⟩}
  return state

/-- One physical line updates the definition table before the following line executes.
    Branch and jump routing use the post-instruction state and pre-instruction operands. -/
@[inline] private def blockInstruction {α : Type} (runStep : StepRunner α)
    (query : ContextQuery) (pc : Nat) (entries : Array Expr)
    (current : BlockProgress α) (line : Line) : BlockProgress α := Id.run do
  let (state,plan,defs) := current
  let args := line.inputs.map (blockLookup pc entries defs)
  let (next,claims,value) := runStep line args state plan
  let defs := match line.output with
    | some output => defs.insert output value
    | none => defs
  return (blockRoute query line args next,claims,defs)

@[inline] private def finishBlock {α : Type} (block : Graph.Block) (entries : List Expr)
    (entryValues : Array Expr) (progress : BlockProgress α) : FlowState × α :=
  let (state,plan,defs) := progress
  let exit := block.exitStack
  let words := (exit.words.take 96).map (blockLookup block.pc entryValues defs)
  let remaining := 96-words.length
  let inherited := if exit.block == block.pc then (entries.drop exit.skipped).take remaining else []
  let missing := (List.range (remaining-inherited.length)).map fun depth =>
    Expr.ref (.entry exit.block (exit.skipped+inherited.length+depth))
  ({state with stack := words ++ inherited ++ missing},plan)

/-- The full and core runners use the same array fold, definition table, branch routing,
    and final stack construction. Only the type of per-line claims differs. -/
@[inline] private def transferBlockFold {α : Type} (empty : α) (runStep : StepRunner α)
    (query : ContextQuery) (block : Graph.Block) (input : FlowState) : FlowState × α :=
  let entries := input.stack.toArray
  finishBlock block input.stack entries (block.lines.foldl
    (blockInstruction runStep query block.pc entries) (input,empty,{}))

private def readBlockProgress {α : Type} (read : FlowPlan → α) (c : BlockProgress FlowPlan) : BlockProgress α :=
  (c.1,read c.2.1,c.2.2)

private theorem blockInstruction_read {α : Type} (read : FlowPlan → α)
    (full : StepRunner FlowPlan) (core : StepRunner α)
    (same : ∀ line args state plan, core line args state (read plan) =
      let (next,claims,word) := full line args state plan
      (next,read claims,word))
    (query : ContextQuery) (pc : Nat) (entries : Array Expr)
    (c : BlockProgress FlowPlan) (line : Line) :
    blockInstruction core query pc entries (readBlockProgress read c) line =
      readBlockProgress read (blockInstruction full query pc entries c line) := by
  rcases c with ⟨state,plan,defs⟩
  simp only [blockInstruction,readBlockProgress,same]
  generalize full line _ state plan = step
  rcases step with ⟨next,claims,word⟩
  rfl

private theorem transferBlockFold_read {α : Type} (read : FlowPlan → α)
    (full : StepRunner FlowPlan) (core : StepRunner α)
    (same : ∀ line args state plan, core line args state (read plan) =
      let (next,claims,word) := full line args state plan
      (next,read claims,word))
    (query : ContextQuery) (block : Graph.Block) (input : FlowState) :
    transferBlockFold (read {}) core query block input =
      let (state,plan) := transferBlockFold {} full query block input
      (state,read plan) := by
  dsimp only [transferBlockFold]
  rw [show (input,read {},({} : Std.HashMap Ref Expr)) =
    readBlockProgress read (input,{},({} : Std.HashMap Ref Expr)) from rfl]
  rw [Array.foldl_hom (readBlockProgress read) (xs := block.lines)
    (init := (input,{},({} : Std.HashMap Ref Expr)))
    (blockInstruction_read read full core same query block.pc input.stack.toArray)]
  generalize block.lines.foldl _ _ = progress
  rcases progress with ⟨state,claims,defs⟩
  rfl

/-- One block loop serves both the original and optimized instruction
    transfer. The runner parameter makes the complete equivalence a direct
    consequence of the all-input step theorem, without a second loop model. -/
@[inline] private def transferBlockUsing
    (runStep : Line → List Expr → FlowState → FlowPlan → FlowState × FlowPlan × Expr)
    (query : ContextQuery) (block : Graph.Block) (input : FlowState) :
    FlowState × FlowPlan := Id.run do
  let mut state := input
  let mut plan : FlowPlan := {}
  let entries := state.stack
  let entryValues := entries.toArray
  let mut defs : Std.HashMap Ref Expr := {}
  let lookup := fun (defs : Std.HashMap Ref Expr) (ref : Ref) => match ref with
    | .entry pc depth => if pc == block.pc then entryValues[depth]?.getD (.ref ref) else .ref ref
    | _ => defs.getD ref (.ref ref)
  for line in block.lines do
    let args := line.inputs.map (lookup defs)
    let (next,claims,value) := runStep line args state plan
    state := next
    plan := claims
    if let some output := line.output then defs := defs.insert output value
    if line.instruction.opcode == 0x56 then
      let jump := args[0]?.bind (constant ∘ (stateIndexWith query state args).index.simplify)
      state := {state with jump}
    else if line.instruction.opcode == 0x57 then
      if let some target := args[0]?.bind
          (constant ∘ (stateIndexWith query state args).index.simplify) then
        state := {state with branch := some ⟨line.pc,args[1]?.getD (numeral 0),target,line.pc+line.instruction.size⟩}
  let exit := block.exitStack
  let words := (exit.words.take 96).map (lookup defs)
  let remaining := 96-words.length
  let inherited := if exit.block == block.pc then (entries.drop exit.skipped).take remaining else []
  let missing := (List.range (remaining-inherited.length)).map fun depth =>
    Expr.ref (.entry exit.block (exit.skipped+inherited.length+depth))
  return ({state with stack := words ++ inherited ++ missing},plan)

private theorem foldl_eq_forIn {α β : Type} (items : Array α) (init : β)
    (advance : β → α → β) (other : α → β → Id (ForInStep β))
    (same : ∀ item acc, other item acc = .yield (advance acc item)) :
    items.foldl advance init = forIn (m := Id) items init other := by
  have body : other = fun item acc => pure (.yield (advance acc item)) := funext fun item => funext (same item)
  rw [body,Array.forIn_pure_yield_eq_foldl]
  rfl

/-- Relate the propagation fold to the original full block loop without changing the
    latter. Each iteration still performs the same lookup, output rebinding and routing;
    an arbitrary PC can therefore occur any number of times in the instruction array. -/
private theorem transferBlockFold_eq (runStep : StepRunner FlowPlan)
    (query : ContextQuery) (block : Graph.Block) (input : FlowState) :
    transferBlockFold {} runStep query block input = transferBlockUsing runStep query block input := by
  unfold transferBlockFold transferBlockUsing
  change finishBlock block input.stack input.stack.toArray _ =
    finishBlock block input.stack input.stack.toArray (forIn (m := Id) block.lines _ _)
  apply congrArg (finishBlock block input.stack input.stack.toArray)
  apply foldl_eq_forIn
  intro line current
  rcases current with ⟨state,plan,defs⟩
  cases out : line.output <;>
    simp only [blockInstruction,blockRoute,out,Id.run,pure]
  all_goals
    generalize raw : line.inputs.map (fun ref => match ref with
      | .entry pc depth => if pc == block.pc then input.stack.toArray[depth]?.getD (.ref ref) else .ref ref
      | _ => defs.getD ref (.ref ref)) = args
    have shared : line.inputs.map (blockLookup block.pc input.stack.toArray defs) = args := raw
    rw [shared]
    generalize runStep line args state plan = step
    rcases step with ⟨next,claims,word⟩
    repeat' first | rfl | (split <;> try simp_all only)

private def transferBlockWith (query : ContextQuery) (source : ByteArray)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (block : Graph.Block) (input : FlowState) : FlowState × FlowPlan :=
  withBlockNames query input fun names =>
    transferBlockUsing (stepWithNames names.val chooseLiteralLoad query source ranges profile) query block input

/-- Propagation keeps mandatory definitions and presence information, but does not
    populate the optional per-PC operand, bound, availability, or scalar-name tables. -/
private def transferBlockCoreWith (query : ContextQuery) (source : ByteArray)
    (_ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (block : Graph.Block) (input : FlowState) : FlowState × FlowPlan :=
  withBlockNames query input fun names =>
    let (state,claims) := transferBlockFold (StepClaims.read {})
      (stepCoreWithNames names.val chooseLiteralLoad query source profile) query block input
    (state,claims.install {})

private theorem transferBlockCoreWith_eq (query : ContextQuery) (source : ByteArray)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (block : Graph.Block) (input : FlowState) :
    transferBlockCoreWith query source ranges profile block input =
      let full := transferBlockWith query source ranges profile block input
      (full.1,full.2.transferCore) := by
  unfold transferBlockCoreWith transferBlockWith
  simp only [withBlockNames_eq,chooseLiteralLoad_eq]
  rw [transferBlockFold_read StepClaims.read _ _ (stepCoreWith_eq query source ranges profile)]
  rw [transferBlockFold_eq]
  rfl

/-- Rechecking an empty-region baseline additionally retains scalar naming. Every
    other optional table remains deferred until this exact full plan is requested. -/
private def transferBlockValidationWith (query : ContextQuery) (source : ByteArray)
    (_ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (block : Graph.Block) (input : FlowState) : FlowState × FlowPlan :=
  withBlockNames query input fun names =>
    let (state,c) := transferBlockFold (readValidationClaims {})
      (stepValidationWithNames names.val chooseLiteralLoad query source profile) query block input
    (state,{c.1.install {} with scalarNames := c.2})

private theorem transferBlockValidationWith_eq (query : ContextQuery) (source : ByteArray)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (block : Graph.Block) (input : FlowState) :
    transferBlockValidationWith query source ranges profile block input =
      let full := transferBlockWith query source ranges profile block input
      (full.1,full.2.validationCore) := by
  unfold transferBlockValidationWith transferBlockWith
  simp only [withBlockNames_eq,chooseLiteralLoad_eq]
  rw [transferBlockFold_read readValidationClaims _ _ (stepValidationWith_eq query source ranges profile)]
  rw [transferBlockFold_eq]
  rfl

/-- The reference fixes the original query and the complete original step.
    Neither optimization is smuggled into its reference definition. -/
private def transferBlockReference (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block) (input : FlowState) :
    FlowState × FlowPlan :=
  transferBlockUsing (step source ranges profile) (contextualIndex ranges) block input

private def transferBlock (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block) (input : FlowState) :
    FlowState × FlowPlan :=
  let prepared := ByteGuardQuery.prepare ranges
    (input.guards.map fun guard => (guard.condition,guard.taken))
  transferBlockWith (preparedQuery ranges input.guards prepared) source ranges profile block input

private def transferBlockCore (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block) (input : FlowState) :
    FlowState × FlowPlan :=
  let prepared := ByteGuardQuery.prepare ranges
    (input.guards.map fun guard => (guard.condition,guard.taken))
  transferBlockCoreWith (preparedQuery ranges input.guards prepared) source ranges profile block input

private theorem transferBlockCore_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block) (input : FlowState) :
    transferBlockCore source ranges profile block input =
      let full := transferBlock source ranges profile block input
      (full.1,full.2.transferCore) :=
  transferBlockCoreWith_eq _ source ranges profile block input

private theorem transferBlock_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block) (input : FlowState) :
    transferBlock source ranges profile block input =
      transferBlockReference source ranges profile block input := by
  dsimp only [transferBlock,transferBlockWith]
  rw [withBlockNames_eq,chooseLiteralLoad_eq,preparedQuery_eq]
  have sameStep : stepWith (contextualIndex ranges) source ranges profile =
      stepWithBody (contextualIndex ranges) source ranges profile := by
    funext line args state plan
    exact stepWith_eq (contextualIndex ranges) source ranges profile line args state plan
  change transferBlockUsing (stepWith (contextualIndex ranges) source ranges profile)
    (contextualIndex ranges) block input = _
  rw [sameStep]
  rfl

/-- Most incoming site histories lose no producer at the new block. Return
    that complete list directly when every entry passes the lifetime check. -/
@[inline] private def retainSites (outside : Nat → Bool) (sites : List Nat) : List Nat :=
  if sites.all outside then sites else sites.filter outside

private theorem retainSites_eq (outside : Nat → Bool) (sites : List Nat) :
    retainSites outside sites = sites.filter outside := by
  unfold retainSites
  split
  next holds => exact (List.filter_eq_self.mpr (List.all_eq_true.mp holds)).symm
  next => rfl

private def retireStackReference (pc : Nat) (stable : Expr → Bool) (stack : List Expr) : List Expr :=
  stack.zipIdx.map fun (value,depth) => if stable value then value else .ref (.entry pc depth)

/-- A stable stack is shared intact. When a binding expires, the index-aware
    traversal uses its actual depth without allocating a list of depth pairs. -/
private def retireStack (pc : Nat) (stable : Expr → Bool) (stack : List Expr) : List Expr :=
  if stack.all stable then stack else
    stack.mapIdx fun depth value => if stable value then value else .ref (.entry pc depth)

private theorem retireStack_eq (pc : Nat) (stable : Expr → Bool) (stack : List Expr) :
    retireStack pc stable stack = retireStackReference pc stable stack := by
  unfold retireStack retireStackReference
  rw [← List.mapIdx_eq_zipIdx_map (l := stack)
    (f := fun depth value => if stable value then value else Expr.ref (.entry pc depth))]
  split
  next holds =>
    apply List.ext_getElem
    · simp
    · intro i h _
      simp [List.all_eq_true.mp holds _ (List.getElem_mem h)]
  next => rfl

private def blockBindingFrame (sourceSize : Nat) (block : Graph.Block) : ByteFrame.Frame :=
  {sourceSize, rebound := Std.HashSet.ofList (block.lines.toList.map (·.pc)), writes := some []}

/-- A shared source block can execute again in a different control context
    even when the expanded context graph is acyclic. Retire its old dynamic
    bindings before publishing any new ones. Memory itself has not changed:
    only facts that still name stable outside samples are retained. The frame
    evaluator laws cover all word, entry, byte-source and saved-value spaces. -/
@[inline] private def retireBindingsWith (stackAt : Nat → (Expr → Bool) → List Expr → List Expr)
    (filterSites : (Nat → Bool) → List Nat → List Nat) (frame : ByteFrame.Frame)
    (pc : Nat) (state : FlowState) : FlowState := Id.run do
  let stable := ByteFrame.stableExpr frame.rebinds
  let outside := fun site => !frame.rebinds site
  return {state with
    heap := frame.projectHeap [] state.heap
    carriedRegions := state.carriedRegions.filter (ByteLoopRegions.stable frame)
    entryScopes := pc :: state.entryScopes.filter (· != pc)
    image := frame.projectImage state.image
    returnData := state.returnData.filter outside
    returnedWindows := (state.returnedWindows.filter fun window =>
      outside window.site && stable window.start && stable window.capacity).map fun window =>
        {window with lengths := window.lengths.filter stable}
    stack := stackAt pc stable state.stack
    storage := state.storage.filter fun (key,value) => stable key && stable value
    scalarNames := state.scalarNames.filter fun (value,site) => outside site && stable value
    readNames := ByteCoordinates.stable frame state.readNames
    cells := state.cells.filter (·.stable frame)
    provenFacts := ByteCellInvariant.retireFacts frame.rebinds state.provenFacts
    saved := state.saved.filter fun (site,value) =>
      outside site && ByteFrame.stableValue frame.rebinds value
    reads := filterSites outside state.reads
    samples := filterSites outside state.samples
    accesses := state.accesses.filter fun observation =>
      outside observation.site && stable observation.address
    guards := state.guards.filter fun guard => outside guard.site && stable guard.condition }

private def retireBlockBindings (sourceSize : Nat) (block : Graph.Block)
    (state : FlowState) : FlowState :=
  retireBindingsWith retireStack retainSites (blockBindingFrame sourceSize block) block.pc state

private theorem retireBlockBindings_eq (sourceSize : Nat) (block : Graph.Block) (state : FlowState) :
    retireBlockBindings sourceSize block state = retireBindingsWith retireStackReference
      (fun outside sites => sites.filter outside) (blockBindingFrame sourceSize block) block.pc state := by
  simp only [retireBlockBindings, retireBindingsWith, retireStack_eq, retainSites_eq]

/-- Normalize binding lifetime at the actual destination, before input
    equality and queue scheduling. Different retired histories must not keep
    re-enqueuing the same semantic input to a shared block. -/
private def bindArrivals (sourceSize : Nat) (block : Graph.Block)
    (arrived : List FlowState) : List FlowState :=
  match arrived with
  | [] => []
  | _ :: _ =>
    let frame := blockBindingFrame sourceSize block
    (arrived.map (retireBindingsWith retireStack retainSites frame block.pc)).eraseDups

/-- Every arrival uses the exact original frame and the same duplicate policy,
    including an empty batch. Its rebound set is shared for the whole batch. -/
private theorem bindArrivals_eq (sourceSize : Nat) (block : Graph.Block) (arrived : List FlowState) :
    bindArrivals sourceSize block arrived = (arrived.map (retireBlockBindings sourceSize block)).eraseDups := by
  cases arrived <;> rfl

private def regionHeap (state : FlowState) : Heap :=
  ⟨state.heap.segments ++ (ByteLoopRegions.currentHeap state.carriedRegions).segments⟩

private def regionFacts (ranges : CooperativeRange.Table) (state : FlowState)
    (slots : List ByteRegionPhi.Slot) (profile : Reading.Profile := .unrestricted) : List Fact :=
  let context := stateIndex ranges state
    ((slots.flatMap fun slot => [slot.start,slot.size]) ++
      (regionHeap state).segments.flatMap (fun segment =>
        segment.start :: segment.size :: segment.value.exprs))
  (ResourceFacts.extend profile context state.accesses).facts

/-- Re-express one current snapshot using actual available word samples.
    Heap coordinates, stored RHSs, stack values and path predicates move
    together. The equations are consumed in the old environment; no source
    word or entry parameter is rebound by this operation. The independent
    ByteCoordinates evaluator and heap theorems justify this same rewrite.

    Keeping this at region boundaries avoids changing ordinary scalar
    propagation just to obtain a physical name shared by several callers. -/
private def coordinateState (ranges : CooperativeRange.Table) (state : FlowState)
    (names : ByteCoordinates.Names) (profile : Reading.Profile) : FlowState :=
  let names := names.filter fun (_,site) => state.samples.contains site
  let facts := regionFacts ranges state [] profile
  let scalar := ByteCoordinates.scalar facts names
  let value := ByteCoordinates.value facts names
  {state with
    heap := ByteCoordinates.heap facts names state.heap
    carriedRegions := state.carriedRegions.map fun current =>
      {slot := {current.slot with start := scalar current.slot.start,size := scalar current.slot.size}
       value := value current.value}
    image := state.image.map fun image => ⟨value image.value⟩
    stack := state.stack.map scalar
    storage := state.storage.map fun (key,stored) => (scalar key,scalar stored)
    returnedWindows := state.returnedWindows.map fun window =>
      {window with
        start := scalar window.start
        capacity := scalar window.capacity
        lengths := window.lengths.map scalar}
    scalarNames := state.scalarNames.map fun (expression,site) => (scalar expression,site)
    readNames := state.readNames.map fun (expression,site) => (scalar expression,site)
    cells := state.cells.map (·.map scalar)
    provenFacts := ByteCellInvariant.mapFacts scalar state.provenFacts
    saved := state.saved.map fun (site,bytes) => (site,value bytes)
    accesses := state.accesses.map fun access => {access with address := scalar access.address}
    guards := state.guards.map fun guard => {guard with condition := scalar guard.condition}
    branch := state.branch.map fun branch => {branch with condition := scalar branch.condition}}

private def regionCoordinates (ranges : CooperativeRange.Table) (state : FlowState)
    (slots : List ByteRegionPhi.Slot) (profile : Reading.Profile)
    (cells : List ByteCellInvariant.Seed := []) : FlowState :=
  let sites := (slots.flatMap fun slot => ByteCoordinates.sites slot.start ++ ByteCoordinates.sites slot.size) ++
    cells.flatMap (fun seed => ByteCoordinates.sites seed.cell.address ++
      ByteCoordinates.sites seed.cell.predicate.expression)
  coordinateState ranges state (state.readNames.filter fun (_,site) => sites.contains site) profile

private structure ArrivalFailure where
  regions : List RegionRef := []
  cells : List ByteCellInvariant.Seed := []

/-- Freeze arguments before retiring either the destination's old scalar
    samples or its old region versions. The returned state denotes the fresh
    simultaneous parameters; `ByteRegionPhi.transfer` supplies the concrete
    evaluator and its memory bridge. A missing complete argument rejects the
    region attempt rather than replacing it with a physical-memory snapshot. -/
private def regionArrival (sourceSize : Nat) (ranges : CooperativeRange.Table)
    (slots : List ByteRegionPhi.Slot) (state : FlowState) (profile : Reading.Profile := .unrestricted)
    (cellParameters : List ByteCellInvariant.Seed := []) : Except ArrivalFailure FlowState := do
  if slots.isEmpty && cellParameters.isEmpty then return state
  let state := regionCoordinates ranges state slots profile cellParameters
  let facts := regionFacts ranges state slots profile
  let missing := slots.filter fun slot =>
    (ByteLoopRegions.source slot facts (regionHeap state)).isNone
  let lookup := fun site => (state.saved.find? (fun item => item.1 == site)).map (·.2)
  let missingCells := cellParameters.filter fun seed =>
    !ByteCellInvariant.available facts (regionHeap state) lookup state.cells seed.cell
  if !missing.isEmpty || !missingCells.isEmpty then
    throw {regions := missing.map (·.reference),cells := missingCells}
  let fresh := ByteLoopRegions.parameters slots
  let frame : ByteFrame.Frame := {
    sourceSize
    regionRebound := Std.HashSet.ofList (slots.map (·.reference))
    writes := some [] }
  return {state with
    heap := ⟨(cellParameters.filterMap (·.cell.segment?)) ++
      (ByteLoopRegions.currentHeap fresh).segments ++ (frame.projectHeap facts state.heap).segments⟩
    cells := (cellParameters.map (·.cell) ++ state.cells).eraseDups
    image := frame.projectImage state.image
    carriedRegions := fresh ++ state.carriedRegions.filter (ByteLoopRegions.stable frame)
    boundRegions := ((slots.map (·.reference)) ++
      state.boundRegions.filter (!frame.rebindsRegion ·)).eraseDups
    saved := state.saved.filter fun (_,value) =>
      ByteFrame.stableValueWith frame.rebinds frame.rebindsRegion value }

private def bindRegions (sourceSize : Nat) (ranges : CooperativeRange.Table)
    (block : Graph.Block) (slots : List ByteRegionPhi.Slot)
    (entryDepths : Std.HashMap Nat (List Nat)) (arrived : List FlowState)
    (profile : Reading.Profile := .unrestricted) (cells : List ByteCellInvariant.Seed := []) :
    Except ArrivalFailure (List FlowState) := do
  let selected := slots.filter (·.reference.header == block.pc)
  let selectedCells := cells.filter (·.header == block.pc)
  if selected.isEmpty && selectedCells.isEmpty then return bindArrivals sourceSize block arrived
  let mut result := []
  for state in arrived do
    let frozen ← regionArrival sourceSize ranges selected state profile selectedCells
    let normalized := retireBlockBindings sourceSize block frozen
    let mutableDepths := entryDepths.getD block.pc []
    -- This is an additional loss of scalar precision, never a fact imported
    -- from the first solve. Each name is the actual target entry parameter.
    let coordinateSites := (selected.flatMap fun slot =>
      ByteCoordinates.sites slot.start ++ ByteCoordinates.sites slot.size) ++
      selectedCells.flatMap (fun seed => ByteCoordinates.sites seed.cell.address ++
        ByteCoordinates.sites seed.cell.predicate.expression)
    let stack := normalized.stack.zipIdx.map fun (value,depth) =>
      -- The first solve may have generalized a depth merely because several
      -- callers used different expanded expressions. A real shared read can
      -- now identify that current value. Keep only that exact available
      -- source word; no baseline RHS or alleged invariant is imported. A
      -- changed backedge still intersects to the ordinary entry parameter.
      let namedCoordinate := match value with
        | .ref (.word site) => coordinateSites.contains site &&
          normalized.samples.contains site && normalized.readNames.any (fun (_,name) => name == site)
        | _ => false
      if mutableDepths.contains depth && !namedCoordinate then Expr.ref (.entry block.pc depth) else value
    result := {normalized with stack} :: result
  return result.reverse.eraseDups

/-- Reverse finishing ranks process acyclic dependencies before their users.
    Queue order is only a performance choice; every outgoing edge is still
    rechecked by the independent final closure pass. -/
private def enqueueByRank (cuts : Schedule.CutPlan) (node : Nat) : List Nat → List Nat
  | [] => [node]
  | first :: rest =>
      if cuts.rank node ≤ cuts.rank first then node :: first :: rest
      else first :: enqueueByRank cuts node rest

private abbrev TransferOutput (Publication : Type) :=
  List FlowState × Publication × List (List PathGuard × FlowPlan)

private def projectTransfer {α β : Type} (project : α → β)
    (result : TransferOutput α) : TransferOutput β :=
  (result.1,project result.2.1,result.2.2)

private def refusedOutputs (states : List FlowState) : List FlowState :=
  states.map fun state =>
    {state with
      heap := {}
      carriedRegions := []
      boundRegions := []
      entryScopes := []
      image := none
      storage := []
      scalarNames := []
      readNames := []
      cells := []
      provenFacts := []
      saved := []
      reads := []
      samples := []
      accesses := []
      branch := none
      jump := none
      unknownExit := true}

/-- The original transfer loop is shared by eager and deferred publications.
    Only the publication value is parameterized: local instruction transfer,
    macro rejection, mandatory merge refusal and outgoing states stay here. -/
private def transferWithUsing {Publication : Type} (empty : Publication)
    (merge : List (List PathGuard × FlowPlan) → Option Publication)
    (localTransfer : Graph.Block → FlowState → FlowState × FlowPlan)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (block : Graph.Block)
    (summary : Option MemoryByteLoops.Summary) (states : List FlowState) :
    TransferOutput Publication := Id.run do
  if states.isEmpty then return ([],empty,[])
  let unknownExit := refusedOutputs states
  let mut results : List (FlowState × FlowPlan) := []
  for state in states do
    if let some summary := summary then
      let some result := summarize ranges profile summary state | return (unknownExit,empty,states.map fun state => (state.guards,{}))
      results := results ++ [result]
    else results := results ++ [localTransfer block state]
  let guarded := states.zip results |>.map fun (input,(_,claims)) => (input.guards,claims)
  let some plan := merge guarded | return (unknownExit,empty,states.map fun state => (state.guards,{}))
  return (results.map (·.1),plan,guarded)

private def transferWith (localTransfer : Graph.Block → FlowState → FlowState × FlowPlan)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (block : Graph.Block) (summary : Option MemoryByteLoops.Summary) (states : List FlowState) :
    TransferOutput FlowPlan :=
  transferWithUsing {} mergePlans localTransfer ranges profile block summary states

private def projectForInStep {α β : Type} (project : α → β) : ForInStep α → ForInStep β
  | .done value => .done (project value)
  | .yield value => .yield (project value)

private theorem forIn_project {α β γ : Type} (items : List α)
    (left : α → β → Id (ForInStep β)) (right : α → γ → Id (ForInStep γ))
    (project : β → γ)
    (same : ∀ item current, projectForInStep project (left item current) = right item (project current))
    (initial : β) :
    project (forIn (m := Id) items initial left) = forIn (m := Id) items (project initial) right := by
  induction items generalizing initial with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.forIn_cons]
    have current := same first initial
    cases found : left first initial with
    | done next =>
      simp only [found,projectForInStep] at current
      simp only [← current,pure,Bind.bind]
    | yield next =>
      simp only [found,projectForInStep] at current
      simpa only [found,← current,pure,Bind.bind] using ih next

/-- Projection commutes with the actual transfer producer for every block,
    summary, local transfer, state list and publication implementation. Both
    early macro refusals and final merge refusals are included in the result. -/
private theorem transferWithUsing_project {α β : Type} (empty : α) (otherEmpty : β)
    (merge : List (List PathGuard × FlowPlan) → Option α)
    (otherMerge : List (List PathGuard × FlowPlan) → Option β)
    (localTransfer : Graph.Block → FlowState → FlowState × FlowPlan)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (block : Graph.Block) (summary : Option MemoryByteLoops.Summary) (states : List FlowState)
    (project : α → β) (emptySame : project empty = otherEmpty)
    (mergeSame : ∀ plans, (merge plans).map project = otherMerge plans) :
    projectTransfer project
      (transferWithUsing empty merge localTransfer ranges profile block summary states) =
    transferWithUsing otherEmpty otherMerge localTransfer ranges profile block summary states := by
  unfold transferWithUsing
  split
  · simp only [projectTransfer,Id.run,pure,emptySame]
  · simp only [Id.run,pure,Bind.bind]
    let unknownExit := refusedOutputs states
    let emptyParts := states.map fun state => (state.guards,({} : FlowPlan))
    let bodyLeft : FlowState → (Option (TransferOutput α) × List (FlowState × FlowPlan)) →
        Id (ForInStep (Option (TransferOutput α) × List (FlowState × FlowPlan))) :=
      fun state current =>
        match summary with
        | some selected =>
          match summarize ranges profile selected state with
          | some result => .yield (none,current.2 ++ [result])
          | _ => .done (some (unknownExit,empty,emptyParts),current.2)
        | _ => .yield (none,current.2 ++ [localTransfer block state])
    let bodyRight : FlowState → (Option (TransferOutput β) × List (FlowState × FlowPlan)) →
        Id (ForInStep (Option (TransferOutput β) × List (FlowState × FlowPlan))) :=
      fun state current =>
        match summary with
        | some selected =>
          match summarize ranges profile selected state with
          | some result => .yield (none,current.2 ++ [result])
          | _ => .done (some (unknownExit,otherEmpty,emptyParts),current.2)
        | _ => .yield (none,current.2 ++ [localTransfer block state])
    let projectLoop := fun (current : Option (TransferOutput α) × List (FlowState × FlowPlan)) =>
      (current.1.map (projectTransfer project),current.2)
    have loopSame := forIn_project states bodyLeft bodyRight projectLoop
      (by
        intro state current
        cases summary with
        | none => rfl
        | some selected =>
          cases found : summarize ranges profile selected state <;>
            simp [bodyLeft,bodyRight,projectLoop,projectForInStep,projectTransfer,found,emptySame])
      (none,[])
    change projectLoop (forIn (m := Id) states (none,[]) bodyLeft) =
      forIn (m := Id) states (none,[]) bodyRight at loopSame
    rw [← loopSame]
    generalize final : forIn (m := Id) states (none,[]) bodyLeft = result
    obtain ⟨previous,results⟩ := result
    cases previous with
    | some value => rfl
    | none =>
      cases merged : merge (states.zip results |>.map fun (input,(_,claims)) => (input.guards,claims)) <;>
        simp [projectLoop,projectTransfer,← mergeSame,merged,emptySame]

/-- Refusal is eager. Only the optional merged publication is delayed, so a
    missing capture, call result or loop definition cannot enter the queue. -/
private def deferredMerge (plans : List (List PathGuard × FlowPlan)) : Option (Thunk FlowPlan) :=
  if mandatoryMergeCheck plans then some ⟨fun _ => (mergePlans plans).getD {}⟩ else none

private theorem deferredMerge_force (plans : List (List PathGuard × FlowPlan)) :
    (deferredMerge plans).map Thunk.get = mergePlans plans := by
  rw [deferredMerge,mandatoryMergeCheck_eq]
  cases found : mergePlans plans <;> rfl

private theorem ordinaryTransferLoop {Publication : Type} (states : List FlowState)
    (localTransfer : FlowState → FlowState × FlowPlan) (initial : List (FlowState × FlowPlan)) :
    forIn (m := Id) states ((none : Option (TransferOutput Publication)),initial)
        (fun state current => .yield (none,current.2 ++ [localTransfer state])) =
      (none,initial ++ states.map localTransfer) := by
  induction states generalizing initial with
  | nil => simp [pure]
  | cons first rest ih =>
    rw [List.forIn_cons]
    simpa [Bind.bind,List.append_assoc] using ih (initial ++ [localTransfer first])

private def ordinaryOutputs (localTransfer : FlowState → FlowState × FlowPlan)
    (states : List FlowState) : List FlowState :=
  if states.isEmpty then [] else
    let results := states.map localTransfer
    let guarded := states.zip results |>.map fun result => (result.1.guards,result.2.2)
    if mandatoryMergeCheck guarded then results.map Prod.fst else refusedOutputs states

/-- For an ordinary block, the transfer loop cannot exit during the local
    instruction stage. The mandatory definition check still decides whether
    the original unknown exits are needed. -/
private theorem ordinaryOutputs_eq (localTransfer : Graph.Block → FlowState → FlowState × FlowPlan)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (block : Graph.Block) (states : List FlowState) :
    ordinaryOutputs (localTransfer block) states =
      (transferWithUsing (Thunk.pure {}) deferredMerge localTransfer
        ranges profile block none states).1 := by
  unfold ordinaryOutputs transferWithUsing
  split
  · rfl
  · simp only [Id.run,pure,Bind.bind]
    rw [ordinaryTransferLoop (Publication := Thunk FlowPlan) states (localTransfer block) []]
    simp only [List.nil_append,deferredMerge]
    split <;> rfl

private theorem zipCore (states : List FlowState) (results : List (FlowState × FlowPlan)) :
    (states.zip (results.map fun result => (result.1,result.2.transferCore)) |>.map
      (fun result => (result.1.guards,result.2.2))) =
      (states.zip results |>.map (fun result => (result.1.guards,result.2.2))).map guardedTransferCore := by
  induction states generalizing results with
  | nil => simp
  | cons state rest ih =>
    cases results with
    | nil => simp
    | cons result more =>
      simp only [List.map_cons,List.zip_cons_cons,guardedTransferCore,List.cons.injEq,true_and]
      exact ih more

/-- Dropping optional per-PC publications commutes with the outgoing-state
    projection for every input list, including mandatory merge refusals. -/
private theorem ordinaryOutputs_core (light full : FlowState → FlowState × FlowPlan)
    (same : ∀ state, light state = ((full state).1,(full state).2.transferCore))
    (states : List FlowState) : ordinaryOutputs light states = ordinaryOutputs full states := by
  have mapped : states.map light = (states.map full).map (fun result => (result.1,result.2.transferCore)) := by
    simp only [List.map_map,Function.comp_def]
    exact List.map_congr_left fun state _ => same state
  unfold ordinaryOutputs
  dsimp only
  rw [mapped,zipCore,mandatoryMergeCheck_transferCore]
  simp only [List.map_map,Function.comp_def]


private def ordinaryLocal (localTransfer : FlowState → FlowState × FlowPlan)
    (states : List FlowState) : List FlowState × List (List PathGuard × FlowPlan) :=
  if states.isEmpty then ([],[]) else
    let results := states.map localTransfer
    let guarded := states.zip results |>.map fun result => (result.1.guards,result.2.2)
    if mandatoryMergeCheck guarded then (results.map Prod.fst,guarded)
    else (refusedOutputs states,states.map fun state => (state.guards,{}))

private theorem ordinaryLocal_after (run : FlowState → FlowState × FlowPlan) (states : List FlowState) :
    (ordinaryLocal run states).1 = ordinaryOutputs run states := by
  unfold ordinaryLocal ordinaryOutputs
  split
  · rfl
  · dsimp only
    split <;> rfl

private theorem ordinaryLocal_parts_eq (run : Graph.Block → FlowState → FlowState × FlowPlan)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile) (block : Graph.Block)
    (states : List FlowState) :
    (ordinaryLocal (run block) states).2 =
      (transferWithUsing (Thunk.pure {}) deferredMerge run ranges profile block none states).2.2 := by
  unfold ordinaryLocal transferWithUsing
  split
  · rfl
  · simp only [Id.run,pure,Bind.bind]
    rw [ordinaryTransferLoop (Publication := Thunk FlowPlan) states (run block) []]
    simp only [List.nil_append,deferredMerge]
    split <;> rfl

private theorem ordinaryLocal_coreParts (light full : FlowState → FlowState × FlowPlan)
    (same : ∀ state, light state = ((full state).1,(full state).2.transferCore))
    (states : List FlowState) :
    (ordinaryLocal light states).2 = (ordinaryLocal full states).2.map guardedTransferCore := by
  have mapped : states.map light = (states.map full).map (fun result => (result.1,result.2.transferCore)) := by
    simp only [List.map_map,Function.comp_def]
    exact List.map_congr_left fun state _ => same state
  unfold ordinaryLocal
  split
  · rfl
  · dsimp only
    rw [mapped,zipCore,mandatoryMergeCheck_transferCore]
    split
    · rfl
    · simp only [List.map_map,Function.comp_def,guardedTransferCore]
      rfl

private theorem mandatoryMergeCheck_validation (parts : List (List PathGuard × FlowPlan)) :
    mandatoryMergeCheck (parts.map guardedValidationCore) = mandatoryMergeCheck parts := by
  have nested : (parts.map guardedValidationCore).map guardedTransferCore =
      parts.map guardedTransferCore := by
    simp only [List.map_map,Function.comp_def,guardedTransferCore,guardedValidationCore]
    rfl
  rw [← mandatoryMergeCheck_transferCore (parts.map guardedValidationCore),
    nested,mandatoryMergeCheck_transferCore]

private theorem zipValidation (states : List FlowState) (results : List (FlowState × FlowPlan)) :
    (states.zip (results.map fun result => (result.1,result.2.validationCore)) |>.map
      (fun result => (result.1.guards,result.2.2))) =
      (states.zip results |>.map (fun result => (result.1.guards,result.2.2))).map guardedValidationCore := by
  induction states generalizing results with
  | nil => simp
  | cons state rest ih =>
    cases results with
    | nil => simp
    | cons result more =>
      simp only [List.map_cons,List.zip_cons_cons,guardedValidationCore,List.cons.injEq,true_and]
      exact ih more

private theorem ordinaryLocal_validation (light full : FlowState → FlowState × FlowPlan)
    (same : ∀ state, light state = ((full state).1,(full state).2.validationCore))
    (states : List FlowState) :
    ordinaryLocal light states =
      let original := ordinaryLocal full states
      (original.1,original.2.map guardedValidationCore) := by
  have mapped : states.map light = (states.map full).map (fun result => (result.1,result.2.validationCore)) := by
    simp only [List.map_map,Function.comp_def]
    exact List.map_congr_left fun state _ => same state
  unfold ordinaryLocal
  split
  · rfl
  · dsimp only
    rw [mapped,zipValidation,mandatoryMergeCheck_validation]
    split
    · simp only [List.map_map,Function.comp_def]
    · simp only [List.map_map,Function.comp_def,guardedValidationCore]
      rfl

private theorem validationParts_transferCore (parts : List (List PathGuard × FlowPlan)) :
    (parts.map guardedValidationCore).map guardedTransferCore = parts.map guardedTransferCore := by
  simp only [List.map_map,Function.comp_def,guardedTransferCore,guardedValidationCore]
  rfl


/-- A rejected candidate still checks each physical block's mandatory
    publications, in its original order. The projection commutes with appending
    all contexts for repeated physical PCs, and preserves the budget charge. -/
private theorem guardedCore_append (left right : List (List PathGuard × FlowPlan)) :
    left.map guardedTransferCore ++ right.map guardedTransferCore =
      (left ++ right).map guardedTransferCore :=
  (List.map_append ..).symm

private def physicalPublication (discard : Bool) (parts : List (List PathGuard × FlowPlan)) :
    Option FlowPlan :=
  if discard then if mandatoryMergeCheck parts then some {} else none else mergePlans parts

private theorem physicalPublication_discard (parts : List (List PathGuard × FlowPlan)) :
    (physicalPublication true (parts.map guardedTransferCore)).isSome = (mergePlans parts).isSome := by
  rw [physicalPublication,ite_eq_left rfl,mandatoryMergeCheck_transferCore,mandatoryMergeCheck_eq]
  cases mergePlans parts <;> rfl


private def transferDeferred (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block)
    (summary : Option MemoryByteLoops.Summary) (states : List FlowState) :
    TransferOutput (Thunk FlowPlan) :=
  transferWithUsing (Thunk.pure {}) deferredMerge (transferBlock source ranges profile)
    ranges profile block summary states

private def transferReference (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block)
    (summary : Option MemoryByteLoops.Summary) (states : List FlowState) :
    List FlowState × FlowPlan × List (List PathGuard × FlowPlan) :=
  transferWith (transferBlockReference source ranges profile) ranges profile block summary states

private def transfer (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block)
    (summary : Option MemoryByteLoops.Summary) (states : List FlowState) :
    List FlowState × FlowPlan × List (List PathGuard × FlowPlan) :=
  transferWith (transferBlock source ranges profile) ranges profile block summary states

/-- Forcing the production result reproduces every component of the eager
    reference, including state effects, fallback claims and guarded raw parts. -/
private theorem transferDeferred_force_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block)
    (summary : Option MemoryByteLoops.Summary) (states : List FlowState) :
    projectTransfer Thunk.get (transferDeferred source ranges profile block summary states) =
      transfer source ranges profile block summary states := by
  exact transferWithUsing_project (Thunk.pure {}) {} deferredMerge mergePlans
    (transferBlock source ranges profile) ranges profile block summary states
    Thunk.get rfl deferredMerge_force

/-- The production transfer is exactly the pre-prefix transfer, including
    all refusal paths, plan fields, state effects and physical publications.
    Memo entries and final closure checks continue to use this same result. -/
private theorem transfer_prefix_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (block : Graph.Block)
    (summary : Option MemoryByteLoops.Summary) (states : List FlowState) :
    transfer source ranges profile block summary states =
      transferReference source ranges profile block summary states := by
  have localSame : transferBlock source ranges profile =
      transferBlockReference source ranges profile := by
    funext block input
    exact transferBlock_eq source ranges profile block input
  unfold transfer transferReference
  rw [localSame]

/-- A complete source block key. These analysis-only comparison functions
    leave the public SSA/Graph data declarations unchanged. -/
private def blockKey (block : Graph.Block) :
    Nat × Nat × Array Line × Nat × Nat × List Ref :=
  (block.pc,block.nextPC,block.lines,block.exitStack.block,
    block.exitStack.skipped,block.exitStack.words)

private def blockFromKey (key : Nat × Nat × Array Line × Nat × Nat × List Ref) : Graph.Block :=
  ⟨key.1,key.2.1,key.2.2.1,⟨key.2.2.2.1,key.2.2.2.2.1,key.2.2.2.2.2⟩⟩

private def blockDecEq (left right : Graph.Block) : Decidable (left = right) :=
  if same : blockKey left = blockKey right then
    isTrue (congrArg blockFromKey same)
  else isFalse (fun sameBlock => same (congrArg blockKey sameBlock))

/-- A node repeatedly passes the same immutable source block to its transfer
    memo. Avoid rebuilding and walking its complete key when that object is
    shared; a distinct block retains the original six-field comparison. -/
private instance : DecidableEq Graph.Block := fun left right =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) left right fun _ => blockDecEq left right

private theorem sharedBlockDecEq_eq (left right : Graph.Block) :
    (inferInstance : DecidableEq Graph.Block) left right = blockDecEq left right :=
  Subsingleton.elim _ _

/-- Transfer consumes exactly this immutable block, optional summary and full
    incoming state list. The node ID also separates distinct control contexts.
    Region-slot selection belongs to incoming/join; every effect it has on a
    local transfer is already present in these actual incoming states. -/
private structure TransferRequest where
  node : Nat
  block : Graph.Block
  summary : Option MemoryByteLoops.Summary
  states : List FlowState
  deriving DecidableEq

private def TransferRequest.run (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (request : TransferRequest) :
    TransferOutput (Thunk FlowPlan) :=
  transferDeferred source ranges profile request.block request.summary request.states

/-- On an ordinary destination there is no region or cell parameter to
    initialize. Its edge result depends on the routing predicates, source
    size, destination block, and complete ordered predecessor outputs. -/
private structure OrdinaryArrival where
  sourceSize : Nat
  block : Graph.Block
  outputs : List FlowState
  deriving DecidableEq

private def OrdinaryArrival.run (ranges : CooperativeRange.Table) (request : OrdinaryArrival) :
    List FlowState :=
  bindArrivals request.sourceSize request.block
    (request.outputs.filterMap (arriving ranges · request.block.pc))

private theorem bindRegions_ordinary (sourceSize : Nat) (ranges : CooperativeRange.Table)
    (block : Graph.Block) (slots : List ByteRegionPhi.Slot) (depths : Std.HashMap Nat (List Nat))
    (states : List FlowState) (profile : Reading.Profile) (cells : List ByteCellInvariant.Seed)
    (noRegions : slots.filter (·.reference.header == block.pc) = [])
    (noCells : cells.filter (·.header == block.pc) = []) :
    bindRegions sourceSize ranges block slots depths states profile cells =
      .ok (bindArrivals sourceSize block states) := by
  simp [bindRegions,noRegions,noCells,pure,Except.pure]


/-- Histories are indexed by node for routing. Every returned value is indexed
    again by the complete requested block, optional summary and input states.
    Failure to match a retained version always runs the original transfer. -/
private def findTransferVersion {Result : TransferRequest → Type} (request : TransferRequest) :
    List ((key : TransferRequest) × Result key) → Option (Result request)
  | [] => none
  | version :: older =>
    if same : version.1 = request then some (same ▸ version.2)
    else findTransferVersion request older

/-- A speculative transfer carries the exact propagation result and a suspended
    complete result for closure. Both equalities refer to this specific
    request and to the same source, refinement table, and reading profile. -/
private structure TransferReplay (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (request : TransferRequest) where
  deferredFull : Bool
  after : List FlowState
  coreParts : Thunk (List (List PathGuard × FlowPlan))
  validationParts : Thunk (List (List PathGuard × FlowPlan))
  full : Thunk (TransferOutput (Thunk FlowPlan))
  after_eq : after = (request.run source ranges profile).1
  coreParts_eq : coreParts.get = (request.run source ranges profile).2.2.map guardedTransferCore
  validationParts_eq : validationParts.get = (request.run source ranges profile).2.2.map guardedValidationCore
  full_eq : full.get = request.run source ranges profile


private inductive LocalView where
  | full | core | validation
  deriving DecidableEq, Hashable

private def LocalView.apply (view : LocalView) (result : FlowState × FlowPlan) : FlowState × FlowPlan :=
  match view with
  | .full => result
  | .core => (result.1,result.2.transferCore)
  | .validation => (result.1,result.2.validationCore)

private structure LocalRequest where
  view : LocalView
  block : Graph.Block
  input : FlowState
  deriving DecidableEq

private def LocalRequest.run (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (request : LocalRequest) : FlowState × FlowPlan :=
  request.view.apply (transferBlock source ranges profile request.block request.input)

/-- The signature is inexpensive and only selects a bucket. Exact block,
    complete state and requested projection are compared before every hit. -/
private def LocalRequest.bucket (request : LocalRequest) : UInt64 :=
  hash (request.block.pc,request.view,request.input.guards,request.input.stack.head?)

private abbrev LocalCache (source : ByteArray) (ranges : CooperativeRange.Table) (profile : Reading.Profile) :=
  Std.HashMap UInt64 (List (CertifiedCache.Entry (LocalRequest.run source ranges profile)))


/-- The compute type fixes the source, complete scalar range table and reading
    profile for one analyze invocation. A later domain round or profile starts
    from an empty memo; it cannot reuse a result under different premises. -/
private structure TransferMemo (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) where
  blocks : Std.HashMap Nat (List ((key : TransferRequest) × TransferReplay source ranges profile key)) := {}
  guards : GuardMemo ranges := {}
  locals : LocalCache source ranges profile := {}
  sawPhysicalRejection : Bool := false
  arrivals : Std.HashMap (Nat × Nat) (CertifiedCache.Entry (OrdinaryArrival.run ranges)) := {}

/-- Select the prefix only for the input state's own ordered path predicates.
    The original query remains in effect even if a transfer subsequently
    changes that list. -/
private def transferBlockCached (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (memo : GuardMemo ranges) (block : Graph.Block) (input : FlowState) :
    FlowState × FlowPlan :=
  let entry := match memo.get? input.guards with
    | some found => found
    | none => GuardEvaluation.prepare ranges input.guards
  transferBlockWith (preparedQuery ranges input.guards entry.prepared) source ranges profile block input

private theorem transferBlockCached_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (memo : GuardMemo ranges) :
    transferBlockCached source ranges profile memo = transferBlock source ranges profile := by
  funext block input
  simp only [transferBlockCached,transferBlock,preparedQuery_eq]

private def TransferRequest.runCached (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (memo : GuardMemo ranges) (request : TransferRequest) :
    TransferOutput (Thunk FlowPlan) :=
  transferWithUsing (Thunk.pure {}) deferredMerge (transferBlockCached source ranges profile memo)
    ranges profile request.block request.summary request.states

private theorem TransferRequest.runCached_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (memo : GuardMemo ranges) (request : TransferRequest) :
    request.runCached source ranges profile memo = request.run source ranges profile := by
  rw [TransferRequest.runCached,transferBlockCached_eq]
  rfl

private def transferBlockCoreCached (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (memo : GuardMemo ranges) (block : Graph.Block) (input : FlowState) :
    FlowState × FlowPlan :=
  let entry := match memo.get? input.guards with
    | some found => found
    | none => GuardEvaluation.prepare ranges input.guards
  transferBlockCoreWith (preparedQuery ranges input.guards entry.prepared) source ranges profile block input

private theorem transferBlockCoreCached_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (memo : GuardMemo ranges) (block : Graph.Block) (input : FlowState) :
    transferBlockCoreCached source ranges profile memo block input =
      let full := transferBlockCached source ranges profile memo block input
      (full.1,full.2.transferCore) :=
  transferBlockCoreWith_eq _ source ranges profile block input

private def transferBlockValidationCached (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (memo : GuardMemo ranges) (block : Graph.Block) (input : FlowState) :
    FlowState × FlowPlan :=
  let entry := match memo.get? input.guards with
    | some found => found
    | none => GuardEvaluation.prepare ranges input.guards
  transferBlockValidationWith (preparedQuery ranges input.guards entry.prepared) source ranges profile block input

private theorem transferBlockValidationCached_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (memo : GuardMemo ranges) (block : Graph.Block) (input : FlowState) :
    transferBlockValidationCached source ranges profile memo block input =
      let full := transferBlockCached source ranges profile memo block input
      (full.1,full.2.validationCore) :=
  transferBlockValidationWith_eq _ source ranges profile block input

private def findLocal (source : ByteArray) (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (request : LocalRequest) : List (CertifiedCache.Entry (LocalRequest.run source ranges profile)) →
      Option { result // result = request.run source ranges profile }
  | [] => none
  | entry :: rest =>
    if same : entry.input = request then
      some ⟨entry.result,entry.correct.trans (congrArg _ same)⟩
    else findLocal source ranges profile request rest

private def runLocal (source : ByteArray) (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (guards : GuardMemo ranges) (request : LocalRequest) :
    { result // result = request.run source ranges profile } :=
  let block := request.block
  let state := request.input
  have same := congrFun (congrFun (transferBlockCached_eq source ranges profile guards) block) state
  match view : request.view with
  | .full => ⟨transferBlockCached source ranges profile guards block state,by
      simpa only [LocalRequest.run,view,LocalView.apply] using same⟩
  | .core => ⟨transferBlockCoreCached source ranges profile guards block state,by
      simp only [LocalRequest.run,view,LocalView.apply,transferBlockCoreCached_eq,same,block,state]⟩
  | .validation => ⟨transferBlockValidationCached source ranges profile guards block state,by
      simp only [LocalRequest.run,view,LocalView.apply,transferBlockValidationCached_eq,same,block,state]⟩

private def resolveLocal (source : ByteArray) (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (guards : GuardMemo ranges) (request : LocalRequest) (cache : LocalCache source ranges profile) :
    { result // result = request.run source ranges profile } × LocalCache source ranges profile :=
  let bucket := request.bucket
  let previous := cache.getD bucket []
  match findLocal source ranges profile request previous with
  | some found => (found,cache)
  | none =>
    let result := runLocal source ranges profile guards request
    let entry : CertifiedCache.Entry (LocalRequest.run source ranges profile) :=
      ⟨request,result.val,result.property⟩
    (result,cache.insert bucket (entry :: previous.take 15))

/-- Resolve alternatives independently, then restore their original input
    order. In particular a previously seen alternative from another context
    cannot replace any differently guarded state in the group merge. -/
private def resolveLocalList (source : ByteArray) (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (guards : GuardMemo ranges) (view : LocalView) (block : Graph.Block) :
    (inputs : List FlowState) → LocalCache source ranges profile →
      { results // results = inputs.map fun input => (LocalRequest.mk view block input).run source ranges profile } ×
        LocalCache source ranges profile
  | [],cache => (⟨[],rfl⟩,cache)
  | head :: tail,cache =>
    let one := resolveLocal source ranges profile guards ⟨view,block,head⟩ cache
    let more := resolveLocalList source ranges profile guards view block tail one.2
    (⟨one.1.val :: more.1.val,by rw [one.1.property,more.1.property,List.map_cons]⟩,more.2)

private def collectedLocal (states : List FlowState) (results : List (FlowState × FlowPlan)) :
    List FlowState × List (List PathGuard × FlowPlan) :=
  if states.isEmpty then ([],[]) else
    let guarded := states.zip results |>.map fun result => (result.1.guards,result.2.2)
    if mandatoryMergeCheck guarded then (results.map Prod.fst,guarded)
    else (refusedOutputs states,states.map fun state => (state.guards,{}))

private def collectedFull (states : List FlowState) (results : List (FlowState × FlowPlan)) :
    TransferOutput (Thunk FlowPlan) := Id.run do
  if states.isEmpty then return ([],Thunk.pure {},[])
  let guarded := states.zip results |>.map fun (input,(_,claims)) => (input.guards,claims)
  let some plan := deferredMerge guarded | return (refusedOutputs states,Thunk.pure {},states.map fun state => (state.guards,{}))
  return (results.map (·.1),plan,guarded)

private theorem collectedFull_eq (run : Graph.Block → FlowState → FlowState × FlowPlan)
    (ranges : CooperativeRange.Table) (profile : Reading.Profile) (block : Graph.Block) (states : List FlowState) :
    collectedFull states (states.map (run block)) =
      transferWithUsing (Thunk.pure {}) deferredMerge run ranges profile block none states := by
  unfold collectedFull transferWithUsing
  split
  · rfl
  · simp only [Id.run,pure,Bind.bind]
    rw [ordinaryTransferLoop (Publication := Thunk FlowPlan) states (run block) []]
    simp only [List.nil_append]
    let guarded := (states.zip (states.map (run block))).map fun (input,(_,claims)) => (input.guards,claims)
    cases deferredMerge guarded <;> rfl


private def TransferRequest.validated (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (guards : GuardMemo ranges) (request : TransferRequest)
    (ordinary : request.summary = none) : TransferReplay source ranges profile request :=
  let block := request.block
  let calculated := ordinaryLocal (transferBlockValidationCached source ranges profile guards block) request.states
  let original := ordinaryLocal (transferBlockCached source ranges profile guards block) request.states
  have projected : calculated = (original.1,original.2.map guardedValidationCore) :=
    ordinaryLocal_validation _ _ (transferBlockValidationCached_eq source ranges profile guards block) request.states
  have after : calculated.1 = (request.run source ranges profile).1 := by
    rw [projected]
    change (ordinaryLocal _ _).1 = _
    rw [ordinaryLocal_after,ordinaryOutputs_eq _ ranges profile block request.states,
      ← request.runCached_eq source ranges profile guards]
    simp only [TransferRequest.runCached,ordinary,block]
  have valid : calculated.2 = (request.run source ranges profile).2.2.map guardedValidationCore := by
    rw [projected]
    change (ordinaryLocal _ _).2.map guardedValidationCore = _
    rw [ordinaryLocal_parts_eq _ ranges profile block request.states,
      ← request.runCached_eq source ranges profile guards]
    simp only [TransferRequest.runCached,ordinary,block]
  {deferredFull := true,after := calculated.1,coreParts := ⟨fun _ => calculated.2.map guardedTransferCore⟩,
   validationParts := Thunk.pure calculated.2,full := ⟨fun _ => request.run source ranges profile⟩,
   after_eq := after,coreParts_eq := (congrArg (List.map guardedTransferCore) valid).trans (validationParts_transferCore _),
   validationParts_eq := valid,full_eq := rfl}


private def TransferRequest.replay (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (guards : GuardMemo ranges) (speculative validate : Bool)
    (request : TransferRequest) : TransferReplay source ranges profile request :=
  if validator : validate && request.summary.isNone then
    request.validated source ranges profile guards (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp validator).2)
  else if ordinary : speculative && request.summary.isNone then
    let computed := ordinaryLocal (transferBlockCoreCached source ranges profile guards request.block) request.states
    -- Closing a previously speculative entry recomputes its *full* local parts.
    -- Capturing the request alone avoids retaining prior versions of the guard table.
    {deferredFull := true,after := computed.1,coreParts := Thunk.pure computed.2,
     validationParts := ⟨fun _ => (request.run source ranges profile).2.2.map guardedValidationCore⟩,
     validationParts_eq := rfl,full := ⟨fun _ => request.run source ranges profile⟩,full_eq := rfl,
     coreParts_eq := by
      have absent : request.summary = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ordinary).2
      change (ordinaryLocal _ _).2 = _
      rw [ordinaryLocal_coreParts _ _ (transferBlockCoreCached_eq source ranges profile guards request.block),
        ordinaryLocal_parts_eq _ ranges profile request.block request.states,
        ← request.runCached_eq source ranges profile guards]
      simp only [TransferRequest.runCached,absent],
     after_eq := by
      have absent : request.summary = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ordinary).2
      change (ordinaryLocal _ _).1 = _
      rw [ordinaryLocal_after]
      rw [ordinaryOutputs_core _ _ (transferBlockCoreCached_eq source ranges profile guards request.block),
        ordinaryOutputs_eq _ ranges profile request.block request.states,← request.runCached_eq source ranges profile guards]
      simp only [TransferRequest.runCached,absent]}
  else
    let full := request.runCached source ranges profile guards
    let same := request.runCached_eq source ranges profile guards
    {deferredFull := false,after := full.1,coreParts := ⟨fun _ => full.2.2.map guardedTransferCore⟩,
      validationParts := ⟨fun _ => full.2.2.map guardedValidationCore⟩,
      validationParts_eq := congrArg (fun answer => answer.2.2.map guardedValidationCore) same,full := Thunk.pure full,
      after_eq := congrArg Prod.fst same,
      coreParts_eq := congrArg (fun answer => answer.2.2.map guardedTransferCore) same,
      full_eq := same}

private def guardLocalView : LocalView → (List PathGuard × FlowPlan) → (List PathGuard × FlowPlan)
  | .full => id
  | .core => guardedTransferCore
  | .validation => guardedValidationCore

private theorem collectProjection (view : LocalView) (run : FlowState → FlowState × FlowPlan)
    (states : List FlowState) :
    collectedLocal states (states.map fun input => view.apply (run input)) =
      let original := ordinaryLocal run states
      (original.1,original.2.map (guardLocalView view)) := by
  cases view with
  | full =>
    simp only [LocalView.apply,guardLocalView,List.map_id_fun,id_eq]
    rfl
  | core =>
    let light := fun state => ((run state).1,(run state).2.transferCore)
    change ordinaryLocal light states = (_, _)
    apply Prod.ext
    · change (ordinaryLocal light states).1 = (ordinaryLocal run states).1
      rw [ordinaryLocal_after,ordinaryLocal_after]
      exact ordinaryOutputs_core light run (fun _ => rfl) states
    · exact ordinaryLocal_coreParts light run (fun _ => rfl) states
  | validation =>
    exact ordinaryLocal_validation _ run (fun _ => rfl) states

private def TransferRequest.fromLocal (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (request : TransferRequest) (ordinary : request.summary = none) (view : LocalView)
    (results : { rows // rows = request.states.map fun input =>
      (LocalRequest.mk view request.block input).run source ranges profile }) :
    TransferReplay source ranges profile request :=
  let inputs := request.states
  let block := request.block
  let groupRows := fun _ : Unit => collectedLocal inputs results.val
  let reference := transferBlock source ranges profile
  have grouped : groupRows () = ((ordinaryLocal (reference block) inputs).1,
        (ordinaryLocal (reference block) inputs).2.map (guardLocalView view)) := by
    change collectedLocal _ _ = _
    rw [results.property]
    exact collectProjection view (reference block) inputs
  have after : (groupRows ()).1 = (request.run source ranges profile).1 := by
    rw [grouped]
    change (ordinaryLocal _ _).1 = _
    rw [ordinaryLocal_after,ordinaryOutputs_eq _ ranges profile block inputs]
    simp only [TransferRequest.run,transferDeferred,ordinary,reference,block,inputs]
  have raw : (groupRows ()).2 = (request.run source ranges profile).2.2.map (guardLocalView view) := by
    rw [grouped]
    change (ordinaryLocal _ _).2.map _ = _
    rw [ordinaryLocal_parts_eq _ ranges profile block inputs]
    simp only [TransferRequest.run,transferDeferred,ordinary,reference,block,inputs]
  match exactView : view with
  | .full =>
    let assembled := collectedFull inputs results.val
    have same : assembled = request.run source ranges profile := by
      change collectedFull _ _ = _
      rw [results.property]
      simp only [LocalRequest.run,LocalView.apply]
      rw [collectedFull_eq (transferBlock source ranges profile) ranges profile block inputs]
      simp only [TransferRequest.run,transferDeferred,ordinary,block,inputs]
    {deferredFull := false,after := assembled.1,coreParts := ⟨fun _ => assembled.2.2.map guardedTransferCore⟩,
     validationParts := ⟨fun _ => assembled.2.2.map guardedValidationCore⟩,full := Thunk.pure assembled,
     after_eq := congrArg Prod.fst same,full_eq := same,
     coreParts_eq := congrArg (fun answer => answer.2.2.map guardedTransferCore) same,
     validationParts_eq := congrArg (fun answer => answer.2.2.map guardedValidationCore) same}
  | .core =>
    let rows := groupRows ()
    {deferredFull := true,after := rows.1,coreParts := Thunk.pure rows.2,
     validationParts := ⟨fun _ => (request.run source ranges profile).2.2.map guardedValidationCore⟩,
     full := ⟨fun _ => request.run source ranges profile⟩,after_eq := after,
     coreParts_eq := by
       change rows.2 = _
       simpa only [exactView,guardLocalView] using raw,
     validationParts_eq := rfl,full_eq := rfl}
  | .validation =>
    let rows := groupRows ()
    have same : rows.2 = (request.run source ranges profile).2.2.map guardedValidationCore := by
      simpa only [exactView,guardLocalView] using raw
    {deferredFull := true,after := rows.1,coreParts := ⟨fun _ => rows.2.map guardedTransferCore⟩,
     validationParts := Thunk.pure rows.2,full := ⟨fun _ => request.run source ranges profile⟩,
     after_eq := after,coreParts_eq := (congrArg (List.map guardedTransferCore) same).trans (validationParts_transferCore _),
     validationParts_eq := same,full_eq := rfl}

private def replayLocally (source : ByteArray) (ranges : CooperativeRange.Table) (profile : Reading.Profile)
    (guards : GuardMemo ranges) (speculative validate : Bool) (request : TransferRequest)
    (cache : LocalCache source ranges profile) :
    TransferReplay source ranges profile request × LocalCache source ranges profile :=
  if ordinary : request.summary = none then
    let view := if validate then LocalView.validation else if speculative then .core else .full
    let resolved := resolveLocalList source ranges profile guards view request.block request.states cache
    (request.fromLocal source ranges profile ordinary view resolved.1,resolved.2)
  else (request.replay source ranges profile guards speculative validate,cache)


/-- Revisited loop headers can overwrite an earlier request that a later
    retry needs again. Bound each node to six distinct versions, retaining
    the original comparison and the full equality certificate for every hit. -/
private def runTransfer (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (speculative validate : Bool) (request : TransferRequest) :
    StateM (TransferMemo source ranges profile) (TransferReplay source ranges profile request) :=
  modifyGet fun (memo : TransferMemo source ranges profile) =>
    let versions := memo.blocks.getD request.node []
    match findTransferVersion request versions with
    | some result => (result,memo)
    | none =>
      let guards := if request.summary.isSome then memo.guards else
        request.states.foldl (fun acc state => (resolveGuard ranges state.guards acc).2) memo.guards
      let resolved := replayLocally source ranges profile guards speculative validate request memo.locals
      let versions := ⟨request,resolved.1⟩ :: versions.take 5
      (resolved.1,{memo with blocks := memo.blocks.insert request.node versions,guards,locals := resolved.2})

private theorem runTransfer_after (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (speculative validate : Bool) (request : TransferRequest)
    (memo : TransferMemo source ranges profile) :
    ((runTransfer source ranges profile speculative validate request).run memo).1.after =
      (request.run source ranges profile).1 :=
  ((runTransfer source ranges profile speculative validate request).run memo).1.after_eq

private theorem runTransfer_full (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (speculative validate : Bool) (request : TransferRequest)
    (memo : TransferMemo source ranges profile) :
    ((runTransfer source ranges profile speculative validate request).run memo).1.full.get =
      request.run source ranges profile :=
  ((runTransfer source ranges profile speculative validate request).run memo).1.full_eq

private def replaceTransferVersion {Result : TransferRequest → Type} (request : TransferRequest)
    (result : Result request) :
    List ((key : TransferRequest) × Result key) → List ((key : TransferRequest) × Result key)
  | [] => []
  | first :: rest =>
    if first.1 = request then ⟨request,result⟩ :: rest
    else first :: replaceTransferVersion request result rest

/-- A transfer kept for speculative propagation is materialized only if a
    closing block actually needs its optional publications. Use the current
    guard memo here, then replace the exact version so a later closure reuses
    that full result without storing old guard-table snapshots. -/
private def closeTransfer (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (request : TransferRequest)
    (entry : TransferReplay source ranges profile request) :
    StateM (TransferMemo source ranges profile) { result // result = request.run source ranges profile } :=
  if entry.deferredFull then
    modifyGet fun (memo : TransferMemo source ranges profile) =>
      let resolved := replayLocally source ranges profile memo.guards false false request memo.locals
      let full := resolved.1
      let old := memo.blocks.getD request.node []
      let versions := replaceTransferVersion request full old
      (⟨full.full.get,full.full_eq⟩,{memo with blocks := memo.blocks.insert request.node versions,locals := resolved.2})
  else pure ⟨entry.full.get,entry.full_eq⟩

private theorem closeTransfer_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (request : TransferRequest)
    (entry : TransferReplay source ranges profile request) (memo : TransferMemo source ranges profile) :
    ((closeTransfer source ranges profile request entry).run memo).1.val = request.run source ranges profile :=
  ((closeTransfer source ranges profile request entry).run memo).1.property


private def enterBlockChecked (sourceSize : Nat) (ranges : CooperativeRange.Table)
    (block : Graph.Block) (slots : List ByteRegionPhi.Slot) (depths : Std.HashMap Nat (List Nat))
    (states : List FlowState) (profile : Reading.Profile) (cells : List ByteCellInvariant.Seed)
    (edge : Nat × Nat) {source : ByteArray} : StateM (TransferMemo source ranges profile)
    { result // result = bindRegions sourceSize ranges block slots depths
      (states.filterMap (arriving ranges · block.pc)) profile cells } :=
  modifyGet fun (memo : TransferMemo source ranges profile) =>
    let withParameters := fun _ : Unit =>
      let routed := cachedArrivals ranges block.pc states memo.guards
      (⟨bindRegions sourceSize ranges block slots depths routed.1 profile cells,
        congrArg (fun parts => bindRegions sourceSize ranges block slots depths parts profile cells)
          (cachedArrivals_eq ranges block.pc states memo.guards)⟩,{memo with guards := routed.2})
    if noRegions : slots.filter (·.reference.header == block.pc) = [] then
      if noCells : cells.filter (·.header == block.pc) = [] then
        let request : OrdinaryArrival := ⟨sourceSize,block,states⟩
        let ordinary := bindRegions_ordinary sourceSize ranges block slots depths
          (states.filterMap (arriving ranges · block.pc)) profile cells noRegions noCells
        let miss := fun _ : Unit =>
          let routed := cachedArrivals ranges block.pc states memo.guards
          let entry : CertifiedCache.Entry (OrdinaryArrival.run ranges) :=
            ⟨request,bindArrivals sourceSize block routed.1,
              congrArg (bindArrivals sourceSize block) (cachedArrivals_eq ranges block.pc states memo.guards)⟩
          (⟨.ok entry.result,(congrArg Except.ok entry.correct).trans ordinary.symm⟩,
            {memo with guards := routed.2,arrivals := memo.arrivals.insert edge entry})
        match memo.arrivals[edge]? with
        | some previous =>
          if same : previous.input = request then
            (⟨.ok previous.result,
              (congrArg Except.ok (previous.correct.trans (congrArg _ same))).trans ordinary.symm⟩,memo)
          else miss ()
        | none => miss ()
      else withParameters ()
    else withParameters ()

/-- The edge pair routes to a bounded cache bucket. Only a complete
    input equality proof can select a cached ordinary arrival. Parameterized
    destinations still run their original full argument and retirement checks. -/
private def enterBlock (sourceSize : Nat) (ranges : CooperativeRange.Table)
    (block : Graph.Block) (slots : List ByteRegionPhi.Slot) (depths : Std.HashMap Nat (List Nat))
    (states : List FlowState) (profile : Reading.Profile) (cells : List ByteCellInvariant.Seed)
    (edge : Nat × Nat) {source : ByteArray} :
    StateM (TransferMemo source ranges profile) (Except ArrivalFailure (List FlowState)) :=
  fun memo =>
    let (result,next) := (enterBlockChecked sourceSize ranges block slots depths states profile cells edge).run memo
    (result.val,next)

/-- For every bucket and complete old cache, the actual edge entering the
    production solver equals the original filter-map, binding and check. -/
private theorem enterBlock_result (sourceSize : Nat) (ranges : CooperativeRange.Table)
    (block : Graph.Block) (slots : List ByteRegionPhi.Slot) (depths : Std.HashMap Nat (List Nat))
    (states : List FlowState) (profile : Reading.Profile) (cells : List ByteCellInvariant.Seed)
    (edge : Nat × Nat) {source : ByteArray} (memo : TransferMemo source ranges profile) :
    ((enterBlock sourceSize ranges block slots depths states profile cells edge).run memo).1 =
      bindRegions sourceSize ranges block slots depths
        (states.filterMap (arriving ranges · block.pc)) profile cells :=
  ((enterBlockChecked sourceSize ranges block slots depths states profile cells edge).run memo).1.property


private theorem replayTransfer_eq (source : ByteArray) (ranges : CooperativeRange.Table)
    (profile : Reading.Profile) (request : TransferRequest)
    (previous : Option (CertifiedCache.Entry (TransferRequest.run source ranges profile))) :
    projectTransfer Thunk.get
      (CertifiedCache.resolve (TransferRequest.run source ranges profile) request previous).result =
      transfer source ranges profile request.block request.summary request.states := by
  rw [CertifiedCache.resolve_result]
  exact transferDeferred_force_eq source ranges profile request.block request.summary request.states

private def loopCount : Region → Nat
  | .payloadCases _ body | .single _ body => loopCount body
  | .postLoop _ body => 1 + loopCount body
  | .seq a b | .diamond _ _ a b => loopCount a + loopCount b
  | .preLoop _ _ _ body => 1 + loopCount body
  | _ => 0

private def appendPlan (all part : FlowPlan) : FlowPlan :=
  {all with
    normalizationLimited := all.normalizationLimited || part.normalizationLimited
    consumers := part.consumers.fold (fun result pc value => result.insert pc value) all.consumers
    loads := part.loads.fold (fun result pc value => result.insert pc value) all.loads
    captures := part.captures.fold (fun result pc value => result.insert pc value) all.captures
    accessArgs := part.accessArgs.fold (fun result pc args => result.insert pc args) all.accessArgs
    callResults := part.callResults.fold (fun result pc value => result.insert pc value) all.callResults
    returnDataSizes := part.returnDataSizes.fold (fun result pc value => result.insert pc value) all.returnDataSizes
    scalarAliases := part.scalarAliases.fold
      (fun result pc value => result.insert pc value) all.scalarAliases
    scalarNames := part.scalarNames.fold
      (fun result pc names => result.insert pc names) all.scalarNames
    scalarBounds := part.scalarBounds.fold
      (fun result pc bound => result.insert pc bound) all.scalarBounds
    commonFacts := part.commonFacts.fold
      (fun result pc facts => result.insert pc facts) all.commonFacts
    availableReads := part.availableReads.fold
      (fun result pc reads => result.insert pc reads) all.availableReads
    availableSamples := part.availableSamples.fold
      (fun result pc samples => result.insert pc samples) all.availableSamples
    availableCaptures := part.availableCaptures.fold
      (fun result pc captures => result.insert pc captures) all.availableCaptures
    availableRegions := part.availableRegions.fold
      (fun result pc regions => result.insert pc regions) all.availableRegions
    availableAccesses := part.availableAccesses.fold
      (fun result pc accesses => result.insert pc accesses) all.availableAccesses
    availablePaths := part.availablePaths.fold
      (fun result pc paths => result.insert pc paths) all.availablePaths
    writes := part.writes.fold (fun result pc => result.insert pc) all.writes
    loops := part.loops.fold (fun result pc summary => result.insert pc summary) all.loops}

private def appendValidationPlan (all part : FlowPlan) : FlowPlan :=
  (appendPlan all part).validationCore

private theorem appendValidationPlan_eq (all part : FlowPlan) :
    appendValidationPlan all.validationCore part.validationCore =
      (appendPlan all part).validationCore := rfl

private def normalizePublished (plan : FlowPlan) (spent : Nat) : FlowPlan :=
  let simplifyValues (values : Std.HashMap Nat Value) : Std.HashMap Nat Value × Bool :=
    values.fold (fun (normalized,limited) pc value =>
      let first := ByteNormalize.normalizeReport value
      let named := ScalarNames.value (plan.scalarNames.getD pc []) (first.accepted value)
      -- Choosing a shared scalar name can make two byte alternatives equal.
      -- Close that new expression before liveness sees its dependencies.
      let last := ByteNormalize.normalizeReport named
      (normalized.insert pc (last.accepted named),limited || !first.stable || !last.stable)) ({},false)
  let (captures,captureLimited) := simplifyValues plan.captures
  let (consumers,consumerLimited) := simplifyValues plan.consumers
  let (loads,loadLimited) := simplifyValues plan.loads
  let normalizationLimited := plan.normalizationLimited || captureLimited || consumerLimited || loadLimited
  retainCaptures {plan with
    closed := true
    analysisCost := spent
    normalizationLimited
    captures,consumers,loads}

private theorem normalizePublished_validation (plan : FlowPlan) (spent : Nat)
    (noRegions : plan.regionPhis = []) :
    (normalizePublished plan.validationCore spent).validationCore =
      (normalizePublished plan spent).validationCore := by
  cases plan
  dsimp only at noRegions
  subst_vars
  rfl

private theorem unavailable_empty_of_closed_roots (values : List (Nat × Value))
    (available : Nat → Value → Bool)
    (closed : values.all (fun (_,v) => v.regionRefs.all ([] : List RegionRef).contains) = true) :
    values.flatMap (fun pair => if available pair.1 pair.2 then [] else pair.2.regionRefs) = [] := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
    rcases first with ⟨pc,v⟩
    simp only [List.all_cons,Bool.and_eq_true] at closed
    have empty : v.regionRefs = [] := by
      cases h : v.regionRefs with
      | nil => rfl
      | cons _ _ => simp [h] at closed
    simp only [List.flatMap_cons,empty,ite_self,List.nil_append,ih closed.2]

/-- Discover only coordinates from the first closed solve. No byte RHS is
    carried from this pass into the second solve. Every physical context of
    the same header contributes its actual external predecessor states. -/
private def discoverRegionSlots (sourceSize : Nat) (ranges : CooperativeRange.Table)
    (blocks : Array Graph.Block) (graph : Schedule.Graph) (cuts : Schedule.CutPlan)
    (components : Array (Option Nat)) (frames : Std.HashMap Nat ByteFrame.Frame)
    (outputs : Array (Option (List FlowState))) (profile : Reading.Profile := .unrestricted) :
    List ByteRegionPhi.Slot × List ByteCellInvariant.Seed := Id.run do
  let headers := ((blocks.toList.zipIdx).filterMap fun (block,id) =>
    if block.pc != 0 && cuts.cutsAt id then some block.pc else none).eraseDups
  let mut result := []
  let mut cellResult := []
  for header in headers do
    let mut frame : ByteFrame.Frame := {sourceSize,writes := some []}
    let mut incomingStates : List FlowState := []
    let mut covered := true
    for (block,id) in blocks.toList.zipIdx do
      if block.pc != header then continue
      let component := (components[id]?).join
      if let some component := component then
        if let some current := frames[component]? then
          frame := {frame with
            rebound := current.rebound.fold (fun refs pc => refs.insert pc) frame.rebound
            writes := do return (← frame.writes) ++ (← current.writes)}
        else covered := false
      for predecessor in graph.predecessors[id]?.getD [] do
        if component.isSome && (components[predecessor]?).join == component then continue
        for state in (outputs[predecessor]?.join).getD [] do
          if let some incoming := arriving ranges state header then
            incomingStates := incoming :: incomingStates
    if covered then
      let currentStates := incomingStates.reverse.map fun incoming =>
        coordinateState ranges incoming (ByteCoordinates.stable frame incoming.readNames) profile
      let alternatives := currentStates.map fun current =>
        (regionFacts ranges current [] profile,regionHeap current)
      result := result ++ ByteLoopRegions.candidates frame header alternatives
      if let some first := currentStates.head? then
        let facts := regionFacts ranges first [] profile
        let mut proposed : List ByteCellInvariant.Cell := []
        for segment in (regionHeap first).segments do
          if segment.size != numeral 32 || frame.keeps facts segment then continue
          let some word := scalarValue first.saved 8 segment.value | continue
          if !ByteFrame.stableExpr frame.rebinds word ||
              !ByteFrame.stableExpr frame.rebinds segment.start ||
              !ByteQuery.scalarTotal word || !ByteQuery.scalarTotal segment.start then continue
          let exact : ByteCellInvariant.Cell := ⟨segment.start,.equal word⟩
          proposed := proposed ++ [exact]
          if profile == .evm64 then
            proposed := proposed ++ [⟨segment.start,.between word (Reading.Resources.memoryLimit-1)⟩]
        let accepted := proposed.eraseDups.filter fun cell =>
          currentStates.all fun current =>
            ByteCellInvariant.check (regionFacts ranges current [] profile) (regionHeap current)
              (fun site => (current.saved.find? (fun item => item.1 == site)).map (·.2)) cell
        cellResult := cellResult ++ ((accepted.take 12).zipIdx.map fun (cell,ordinal) => ⟨header,ordinal,cell⟩)
  return (result,cellResult)

private def availablePath (state : FlowState) : AvailablePath := {
  conditions := state.guards.map fun guard => (guard.condition,guard.taken)
  captures := state.saved.map (·.1)
  reads := state.reads
  samples := state.samples
  regions := state.boundRegions }

/-- This supplemental gate checks only the independent region namespace.
    Scalar/source/capture obligations retain their existing checks. Lazy
    choices refine each arm's facts before requiring its version, so a
    branch-local region never becomes globally available at the parent. -/
private def regionsAvailable (facts : List Fact) (common : List RegionRef)
    (paths : List AvailablePath) (value : Value) : Bool :=
  Reading.ValueAvailability.check (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun facts reference => common.contains reference ||
      AvailablePath.permits facts paths (fun path => path.regions.contains reference)) facts value

private def publishedDefinitions (plan : FlowPlan) : ByteDefinitions.Published :=
  let edgeValues := plan.regionPhis.flatMap fun phi =>
    phi.incoming.map fun edge => (edge.source,edge.value)
  {consumers := plan.consumers.toList ++ edgeValues
   loads := plan.loads.toList
   captures := plan.captures.toList
   calls := plan.callResults.toList.map fun (pc,result) =>
     (pc,result.outputOffset,result.outputCapacity)
   returnDataSizes := plan.returnDataSizes.toList}

/-- The three checks are evaluated in the production order. The payload carries every
    region named by a failed availability check in its original first occurrence order. -/
private def publicationFailure (source : ByteArray) (lines : Array Line) (plan : FlowPlan) :
    Option (String × List RegionRef) := Id.run do
  let published := publishedDefinitions plan
  if !ByteDefinitions.definitionsClosed source lines published then
    return some ("published byte definitions are not closed",[])
  let bound := plan.regionPhis.map (·.slot.reference)
  if !(published.roots.all fun (_,value) => value.regionRefs.all bound.contains) then
    return some ("published region definitions are not closed",[])
  let unavailable := (plan.consumers.toList ++ plan.loads.toList ++ plan.captures.toList).flatMap
    fun (pc,value) => if regionsAvailable (plan.commonFacts.getD pc [])
      (plan.availableRegions.getD pc []) (plan.availablePaths.getD pc []) value then []
      else value.regionRefs
  if !unavailable.isEmpty then
    return some ("region binding unavailable at a published byte checkpoint",unavailable.eraseDups)
  return none

private def validationFailure (source : ByteArray) (lines : Array Line) (plan : FlowPlan) :
    Option (String × List RegionRef) := Id.run do
  let published := publishedDefinitions plan
  if !ByteDefinitions.definitionsClosed source lines published then
    return some ("published byte definitions are not closed",[])
  if !(published.roots.all fun (_,value) => value.regionRefs.all ([] : List RegionRef).contains) then
    return some ("published region definitions are not closed",[])
  return none

private theorem definitions_validation (plan : FlowPlan) (empty : plan.regionPhis = []) :
    publishedDefinitions plan.validationCore = publishedDefinitions plan := by
  simp only [publishedDefinitions,FlowPlan.validationCore,empty,List.flatMap_nil,List.append_nil]

private theorem validationFailure_eq (source : ByteArray) (lines : Array Line) (plan : FlowPlan)
    (empty : plan.regionPhis = []) :
    validationFailure source lines plan.validationCore = publicationFailure source lines plan := by
  dsimp only [validationFailure,publicationFailure,Id.run,pure]
  rw [definitions_validation plan empty, empty]
  have without : ([] : List RegionPhiPlan).map (·.slot.reference) = [] := rfl
  rw [without]
  split
  · rfl
  split
  · rfl
  rename_i closed
  have roots : (plan.consumers.toList ++ plan.loads.toList ++ plan.captures.toList).all
      (fun (_,v) => v.regionRefs.all ([] : List RegionRef).contains) = true := by
    simpa [ByteDefinitions.Published.roots,publishedDefinitions,empty] using closed
  let available (pc : Nat) (value : Value) := regionsAvailable (plan.commonFacts.getD pc [])
    (plan.availableRegions.getD pc []) (plan.availablePaths.getD pc []) value
  rw [unavailable_empty_of_closed_roots _ available roots]
  rfl

private theorem normalized_no_regions (plan : FlowPlan) (spent : Nat) (empty : plan.regionPhis = []) :
    (normalizePublished plan spent).regionPhis = [] := by
  cases plan
  dsimp only at empty
  subst_vars
  rfl

/-- The validated baseline retains both refusal strings, including the independent
    definition check. The full fallback can be published from the original inputs. -/
private theorem normalized_validationFailure_eq (source : ByteArray) (lines : Array Line)
    (plan : FlowPlan) (spent : Nat) (empty : plan.regionPhis = []) :
    validationFailure source lines (normalizePublished plan.validationCore spent).validationCore =
      publicationFailure source lines (normalizePublished plan spent) := by
  rw [normalizePublished_validation plan spent empty]
  exact validationFailure_eq _ _ _ (normalized_no_regions plan spent empty)

/-- The original physical publication checks, kept in their original order after
    normalization and capture pruning. Every refusal preserves its original diagnostic. -/
private def finishPublication (source : ByteArray) (lines : Array Line) (processed spent : Nat)
    (plan : FlowPlan) : FlowPlan := Id.run do
  let edgeValues := plan.regionPhis.flatMap fun phi =>
    phi.incoming.map fun edge => (edge.source,edge.value)
  let published : ByteDefinitions.Published := {
    consumers := plan.consumers.toList ++ edgeValues
    loads := plan.loads.toList
    captures := plan.captures.toList
    calls := plan.callResults.toList.map fun (pc,result) =>
      (pc,result.outputOffset,result.outputCapacity)
    returnDataSizes := plan.returnDataSizes.toList }
  if !ByteDefinitions.definitionsClosed source lines published then
    return {
      complete := false,processed,analysisCost := spent
      failure := some "published byte definitions are not closed"}
  let bound := plan.regionPhis.map (·.slot.reference)
  if !(published.roots.all fun (_,value) => value.regionRefs.all bound.contains) then
    return {
      complete := false,processed,analysisCost := spent
      failure := some "published region definitions are not closed"}
  let unavailable := (plan.consumers.toList ++ plan.loads.toList ++ plan.captures.toList).flatMap
    fun (pc,value) => if regionsAvailable (plan.commonFacts.getD pc [])
      (plan.availableRegions.getD pc []) (plan.availablePaths.getD pc []) value then []
      else value.regionRefs
  if !unavailable.isEmpty then return {
    complete := false,processed,analysisCost := spent
    regionRejected := unavailable.eraseDups
    failure := some "region binding unavailable at a published byte checkpoint"}
  return plan

private def publicationRefusal (processed spent : Nat) (message : String) (regions : List RegionRef) :
    FlowPlan :=
  {complete := false,processed,analysisCost := spent,regionRejected := regions,failure := some message}

private theorem finishPublication_eq (source : ByteArray) (lines : Array Line) (processed spent : Nat)
    (plan : FlowPlan) :
    finishPublication source lines processed spent plan =
      match publicationFailure source lines plan with
      | none => plan
      | some (message,regions) => publicationRefusal processed spent message regions := by
  unfold finishPublication publicationFailure publishedDefinitions
  dsimp only [Id.run,pure]
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-- The full postprocessing result and every failed baseline return use the same
    definition and region checks. Replaying the full plan is only needed to obtain
    its published fields when the validated baseline itself is returned. -/
private theorem finishPublication_validation_eq (source : ByteArray) (lines : Array Line)
    (processed spent : Nat) (plan : FlowPlan) (empty : plan.regionPhis = []) :
    finishPublication source lines processed spent (normalizePublished plan spent) =
      match validationFailure source lines (normalizePublished plan.validationCore spent).validationCore with
      | none => normalizePublished plan spent
      | some (message,regions) => publicationRefusal processed spent message regions := by
  rw [normalized_validationFailure_eq source lines plan spent empty,finishPublication_eq]

/-- Merge physical edge arguments only after closure recomputed every RHS
    in its own final predecessor state. A single source edge may represent
    several contexts, but an unexpressible choice rejects that slot rather
    than selecting one context's array as the common incoming value. -/
private def publishRegionPhis (ranges : CooperativeRange.Table)
    (slots : List ByteRegionPhi.Slot) (blocks : Array Graph.Block) (graph : Schedule.Graph)
    (outputs : Array (Option (List FlowState)))
    (macros : Std.HashMap Nat MemoryByteLoops.Summary) (profile : Reading.Profile := .unrestricted)
    (cells : List ByteCellInvariant.Seed := []) :
    Except (List RegionRef) (List RegionPhiPlan) := do
  let mut result : List RegionPhiPlan := []
  for slot in slots do
    let mut grouped : Std.HashMap Nat (List FlowState) := {}
    for (block,id) in blocks.toList.zipIdx do
      if block.pc != slot.reference.header then continue
      for predecessor in graph.predecessors[id]?.getD [] do
        let some origin := blocks[predecessor]? | throw [slot.reference]
        -- A collapsed copy macro's logical exit is not necessarily its
        -- physical header terminator. Until that completion checkpoint has
        -- an explicit edge interface, it cannot supply a normal source edge.
        if macros.contains origin.pc then throw [slot.reference]
        let some last := origin.lines.back? | throw [slot.reference]
        let states := (((outputs[predecessor]?.join).getD []).filterMap
          (arriving ranges · block.pc)).map fun state =>
            regionCoordinates ranges state [slot] profile (cells.filter (·.header == slot.reference.header))
        if states.isEmpty then continue
        grouped := grouped.insert last.pc ((grouped.getD last.pc []) ++ states)
    let mut incoming : List RegionEdgeValue := []
    for (source,states) in grouped.toList.mergeSort (fun a b => a.1 < b.1) do
      let mut choices := []
      let mut factLists := []
      for state in states do
        let facts := regionFacts ranges state [slot] profile
        let some argument := ByteLoopRegions.source slot facts (regionHeap state)
          | throw [slot.reference]
        choices := choices ++ [(state.guards,argument.source.value)]
        factLists := factLists ++ [facts]
      let some value := chooseValue 33 choices | throw [slot.reference]
      let facts := (factLists.head?.getD []).filter fun fact =>
        factLists.all (·.contains fact)
      let regions := ((states.head?).map (·.boundRegions) |>.getD []).filter fun reference =>
        states.all (fun state => state.boundRegions.contains reference)
      -- Evaluation pads an absent region binding with zero bytes. Definition
      -- existence and a matching length therefore cannot prove initialization.
      -- Every selected old-edge version must actually be available.
      let paths := (states.map availablePath).eraseDups
      if !regionsAvailable facts regions paths value then throw [slot.reference]
      let entries := ((states.head?).map (·.entryScopes) |>.getD []).filter fun site =>
        states.all (fun state => state.entryScopes.contains site)
      incoming := incoming ++ [{
        source,value,facts,regions,entries
        paths}]
    if incoming.isEmpty then throw [slot.reference]
    result := result ++ [{slot := slot,incoming := incoming}]
  return result

/-- The complete immutable control preparation for one source/certificate,
    budget and context mode. Region and cell proposals do not participate in
    these checks; their per-attempt frames and all closure work remain below.
    `spent` is the original logical charge, replayed on every solver attempt
    even when this preparation is reused. -/
private structure PreparedControl where
  image : Graph.Image
  summaries : Std.HashMap Nat MemoryByteLoops.Summary
  contextual : Option ByteControl.Data
  blocks : Array Graph.Block
  graph : Schedule.Graph
  components : Array (Option Nat)
  cuts : Schedule.CutPlan
  cyclic : Array Bool
  entry : Option Nat
  spent : Nat

/-- A source/graph rejection or the valid empty-source answer is a complete
    early result. Keeping it alongside successful preparation preserves every
    original failure flag and charged budget, including failures before a
    dependency queue exists. -/
private inductive ControlPreparation where
  | done (plan : FlowPlan)
  | ready (control : PreparedControl)

private def ControlPreparation.run {m : Type → Type} [Pure m]
    (preparation : ControlPreparation) (next : PreparedControl → m FlowPlan) : m FlowPlan :=
  match preparation with
  | .done plan => pure plan
  | .ready control => next control

/-- This is the original source admission and graph-preparation path. In
    particular, the checked ByteControl result remains the single context
    entry point; reuse cannot substitute a graph with fewer source edges.
    The variable scalar refinement table, region slots and cell seeds are
    deliberately absent from the input because this prefix never reads them. -/
private def prepareControl (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan) (budget : Nat) (useContexts : Bool) :
    ControlPreparation := Id.run do
  if lines.size > budget then return .done {complete := false,failure := some "source admission or summary budget"}
  if lines[0]?.any (·.pc != 0) then return .done {complete := false,failure := some "source admission or summary budget"}
  let encoded : ByteArray := ⟨(lines.toList.flatMap (·.instruction.encode)).toArray⟩
  if encoded != source then return .done {complete := false,failure := some "source admission or summary budget"}
  let some layout := tree.encode 0 | return .done {complete := false,failure := some "source admission or summary budget"}
  if layout.ops != lines.map (·.instruction) then return .done {complete := false,failure := some "source admission or summary budget"}
  let img := Graph.index source (lines.map (·.instruction)).toList
  if img.blocks.flatMap (·.lines) != lines then return .done {complete := false,failure := some "source admission or summary budget"}
  if ranges.any (fun p => !(p.matchesBody (IR.Body.compile (IR.Code.compile source) p.fork))) then
    return .done {complete := false,failure := some "source admission or summary budget"}
  -- Empty input has no transfer work, but still belongs to this exact source,
  -- SSA sequence and layout. An empty claim must not certify mismatched input.
  if lines.isEmpty then return .done {closed := true}
  let summaryCost := lines.size*(loopCount tree+1)
  if summaryCost > budget then return .done {complete := false,failure := some "source admission or summary budget"}
  let mut spent := summaryCost
  if let some range := ranges then
    for destinations in range.edges do
      spent := spent+1
      if spent > budget then return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
      for _ in destinations do
        spent := spent+1
        if spent > budget then return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
  let mut successors := Array.replicate img.blocks.size ([] : List Nat)
  for (block,id) in img.blocks.toList.zipIdx do
    if ranges.isNone then
      let dynamicJump := block.lines.back?.any (fun line =>
        line.instruction.opcode == 0x56 || line.instruction.opcode == 0x57) && block.literal?.isNone
      let maximum := if dynamicJump then img.sortedLabels.size+1 else 2
      if spent+maximum > budget then return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
    let next := blockSuccessors img block ranges
    spent := spent+next.length+1
    if spent > budget then return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
    successors := successors.set! id next
  let some rawGraph := Schedule.build successors | return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
  let summaries := MemoryByteLoops.analyze tree source lines ranges
  spent := spent+summaries.size*(img.blocks.size+rawGraph.edges+1)
  if spent > budget then return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
  let mut byHeader : Std.HashMap Nat MemoryByteLoops.Summary := {}
  let mut owner : Array (Option Nat) := Array.replicate img.blocks.size none
  for summary in summaries do
    let some header := img.blockIndex[summary.header]? | continue
    let some exit := img.blockIndex[summary.exitPC]? | continue
    if summary.header ≥ summary.exitPC then continue
    let inside := fun id => (img.blocks[id]?).any fun block =>
      summary.header ≤ block.pc && block.pc < summary.exitPC
    let members := (List.range img.blocks.size).filter inside
    if members.any (fun id => (owner[id]?.join).isSome) then continue
    -- Recheck the macro's physical boundary against the same complete CFG
    -- used by the content solver. No outside edge may enter its interior and
    -- no internal edge may escape anywhere except the declared exit.
    if !(members.all fun id =>
        (id == header || (rawGraph.predecessors[id]?.getD []).all inside) &&
        (rawGraph.successors[id]?.getD []).all (fun target => inside target || target == exit)) then
      continue
    let incoming := (rawGraph.predecessors[header]?.getD []).filter (!inside ·)
    if !(incoming.length == 1 && incoming.any (fun id =>
        (img.blocks[id]?.bind (·.lines.back?)).any (·.pc == summary.entryPC))) then continue
    byHeader := byHeader.insert summary.header summary
    for id in members do owner := owner.set! id (some header)
  -- Keep the complete range-certificate keys through shared helpers. The
  -- physical macro checks above still apply, but never manufacture routes
  -- between two distinct helper invocations.
  let contextual := if useContexts then ranges.bind fun range =>
    (ByteControl.build range img (budget-spent)).map (·.toData) else none
  let blockOptions := contextual.map (fun data => data.nodes.mapM fun node => img.blocks[node.block]?)
    |>.getD (some img.blocks)
  let some blocks := blockOptions | return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
  let physical := contextual.map (fun data => data.nodes.map (·.block))
    |>.getD (Array.range img.blocks.size)
  let controlEntry := contextual.map (·.entry) <|> img.blockIndex[0]?
  let routing := contextual.map (·.successors) |>.getD successors
  spent := spent+(contextual.map (·.processed)).getD 0
  successors := routing
  for (block,id) in blocks.toList.zipIdx do
    if let some summary := byHeader[block.pc]? then
      let some macroPlan := ByteControlMacro.build blocks routing id
        summary.header summary.exitPC (budget-spent) | return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
      spent := spent+macroPlan.processed
      successors := successors.set! id macroPlan.exits
    else if (owner[physical[id]!]?).join.isSome then successors := successors.set! id []
  let some graph := Schedule.build successors | return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
  spent := spent+10*blocks.size+7*graph.edges+1
  if spent > budget then return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
  let some components := Schedule.componentIds graph | return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
  -- Failure of a traversal or its per-edge certificate publishes no claims.
  -- In particular, an unverified proposed header never suppresses retirement.
  let some cuts := Schedule.feedbackCuts graph | return .done {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
  let cyclic := components.map Option.isSome
  return .ready {
    image := img
    summaries := byHeader
    contextual,blocks,graph,components,cuts,cyclic
    entry := controlEntry
    spent }

/-- Solve source-bound byte-content equations with a real dependency queue.

    `none` is bottom: no execution has contributed to that block yet. A reached
    block with `heap=[]` and `image=none` is instead unknown content. Ordinary
    edges propagate regardless of PC order. Checked loop shapes become macro
    edges; their value checks either produce an exact summary or an unknown
    exit. Ordinary cyclic components retain local facts between checked
    feedback cuts. Every dynamic revisit must cross a cut, which preserves
    only write-disjoint regions and captured inputs that cannot be rebound
    inside that component. Local dynamic samples are retired in every binding
    space; a physical PC never identifies values from two iterations.

    Every local claim is computed from the final inputs. A separate closure
    pass replays transfers (or reuses a certified result for exactly the same
    inputs) and checks every propagated edge before publication;
    an exhausted budget or an unclosed dependency returns no byte claims. This
    operational checker is distinct from a proof connecting the whole frontend
    and printed text to concrete EVM execution. -/
private def analyzePrepared (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan) (budget : Nat)
    (refinements : CooperativeRange.Table) (useContexts : Bool)
    (preparation : ControlPreparation)
    (regionSlots : List ByteRegionPhi.Slot := [])
    (entryDepths : Std.HashMap Nat (List Nat) := {})
    (profile : Reading.Profile := .unrestricted) (cellSeeds : List ByteCellInvariant.Seed := [])
    (validateBaseline : Bool := false) :
    StateM (TransferMemo source refinements profile) FlowPlan :=
  preparation.run fun control => do
  let img := control.image
  let byHeader := control.summaries
  -- Choose representation only. Both transfer paths return the same outgoing
  -- states and the same checked guarded publications for every exact request.
  let speculative := !cellSeeds.isEmpty || (!regionSlots.isEmpty && !(← get).sawPhysicalRejection)
  let contextual := control.contextual
  let validate := validateBaseline && contextual.isSome && regionSlots.isEmpty && cellSeeds.isEmpty
  let blocks := control.blocks
  let graph := control.graph
  let components := control.components
  let cuts := control.cuts
  let cyclic := control.cyclic
  let controlEntry := control.entry
  let mut spent := control.spent
  let frames := componentFrames source.size blocks lines components byHeader ranges regionSlots
  let some entry := controlEntry | return {complete := false,analysisCost := spent,failure := some "control construction or graph budget"}
  let initial := if cyclic[entry]?.getD true then unknown 0 else
    {unknown 0 with image := some ByteImage.empty}
  let mut inputs : Array (Option (List FlowState)) := Array.replicate blocks.size none
  let mut outputs : Array (Option (List FlowState)) := Array.replicate blocks.size none
  inputs := inputs.set! entry (some [initial])
  let mut pending := [entry]
  let mut queued : Std.HashSet Nat := ({} : Std.HashSet Nat).insert entry
  let mut processed := 0
  for _ in [:budget+1] do
    let id :: rest := pending | break
    pending := rest
    queued := queued.erase id
    let some block := blocks[id]? | return {complete := false,processed,analysisCost := spent, contextualControl := contextual.isSome,controlNodes := blocks.size,controlEdges := graph.edges, failure := some "transfer queue budget or invalid node"}
    let states := (inputs[id]?.join).getD []
    let cost := block.lines.size*states.length+states.length+1
    spent := spent+cost
    if spent > budget then return {complete := false,processed,analysisCost := spent, contextualControl := contextual.isSome,controlNodes := blocks.size,controlEdges := graph.edges, failure := some "transfer queue budget or invalid node"}
    processed := processed+block.lines.size*states.length
    -- Retry reuse never contributes an input state or a solved claim by
    -- itself. Only the current complete request can select a local result;
    -- all queue updates and final edge checks below still run unchanged.
    let request : TransferRequest := ⟨id,block,byHeader[block.pc]?,states⟩
    let executed ← runTransfer source refinements profile speculative validate request
    -- Mandatory definition refusals have already run. Optional merged
    -- publication metadata is not needed to propagate these exact states.
    let after := executed.after
    outputs := outputs.set! id (some after)
    for target in graph.successors[id]?.getD [] do
      spent := spent+after.length+1
      if spent > budget then return {complete := false,processed,analysisCost := spent, contextualControl := contextual.isSome,controlNodes := blocks.size,controlEdges := graph.edges, failure := some "transfer queue budget or invalid node"}
      let some destination := blocks[target]? | return {complete := false,failure := some "invalid target"}
      let pc := destination.pc
      let arrival ← enterBlock source.size refinements destination regionSlots entryDepths after profile cellSeeds (id,target)
      if let .error rejected := arrival then return {
        complete := false,processed,analysisCost := spent
        regionRejected := rejected.regions,cellRejected := rejected.cells,
        failure := some s!"incomplete region or cell argument entering {pc}"}
      let incoming := arrival.toOption.getD []
      if incoming.isEmpty then continue
      let prior := (inputs[target]?.join).getD []
      let joined := joinInputs refinements cuts components frames target pc prior incoming regionSlots cellSeeds
      if joined != prior then
        inputs := inputs.set! target (some joined)
        if !queued.contains target then
          pending := enqueueByRank cuts target pending
          queued := queued.insert target
  if !pending.isEmpty then return {complete := false,processed,analysisCost := spent, contextualControl := contextual.isSome,controlNodes := blocks.size,controlEdges := graph.edges, failure := some "transfer queue budget or invalid node"}
  -- Claims must come from these exact final inputs, never an earlier join.
  -- Full input equality permits the certified pure result to be reused; a
  -- changed input recomputes transfer and still faces the output/edge checks.
  -- The logical transfer cost below is deliberately unchanged on a hit.
  if joinInputs refinements cuts components frames entry 0 ((inputs[entry]?.join).getD []) [initial] regionSlots cellSeeds !=
      (inputs[entry]?.join).getD [] then return {complete := false,processed,analysisCost := spent, contextualControl := contextual.isSome,controlNodes := blocks.size,controlEdges := graph.edges, failure := some "closure or publication budget"}
  let mut plan : FlowPlan := {
    processed,contextualControl := contextual.isSome
    controlNodes := blocks.size,controlEdges := graph.edges
    controlFallback := useContexts && ranges.isSome && contextual.isNone }
  -- The region decision reads the converged outputs, never publication tables.
  -- A rejection can therefore postpone optional tables while all earlier
  -- closure, physical-merge and budget refusals retain their original priority.
  let regionDecision := if regionSlots.isEmpty && cellSeeds.isEmpty then none else
    some (publishRegionPhis refinements regionSlots blocks graph outputs byHeader profile cellSeeds)
  let discard := regionDecision.any fun answer => !answer.isOk
  let discovery : Thunk (List ByteRegionPhi.Slot × List ByteCellInvariant.Seed) :=
    ⟨fun _ => discoverRegionSlots source.size refinements blocks graph cuts components frames outputs profile⟩
  -- If this plan cannot start a candidate trial, publish it immediately.
  let validationOnly := validate && !(discovery.get.1.isEmpty && discovery.get.2.isEmpty)
  let mut grouped : Std.HashMap Nat (List (List PathGuard × FlowPlan)) := {}
  for (block,id) in blocks.toList.zipIdx do
    let some states := inputs[id]?.join | continue
    spent := spent+block.lines.size*states.length+states.length+1
    if spent > budget then return {complete := false,processed,analysisCost := spent, contextualControl := contextual.isSome,controlNodes := blocks.size,controlEdges := graph.edges, failure := some "closure or publication budget"}
    let request : TransferRequest := ⟨id,block,byHeader[block.pc]?,states⟩
    let executed ← runTransfer source refinements profile speculative validate request
    let after := executed.after
    if outputs[id]?.join != some after then return {complete := false,processed,analysisCost := spent, contextualControl := contextual.isSome,controlNodes := blocks.size,controlEdges := graph.edges, failure := some "closure or publication budget"}
    for target in graph.successors[id]?.getD [] do
      spent := spent+after.length+1
      if spent > budget then return {complete := false,processed,analysisCost := spent, contextualControl := contextual.isSome,controlNodes := blocks.size,controlEdges := graph.edges, failure := some "closure or publication budget"}
      let some destination := blocks[target]? | return {complete := false,failure := some "invalid target"}
      let pc := destination.pc
      let arrival ← enterBlock source.size refinements destination regionSlots entryDepths after profile cellSeeds (id,target)
      if let .error rejected := arrival then return {
        complete := false,processed,analysisCost := spent
        regionRejected := rejected.regions,cellRejected := rejected.cells,
        failure := some s!"incomplete final region or cell argument entering {pc}"}
      let incoming := arrival.toOption.getD []
      if incoming.isEmpty then continue
      let reached := (inputs[target]?.join).getD []
      let expected := joinInputs refinements cuts components frames target pc reached incoming regionSlots cellSeeds
      if reached != expected then return {complete := false,processed,analysisCost := spent, contextualControl := contextual.isSome,controlNodes := blocks.size,controlEdges := graph.edges, failure := some "closure or publication budget"}
    if contextual.isSome then
      -- The physical merge consumes the original guarded parts directly.
      -- Forcing a discarded local merged plan here would repeat that work.
      let parts ← if validationOnly then pure executed.validationParts.get else
        if discard then pure executed.coreParts.get else do
          let closed ← closeTransfer source refinements profile request executed
          pure closed.val.2.2
      grouped := grouped.insert block.pc ((grouped.getD block.pc []) ++ parts)
    else if !discard then
      let closed ← closeTransfer source refinements profile request executed
      plan := appendPlan plan closed.val.2.1.get
  -- A source instruction still has one published reading contract. Merge
  -- the actual guarded claims already validated by closure, without a third
  -- transfer pass. Every mandatory definition must be publishable across all
  -- contexts; otherwise a later context could refer to a missing saved/call
  -- binding. Reject that whole contextual attempt instead of dropping only
  -- the producer and falsely reporting a closed plan.
  if contextual.isSome then
    for block in img.blocks do
      let some parts := grouped[block.pc]? | continue
      spent := spent+block.lines.size*parts.length+1
      if spent > budget then return {complete := false,processed,analysisCost := spent, failure := some "physical publication budget"}
      let checked := if validationOnly then mergeValidationPlans parts else physicalPublication discard parts
      let some claims := checked | return {
        complete := false,processed,analysisCost := spent
        failure := some s!"unmergeable mandatory definition at physical block {block.pc}"}
      if !discard then plan := appendPlan plan claims
  match regionDecision with
  | none =>
    let (candidates,cellCandidates) := discovery.get
    let headers := candidates.map (·.reference.header) ++ cellCandidates.map (·.header)
    let mut depths : Std.HashMap Nat (List Nat) := {}
    for (block,id) in blocks.toList.zipIdx do
      if !headers.contains block.pc then continue
      let height := (contextual.bind (fun data => data.nodes[id]?)).map (·.key.2.height) |>.getD 96
      for state in (inputs[id]?.join).getD [] do
        for (value,depth) in (state.stack.take height).zipIdx do
          if value == Expr.ref (.entry block.pc depth) then
            depths := depths.insert block.pc ((depth :: depths.getD block.pc []).eraseDups.mergeSort)
    plan := {plan with regionCandidates := candidates,cellCandidates,regionEntryDepths := depths}
  | some (.ok phis) => plan := {plan with regionPhis := phis,cellInvariants := cellSeeds}
  | some (.error rejected) =>
    modify fun memo => {memo with sawPhysicalRejection := true}
    return {
      complete := false,processed,analysisCost := spent
      regionRejected := rejected,failure := some "unmergeable physical region edge arguments"}
  plan := normalizePublished plan spent
  if validationOnly then
    if let some (reason,rejected) := validationFailure source lines plan.validationCore then
      return publicationRefusal processed spent reason rejected
    return plan
  return finishPublication source lines processed spent plan

/-- Reference composition with a fresh control preparation. The queue and
    publication algorithm are shared with the replay path, rather than being
    reimplemented as a separate model for the optimization proof. -/
private def analyzeCore (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan := none) (budget : Nat := 1000000)
    (refinements : CooperativeRange.Table := {}) (useContexts : Bool := true)
    (regionSlots : List ByteRegionPhi.Slot := [])
    (entryDepths : Std.HashMap Nat (List Nat) := {})
    (profile : Reading.Profile := .unrestricted) (cellSeeds : List ByteCellInvariant.Seed := []) :
    StateM (TransferMemo source refinements profile) FlowPlan :=
  analyzePrepared source lines ranges budget refinements useContexts
    (prepareControl tree source lines ranges budget useContexts)
    regionSlots entryDepths profile cellSeeds

/-- The certificate fixes every input used by admission and graph construction.
    Its Bool input selects the original context mode; it cannot lend a result
    to another source, range certificate or budget. Pure preparation does not
    alter the transfer memo, and its original `spent` starts every attempt. -/
private def analyzeCorePrepared (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan) (budget : Nat)
    (refinements : CooperativeRange.Table)
    (prepared : CertifiedCache.Entry (prepareControl tree source lines ranges budget))
    (regionSlots : List ByteRegionPhi.Slot := [])
    (entryDepths : Std.HashMap Nat (List Nat) := {})
    (profile : Reading.Profile := .unrestricted) (cellSeeds : List ByteCellInvariant.Seed := [])
    (validateBaseline : Bool := false) :
    StateM (TransferMemo source refinements profile) FlowPlan :=
  analyzePrepared source lines ranges budget refinements prepared.input prepared.result
    regionSlots entryDepths profile cellSeeds validateBaseline

/-- All-input equality of the actual replayed solver and the fresh composition,
    including early failures, logical costs, transfer-memo updates and every
    final claim. Neither candidate acceptance nor closure is assumed here. -/
private theorem analyzeCorePrepared_eq (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan) (budget : Nat)
    (refinements : CooperativeRange.Table)
    (prepared : CertifiedCache.Entry (prepareControl tree source lines ranges budget))
    (regionSlots : List ByteRegionPhi.Slot) (entryDepths : Std.HashMap Nat (List Nat))
    (profile : Reading.Profile) (cellSeeds : List ByteCellInvariant.Seed) :
    analyzeCorePrepared tree source lines ranges budget refinements prepared
        regionSlots entryDepths profile cellSeeds =
      analyzeCore tree source lines ranges budget refinements prepared.input
        regionSlots entryDepths profile cellSeeds := by
  simp only [analyzeCorePrepared,analyzeCore,prepared.correct]

/-- The retry selector preserves the exact requested mode as well as the
    complete solver result. A context-construction fallback cannot accidentally
    replay a context-enabled plan when the original driver requested false. -/
private theorem analyzeCoreResolved_eq (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan) (budget : Nat)
    (refinements : CooperativeRange.Table) (useContexts : Bool)
    (previous : Option (CertifiedCache.Entry (prepareControl tree source lines ranges budget)))
    (regionSlots : List ByteRegionPhi.Slot) (entryDepths : Std.HashMap Nat (List Nat))
    (profile : Reading.Profile) (cellSeeds : List ByteCellInvariant.Seed) :
    analyzeCorePrepared tree source lines ranges budget refinements
        (CertifiedCache.resolve (prepareControl tree source lines ranges budget) useContexts previous)
        regionSlots entryDepths profile cellSeeds =
      analyzeCore tree source lines ranges budget refinements useContexts
        regionSlots entryDepths profile cellSeeds := by
  rw [analyzeCorePrepared_eq,CertifiedCache.resolve_input]

/-- Immutable preparation for exactly these source inputs and this context
    mode. Scalar refinement tables and reading profiles are supplied later:
    neither is read by source admission or control construction. The hidden
    payload can therefore be shared by successive cooperative domain rounds
    without equating their different scalar premises or byte results. -/
structure ControlCache (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan) (budget : Nat) (useContexts : Bool) where
  private prepared : ControlPreparation
  correct : prepared = prepareControl tree source lines ranges budget useContexts

def ControlCache.prepare (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan) (budget : Nat) (useContexts : Bool) :
    ControlCache tree source lines ranges budget useContexts :=
  ⟨prepareControl tree source lines ranges budget useContexts,rfl⟩

private def ControlCache.entry {tree : Region} {source : ByteArray} {lines : Array Line}
    {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts) :
    CertifiedCache.Entry (prepareControl tree source lines ranges budget) :=
  ⟨useContexts,control.prepared,control.correct⟩

/-- Equality includes the exact early-result payload and graph, not only
    reachability or a hash of its source. Proof irrelevance removes the stored
    evidence; the entire computational payload is fixed by `correct`. -/
theorem ControlCache.eq_prepare {tree : Region} {source : ByteArray} {lines : Array Line}
    {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts) :
    control = ControlCache.prepare tree source lines ranges budget useContexts := by
  cases control with
  | mk prepared correct =>
    cases correct
    rfl

/-- A previous successful trial contributes only declaration forms and the
    two catalogs from which they came. Its edge arguments and byte facts
    have no representation in this record. -/
structure CandidateHint where
  private contextual : Bool
  private controlFallback : Bool
  private regionCatalog : List ByteRegionPhi.Slot
  private cellCatalog : List ByteCellInvariant.Seed
  private withCells : Bool
  private slots : List ByteRegionPhi.Slot
  private cells : List ByteCellInvariant.Seed

/-- A successful probe may have used an empty cell list late in the joint
    phase. Preserve its actual phase separately from the declaration list. -/
def FlowPlan.candidateHint? (plan : FlowPlan) : Option CandidateHint := do
  guard (plan.complete && plan.closed && !(plan.regionPhis.isEmpty && plan.cellInvariants.isEmpty))
  let phase ← match plan.proposalAttempt with
    | some probe => if probe.accepted then some probe.withCells else coldPhase
    | none => coldPhase
  return ⟨plan.contextualControl,plan.controlFallback,plan.regionCandidates,plan.cellCandidates,
    phase,plan.regionPhis.map (·.slot),plan.cellInvariants⟩
where
  coldPhase : Option Bool :=
    if 0 < plan.regionAttempts then some false else if 0 < plan.cellAttempts then some true else none

private structure CandidateProposal where
  withCells : Bool
  slots : List ByteRegionPhi.Slot
  cells : List ByteCellInvariant.Seed

private def CandidateHint.select? (hint : CandidateHint) (baseline : FlowPlan) : Option CandidateProposal :=
  let slots := baseline.regionCandidates.filter hint.slots.contains
  let cells := baseline.cellCandidates.filter (fun cell => hint.withCells && hint.cells.contains cell)
  if baseline.complete && baseline.closed && hint.contextual == baseline.contextualControl &&
      hint.controlFallback == baseline.controlFallback &&
      hint.regionCatalog == baseline.regionCandidates && hint.cellCatalog == baseline.cellCandidates &&
      slots == hint.slots && cells == hint.cells && !(slots.isEmpty && cells.isEmpty) &&
      (slots.length < baseline.regionCandidates.length || cells.length < baseline.cellCandidates.length) then
    some ⟨hint.withCells,slots,cells⟩
  else none

/-- Both proposed lists are ordered sublists of the current discovery. Equal
    header addresses alone cannot introduce different slot or cell declarations. -/
private theorem CandidateHint.select?_sublist (hint : CandidateHint) (baseline : FlowPlan)
    (proposal : CandidateProposal) (selected : hint.select? baseline = some proposal) :
    proposal.slots.Sublist baseline.regionCandidates ∧ proposal.cells.Sublist baseline.cellCandidates := by
  change (if _ then some ⟨_,_,_⟩ else none) = some proposal at selected
  split at selected
  · cases Option.some.inj selected
    exact ⟨List.filter_sublist,List.filter_sublist⟩
  · contradiction

private def proposalReport (proposal : CandidateProposal) (current : FlowPlan) : ProposalAttempt :=
  ⟨proposal.withCells,current.complete && current.closed,current.analysisCost,current.failure,
    current.regionRejected,current.cellRejected⟩

/-- A successful trial publishes the current solve with the current baseline's
    diagnostics and discovery. Only the separate proposal report is new. -/
private def publishProposal (baseline : FlowPlan) (proposal : CandidateProposal) (current : FlowPlan) : FlowPlan :=
  {current with
    controlFallback := baseline.controlFallback
    contextAttemptCost := baseline.contextAttemptCost
    contextFailure := baseline.contextFailure
    regionCandidates := baseline.regionCandidates
    cellCandidates := baseline.cellCandidates
    regionEntryDepths := baseline.regionEntryDepths
    proposalAttempt := some (proposalReport proposal current)}

private abbrev CandidateTrial (σ : Type) :=
  List ByteRegionPhi.Slot → List ByteCellInvariant.Seed → StateM σ FlowPlan

private abbrev currentTrial (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan) (budget : Nat) (refinements : CooperativeRange.Table)
    (control : CertifiedCache.Entry (prepareControl tree source lines ranges budget))
    (depths : Std.HashMap Nat (List Nat)) (profile : Reading.Profile) :
    CandidateTrial (TransferMemo source refinements profile) :=
  fun slots cells => analyzeCorePrepared tree source lines ranges budget refinements control slots depths profile cells

/-- The extra trial runs once. A rejection restarts the entire cold suffix
    with its exact pre-trial memo, including the physical-rejection flag. -/
private def tryProposal {σ : Type} (baseline : FlowPlan) (trial : CandidateTrial σ)
    (cold : StateM σ FlowPlan) : Option CandidateProposal → StateM σ FlowPlan
  | none => cold
  | some proposal => fun memo =>
    let execution := (trial proposal.slots proposal.cells).run memo
    if execution.1.complete && execution.1.closed then
      (publishProposal baseline proposal execution.1,execution.2)
    else
      let original := cold.run memo
      ({original.1 with proposalAttempt := some (proposalReport proposal execution.1)},original.2)

private theorem tryProposal_none {σ : Type} (baseline : FlowPlan) (trial : CandidateTrial σ)
    (cold : StateM σ FlowPlan) : tryProposal baseline trial cold none = cold := rfl

/-- Both parts of the original cold result are retained on a rejected probe.
    Its complete plan differs solely by the separately reported extra work. -/
private theorem tryProposal_rejected {σ : Type} (baseline : FlowPlan) (trial : CandidateTrial σ)
    (cold : StateM σ FlowPlan) (proposal : CandidateProposal) (memo : σ)
    (rejected : let current := ((trial proposal.slots proposal.cells).run memo).1
      (current.complete && current.closed) = false) :
    (tryProposal baseline trial cold (some proposal)).run memo =
      let current := ((trial proposal.slots proposal.cells).run memo).1
      let original := cold.run memo
      ({original.1 with proposalAttempt := some (proposalReport proposal current)},original.2) := by
  simp only [tryProposal,StateT.run] at rejected ⊢
  simp only [rejected,Bool.false_eq_true,↓reduceIte]

/-- The successful plan and outgoing memo come from the current trial with
    exactly the proposed declarations. Prior-round results are absent here. -/
private theorem tryProposal_accepted {σ : Type} (baseline : FlowPlan) (trial : CandidateTrial σ)
    (cold : StateM σ FlowPlan) (proposal : CandidateProposal) (memo : σ)
    (accepted : let current := ((trial proposal.slots proposal.cells).run memo).1
      (current.complete && current.closed) = true) :
    (tryProposal baseline trial cold (some proposal)).run memo =
      let original := (trial proposal.slots proposal.cells).run memo
      (publishProposal baseline proposal original.1,original.2) := by
  simp only [tryProposal,StateT.run] at accepted ⊢
  simp only [accepted,↓reduceIte]

/-- Instantiating the production trial establishes the original freshly
    prepared byte solver as the source of all successful values and memo
    updates, with the current baseline's entry depths and the current table. -/
private theorem tryCurrentProposal_origin (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan) (budget : Nat) (refinements : CooperativeRange.Table)
    (control : CertifiedCache.Entry (prepareControl tree source lines ranges budget))
    (profile : Reading.Profile) (baseline : FlowPlan) (proposal : CandidateProposal)
    (cold : StateM (TransferMemo source refinements profile) FlowPlan) (memo : TransferMemo source refinements profile)
    (accepted : let current := ((currentTrial tree source lines ranges budget refinements control
      baseline.regionEntryDepths profile proposal.slots proposal.cells).run memo).1
      (current.complete && current.closed) = true) :
    (tryProposal baseline (currentTrial tree source lines ranges budget refinements control
      baseline.regionEntryDepths profile) cold (some proposal)).run memo =
      let result := (analyzeCore tree source lines ranges budget refinements control.input
        proposal.slots baseline.regionEntryDepths profile proposal.cells).run memo
      (publishProposal baseline proposal result.1,result.2) := by
  rw [tryProposal_accepted _ _ _ _ _ accepted]
  simp only [currentTrial,analyzeCorePrepared_eq]

/-- The original joint and region-only loops have independent eight-attempt
    bounds. Their inputs, diagnostics and publication fallback are shared by
    both entry points, even after an extra proposal failed. -/
private def coldCandidates {σ : Type} (baseline : FlowPlan) (run : CandidateTrial σ)
    (publishBaseline : Unit → StateM σ FlowPlan) : StateM σ FlowPlan := do
  let mut attempts := 0
  let mut cost := 0
  let mut failure := none
  let mut rejected := []
  let mut rejectedCells := []
  let mut cellAttempts := 0
  let mut cellCost := 0
  let mut cellFailure := none
  let mut cellRegions := []
  -- A failing optional cell proposal must not spend the existing region
  -- solver's allowance. The two bounded phases have separate diagnostics;
  -- the fallback imports no RHS, guard or candidate fact from the failed
  -- phase. Exact transfer memoization may still reuse identical requests.
  for withCells in [true,false] do
    if withCells && baseline.cellCandidates.isEmpty then continue
    if !withCells && baseline.regionCandidates.isEmpty then continue
    let mut slots := baseline.regionCandidates
    let mut cells := if withCells then baseline.cellCandidates else []
    for _ in [:min 8 (slots.length+cells.length+1)] do
      if slots.isEmpty && cells.isEmpty then break
      let refined ← run slots cells
      if withCells then
        cellAttempts := cellAttempts+1
        cellCost := cellCost+refined.analysisCost
      else
        attempts := attempts+1
        cost := cost+refined.analysisCost
      if refined.complete then return {refined with
        controlFallback := baseline.controlFallback
        contextAttemptCost := baseline.contextAttemptCost
        contextFailure := baseline.contextFailure
        regionCandidates := baseline.regionCandidates
        cellCandidates := baseline.cellCandidates
        cellRejected := rejectedCells
        cellAttempts
        cellAttemptCost := cellCost
        cellRegionRejected := cellRegions
        cellFailure
        regionEntryDepths := baseline.regionEntryDepths
        regionAttempts := attempts
        regionAttemptCost := cost
        regionRejected := rejected
        regionFailure := failure}
      if withCells then
        cellFailure := refined.failure
        cellRegions := (cellRegions ++ refined.regionRejected).eraseDups
      else
        failure := refined.failure
        rejected := (rejected ++ refined.regionRejected).eraseDups
      rejectedCells := (rejectedCells ++ refined.cellRejected).eraseDups
      let next := slots.filter fun slot => !refined.regionRejected.contains slot.reference
      let nextCells := cells.filter (!refined.cellRejected.contains ·)
      if next.length == slots.length && nextCells.length == cells.length then break
      slots := next
      cells := nextCells
  -- The checked contextual baseline was only a candidate probe. Reproduce
  -- every optional table under exactly its original control mode if all such
  -- candidates fail; a partial plan is never returned as the fallback.
  let published ← if baseline.contextualControl then
    publishBaseline ()
    else pure baseline
  return {published with
    cellRejected := rejectedCells
    cellAttempts
    cellAttemptCost := cellCost
    cellRegionRejected := cellRegions
    cellFailure
    regionAttempts := attempts
    regionAttemptCost := cost
    regionRejected := rejected
    regionFailure := failure}

/-- Context expansion is an optional precision step. If its larger finite
    system cannot close within its allowance, rerun the complete physical
    graph solver instead of publishing either partial contextual claims or
    an avoidably empty byte plan. Diagnostics keep the rejected attempt. -/
private def ControlCache.runWithProposal {tree : Region} {source : ByteArray} {lines : Array Line}
    {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts)
    (hint : Option CandidateHint) (refinements : CooperativeRange.Table := {})
    (useRegions : Bool := true) (profile : Reading.Profile := .unrestricted) :
    StateM (TransferMemo source refinements profile) FlowPlan := do
  let prepare := prepareControl tree source lines ranges budget
  let firstControl := control.entry
  let result ← analyzeCorePrepared tree source lines ranges budget refinements firstControl
    (profile := profile) (validateBaseline := useRegions)
  let (baseline,baselineControl) ← if result.complete || !useContexts || ranges.isNone then
    pure (result,firstControl)
  else do
    let physicalControl := CertifiedCache.capture prepare false
    let fallback ← analyzeCorePrepared tree source lines ranges budget refinements physicalControl (profile := profile)
    let recorded := {fallback with controlFallback := true,contextAttemptCost := result.analysisCost,contextFailure := result.failure}
    pure (recorded,physicalControl)
  if !baseline.complete || !useRegions ||
      (baseline.regionCandidates.isEmpty && baseline.cellCandidates.isEmpty) then return baseline
  -- A context attempt may itself have used its checked physical fallback.
  -- Resolve that exact mode once before retries; do not eagerly build a mode
  -- that this invocation never uses. Every retry retains its original charge.
  let retryControl := CertifiedCache.resolve prepare baseline.contextualControl (some baselineControl)
  let trial := currentTrial tree source lines ranges budget refinements retryControl baseline.regionEntryDepths profile
  let cold := coldCandidates baseline trial (fun _ =>
    analyzeCorePrepared tree source lines ranges budget refinements baselineControl (profile := profile))
  tryProposal baseline trial cold (hint.bind (·.select? baseline))

/-- The pre-proposal driver from ea9e2832, with its state computation exposed
    before the original final run from an empty memo. This reference keeps
    both original loops inline, independent of the extracted cold suffix. -/
private def ControlCache.historicalCold {tree : Region} {source : ByteArray} {lines : Array Line}
    {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts)
    (refinements : CooperativeRange.Table := {})
    (useRegions : Bool := true) (profile : Reading.Profile := .unrestricted) :
    StateM (TransferMemo source refinements profile) FlowPlan := do
  let prepare := prepareControl tree source lines ranges budget
  let firstControl := control.entry
  let result ← analyzeCorePrepared tree source lines ranges budget refinements firstControl
    (profile := profile) (validateBaseline := useRegions)
  let (baseline,baselineControl) ← if result.complete || !useContexts || ranges.isNone then
    pure (result,firstControl)
  else do
    let physicalControl := CertifiedCache.capture prepare false
    let fallback ← analyzeCorePrepared tree source lines ranges budget refinements physicalControl (profile := profile)
    let recorded := {fallback with controlFallback := true,contextAttemptCost := result.analysisCost,contextFailure := result.failure}
    pure (recorded,physicalControl)
  if !baseline.complete || !useRegions ||
      (baseline.regionCandidates.isEmpty && baseline.cellCandidates.isEmpty) then return baseline
  -- A context attempt may itself have used its checked physical fallback.
  -- Resolve that exact mode once before retries; do not eagerly build a mode
  -- that this invocation never uses. Every retry retains its original charge.
  let retryControl := CertifiedCache.resolve prepare baseline.contextualControl (some baselineControl)
  let mut attempts := 0
  let mut cost := 0
  let mut failure := none
  let mut rejected := []
  let mut rejectedCells := []
  let mut cellAttempts := 0
  let mut cellCost := 0
  let mut cellFailure := none
  let mut cellRegions := []
  -- A failing optional cell proposal must not spend the existing region
  -- solver's allowance. The two bounded phases have separate diagnostics;
  -- the fallback imports no RHS, guard or candidate fact from the failed
  -- phase. Exact transfer memoization may still reuse identical requests.
  for withCells in [true,false] do
    if withCells && baseline.cellCandidates.isEmpty then continue
    if !withCells && baseline.regionCandidates.isEmpty then continue
    let mut slots := baseline.regionCandidates
    let mut cells := if withCells then baseline.cellCandidates else []
    for _ in [:min 8 (slots.length+cells.length+1)] do
      if slots.isEmpty && cells.isEmpty then break
      let refined ← analyzeCorePrepared tree source lines ranges budget refinements retryControl
        slots baseline.regionEntryDepths profile cells
      if withCells then
        cellAttempts := cellAttempts+1
        cellCost := cellCost+refined.analysisCost
      else
        attempts := attempts+1
        cost := cost+refined.analysisCost
      if refined.complete then return {refined with
        controlFallback := baseline.controlFallback
        contextAttemptCost := baseline.contextAttemptCost
        contextFailure := baseline.contextFailure
        regionCandidates := baseline.regionCandidates
        cellCandidates := baseline.cellCandidates
        cellRejected := rejectedCells
        cellAttempts
        cellAttemptCost := cellCost
        cellRegionRejected := cellRegions
        cellFailure
        regionEntryDepths := baseline.regionEntryDepths
        regionAttempts := attempts
        regionAttemptCost := cost
        regionRejected := rejected
        regionFailure := failure}
      if withCells then
        cellFailure := refined.failure
        cellRegions := (cellRegions ++ refined.regionRejected).eraseDups
      else
        failure := refined.failure
        rejected := (rejected ++ refined.regionRejected).eraseDups
      rejectedCells := (rejectedCells ++ refined.cellRejected).eraseDups
      let next := slots.filter fun slot => !refined.regionRejected.contains slot.reference
      let nextCells := cells.filter (!refined.cellRejected.contains ·)
      if next.length == slots.length && nextCells.length == cells.length then break
      slots := next
      cells := nextCells
  -- The checked contextual baseline was only a candidate probe. Reproduce
  -- every optional table under exactly its original control mode if all such
  -- candidates fail; a partial plan is never returned as the fallback.
  let published ← if baseline.contextualControl then
    analyzeCorePrepared tree source lines ranges budget refinements baselineControl (profile := profile)
    else pure baseline
  return {published with
    cellRejected := rejectedCells
    cellAttempts
    cellAttemptCost := cellCost
    cellRegionRejected := cellRegions
    cellFailure
    regionAttempts := attempts
    regionAttemptCost := cost
    regionRejected := rejected
    regionFailure := failure}

/-- The cold extraction equals the historical state computation itself.
    Applying this equality to any starting memo preserves every plan field,
    both candidate allowances, early failures and the entire resulting memo. -/
private theorem ControlCache.runWithProposal_none_eq_historical {tree : Region} {source : ByteArray}
    {lines : Array Line} {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts)
    (refinements : CooperativeRange.Table) (useRegions : Bool) (profile : Reading.Profile) :
    control.runWithProposal none refinements useRegions profile =
      control.historicalCold refinements useRegions profile := by
  rfl

/-- All analysis runs start from a new transfer memo for this exact table. -/
def ControlCache.analyzeWithProposal {tree : Region} {source : ByteArray} {lines : Array Line}
    {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts)
    (hint : Option CandidateHint) (refinements : CooperativeRange.Table := {})
    (useRegions : Bool := true) (profile : Reading.Profile := .unrestricted) : FlowPlan :=
  (control.runWithProposal hint refinements useRegions profile).run' {}

/-- The cold API does not perform an extra trial. -/
def ControlCache.analyze {tree : Region} {source : ByteArray} {lines : Array Line}
    {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts)
    (refinements : CooperativeRange.Table := {})
    (useRegions : Bool := true) (profile : Reading.Profile := .unrestricted) : FlowPlan :=
  control.analyzeWithProposal none refinements useRegions profile

theorem ControlCache.analyzeWithProposal_none {tree : Region} {source : ByteArray} {lines : Array Line}
    {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts)
    (refinements : CooperativeRange.Table) (useRegions : Bool) (profile : Reading.Profile) :
    control.analyzeWithProposal none refinements useRegions profile = control.analyze refinements useRegions profile := rfl

/-- The callable cold API publishes precisely the plan of the retained
    historical driver, including the original cost and rejection diagnostics. -/
private theorem ControlCache.analyze_eq_historical {tree : Region} {source : ByteArray}
    {lines : Array Line} {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts)
    (refinements : CooperativeRange.Table) (useRegions : Bool) (profile : Reading.Profile) :
    control.analyze refinements useRegions profile =
      (control.historicalCold refinements useRegions profile).run' {} := by
  unfold ControlCache.analyze ControlCache.analyzeWithProposal
  rw [control.runWithProposal_none_eq_historical]

/-- Preserve the original public entry for callers that do not retain a
    source-bound preparation. Both entries use exactly the same retry and
    closure driver; only the lifetime of the immutable control payload differs. -/
def analyze (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan := none) (budget : Nat := 1000000)
    (refinements : CooperativeRange.Table := {}) (useContexts : Bool := true)
    (useRegions : Bool := true) (profile : Reading.Profile := .unrestricted) : FlowPlan :=
  (ControlCache.prepare tree source lines ranges budget useContexts).analyze refinements useRegions profile

/-- Reuse under any subsequent scalar table/profile yields the complete same
    FlowPlan as fresh preparation, including diagnostics and retry accounting.
    It reuses no previous byte facts, transfer memo or candidate outcomes. -/
theorem ControlCache.analyze_eq {tree : Region} {source : ByteArray} {lines : Array Line}
    {ranges : Option MemoryRangeFlow.Plan} {budget : Nat} {useContexts : Bool}
    (control : ControlCache tree source lines ranges budget useContexts)
    (refinements : CooperativeRange.Table) (useRegions : Bool) (profile : Reading.Profile) :
    control.analyze refinements useRegions profile =
      MemoryBytes.analyze tree source lines ranges budget refinements useContexts useRegions profile := by
  rw [control.eq_prepare]
  rfl

end Decompiler.MemoryBytes
