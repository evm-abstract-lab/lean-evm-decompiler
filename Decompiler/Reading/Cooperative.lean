import Decompiler.Analysis.Cooperation
import Decompiler.Memory.ByteFlow
import Decompiler.CertifiedCache
import Decompiler.Memory.CooperativeRangeEquality
import Decompiler.Reading.LayoutFacts
import Decompiler.Reading.LayoutRange
import Decompiler.Reading.LayoutCache
import Decompiler.Reading.ResourceContext

namespace Decompiler.Reading.Cooperative

open EvmSemantics MemoryBytes
open Analysis.Cooperation

inductive Domain where
  | ranges | bytes | layouts
  deriving DecidableEq, Repr, Inhabited

structure Layouts where
  inputs : Std.HashMap Nat Value := {}
  plans : Std.HashMap Nat LayoutFacts.Plan := {}
  aliases : Std.HashMap Nat (List LayoutFacts.ConditionalAlias) := {}
  bounds : CooperativeRange.Table := {}
  /-- Memoization is keyed by every input of the pure layout query. It does
      not carry decoded load identities; those use the current byte captures. -/
  cache : Std.HashMap Nat LayoutCache.Cache := {}
  limited : Bool := false
  deriving Inhabited

inductive Fact where
  | ranges (value : CooperativeRange.Table)
  | bytes (value : FlowPlan)
  | layouts (value : Layouts)

/-- All domains in this invocation share one immutable source. Source changes
    create a new invocation; they never reuse a narrowed table by source PC. -/
structure Input where
  tree : Region
  source : ByteArray
  lines : Array SSA.Line
  ranges : Option MemoryRangeFlow.Plan
  byteBudget : Nat := 1000000
  profile : Profile := .unrestricted

private def sameMap {α : Type} [BEq α] (left right : Std.HashMap Nat α) : Bool :=
  left.size == right.size && left.toList.all fun (pc,value) => right[pc]? == some value

private def sameBytes (left right : FlowPlan) : Bool :=
  left.complete == right.complete && left.closed == right.closed &&
    left.normalizationLimited == right.normalizationLimited &&
    sameMap left.consumers right.consumers && sameMap left.loads right.loads &&
    sameMap left.captures right.captures && sameMap left.scalarAliases right.scalarAliases &&
    sameMap left.callResults right.callResults && sameMap left.returnDataSizes right.returnDataSizes &&
    left.regionPhis == right.regionPhis && left.cellInvariants == right.cellInvariants &&
    sameMap left.availableRegions right.availableRegions &&
    sameMap left.scalarNames right.scalarNames &&
    CooperativeRange.same left.scalarBounds right.scalarBounds &&
    sameMap left.commonFacts right.commonFacts && sameMap left.availableReads right.availableReads &&
    sameMap left.availableSamples right.availableSamples && sameMap left.availableCaptures right.availableCaptures &&
    sameMap left.availableAccesses right.availableAccesses &&
    sameMap left.availablePaths right.availablePaths &&
    sameMap left.loops right.loops && left.writes.size == right.writes.size &&
    left.writes.toList.all right.writes.contains

private def sameLayouts (left right : Layouts) : Bool :=
  left.limited == right.limited && sameMap left.inputs right.inputs &&
    sameMap left.plans right.plans && sameMap left.aliases right.aliases &&
    CooperativeRange.same left.bounds right.bounds

private def rangeValue : Option Fact → CooperativeRange.Table
  | some (.ranges value) => value
  | _ => {}

private def byteValue : Option Fact → FlowPlan
  | some (.bytes value) => value
  | _ => {}

private def layoutValue : Option Fact → Layouts
  | some (.layouts value) => value
  | _ => {}

/-- Expand only identities whose already sampled definitions are available
    at this consumer. This is exactly the analysis convention used by the
    projection's `byteAnalysisValue`, before printable scalar names are chosen. -/
def analysisValue (content : FlowPlan) (pc : Nat) (value : Value) : Value :=
  ScalarNames.expandValue (content.scalarNames.getD pc []) value

/-- Decoding follows immutable captures. The bound is a rejection budget, not
    permission to invent a word when a capture is absent or cyclic. -/
def capturedWord (content : FlowPlan) : Nat → Value → Option Expr
  | 0,_ => none
  | _+1,.word expression => some expression
  | fuel+1,.saved pc size => do
      guard (size == numeral 32)
      capturedWord content fuel (← content.captures[pc]?)
  | fuel+1,.slice value offset size => do
      guard (offset == numeral 0 && size == numeral 32)
      capturedWord content fuel value
  | _+1,.zero size => if size == numeral 32 then some (numeral 0) else none
  | _,_ => none

/-- Decode the actual captured value, then expand only established sampled
    scalar names. Keeping this producer shared with its proof prevents the
    layout consumer from acquiring an unverified alternative decoder. -/
def loadDecoder (content : FlowPlan) (pc : Nat) (bytes : Value) : Option Expr :=
  (capturedWord content (content.captures.size+1) bytes).map fun expression =>
    match analysisValue content pc (.word expression) with
    | .word expanded => expanded
    | _ => expression

/-- These are substitution keys, not semantic dependencies. A sampled unary
    keeps its checkpoint identity, while substitution still visits its printed
    argument; using a dependency collector here would miss that distinction. -/
private def substitutionRefs (found : Std.HashSet SSA.Ref) : Expr → Std.HashSet SSA.Ref
  | .ref ref => found.insert ref
  | .sampledHash _ | .lit _ => found
  | .sampledUnary _ _ argument | .unary _ argument => substitutionRefs found argument
  | .binary _ left right => substitutionRefs (substitutionRefs found left) right
  | .ternary _ a b c => substitutionRefs (substitutionRefs (substitutionRefs found a) b) c

private def buildLayouts (profile : Profile) (ranges : CooperativeRange.Table) (content : FlowPlan)
    (previous : Layouts) : Layouts := Id.run do
  if !content.closed then return {}
  let claims := content.captures.fold (fun all pc value => all.insert pc value) content.consumers
  let claims := content.loads.fold (fun all pc value => all.insert pc value) claims
  let mut result : Layouts := {}
  for (pc,value) in claims.toList do
    let input := analysisValue content pc value
    let expressions := input.exprs
    let facts := content.commonFacts.getD pc [] ++ CooperativeRange.forExprs ranges expressions
    -- These observations come only from completed dominating accesses. The
    -- resource reducer retains word semantics and descends into an ADD only
    -- when the incoming facts separately prove that it did not wrap.
    -- Unrestricted reading receives no such conditional resource facts.
    let previousReads := (content.availableReads.getD pc []).flatMap fun read =>
      previous.aliases.getD read []
    let facts := facts ++ ResourceContext.factsWithAliases profile facts previousReads
      (content.scalarNames.getD pc []) (content.availableAccesses.getD pc [])
    let references := expressions.foldl substitutionRefs {}
    -- Only prior reads present on *every* incoming path may supply a sampled
    -- conditional identity. Numeric PC ordering is not a dominance test.
    let conditional := (content.availableReads.getD pc []).flatMap fun read =>
      if references.contains (.word read) then previous.aliases.getD read [] else []
    let context : LayoutFacts.Context := {ranges := facts,conditional}
    let request : LayoutCache.Request := {
      input := input
      context := context
      samples := content.availableSamples.getD pc []
      returns := (content.availableSamples.getD pc []).filter content.callResults.contains
      regions := content.availableRegions.getD pc []
      captures := content.availableCaptures.getD pc []}
    let request := {request with profile}
    let cached := LayoutCache.resolve request previous.cache[pc]?
    let plan := cached.result.plan
    result := {result with
      limited := result.limited || cached.result.limited
      cache := result.cache.insert pc cached
      inputs := result.inputs.insert pc input
      plans := result.plans.insert pc plan}
    if content.loads.contains pc then
      let aliases := LayoutFacts.loadAliases (.ref (.word pc)) (loadDecoder content pc) plan
      -- The fallback participates in this bound. A conditional successful
      -- layout is never promoted to an unconditional numeric assumption.
      -- LayoutRangeFacts connects this exact recovery/sharing composition
      -- to the original sampled read under the source-context obligations.
      result := {result with
        aliases := result.aliases.insert pc aliases
        bounds := result.bounds.insert pc (LayoutRange.wordBounds facts plan)}
  return result

/-- Both the independent rule and the answer replay use the same write
    suppression and local completion test on the current byte publication. -/
private def byteOutcome (present : Bool) (previous next : FlowPlan) :
    List (Domain × Fact) × LocalStatus :=
  let writes := if present && sameBytes previous next then [] else [(.bytes,.bytes next)]
  (writes,if next.closed && next.complete && !next.normalizationLimited then .stable else .limited)

/-- Range reduction reads the closed byte result, and byte transfer reads the
    reduced range table. A byte-derived interval can refine a later branch,
    address, copy extent, and the next byte result. The original range CFG
    certificate remains an independently checked conservative starting graph. -/
private def rule (input : Input) (analyzeBytes : CooperativeRange.Table → Option CandidateHint → FlowPlan) (domain : Domain) :
    Query Domain Fact (List (Domain × Fact) × LocalStatus) := do
  match domain with
  | .ranges =>
    let previous := rangeValue (← Query.require .ranges)
    let bytes := byteValue (← Query.discover .bytes)
    let layouts := layoutValue (← Query.discover .layouts)
    let next := if bytes.closed then CooperativeRange.refine previous bytes.scalarBounds else previous
    let next := CooperativeRange.refine next layouts.bounds
    return (if CooperativeRange.same previous next then [] else [(.ranges,.ranges next)], .stable)
  | .bytes =>
    let ranges := rangeValue (← Query.require .ranges)
    let old ← Query.discover .bytes
    let previous := byteValue old
    return byteOutcome old.isSome previous (analyzeBytes ranges previous.candidateHint?)
  | .layouts =>
    let ranges := rangeValue (← Query.require .ranges)
    let bytes := byteValue (← Query.require .bytes)
    let old ← Query.discover .layouts
    let next := buildLayouts input.profile ranges bytes (layoutValue old)
    let writes := if old.isSome && sameLayouts (layoutValue old) next then [] else [(.layouts,.layouts next)]
    return (writes,if bytes.closed && !next.limited then .stable else .limited)

private abbrev DomainState := State Domain Fact Domain
private abbrev DomainRun := Run Domain Fact Domain
private abbrev DomainDelta := Delta Domain Fact Domain
private abbrev DomainSolution := SolveResult Domain Fact Domain
local instance : DecidableEq CooperativeRange.Table := CooperativeRange.structuralDecEq

deriving instance DecidableEq for CandidateHint

private abbrev ByteAnalyzer := CooperativeRange.Table → Option CandidateHint → FlowPlan
private abbrev ByteRequest := CooperativeRange.Table × Option CandidateHint

/-- The warm byte solver consumes both values. A prior outcome cannot be
    replayed under another candidate declaration, even if the ranges agree. -/
private def byteRequest (snapshot : Snapshot Domain Fact) : ByteRequest :=
  (rangeValue (snapshot.lookup .ranges).value,
    (byteValue (snapshot.lookup .bytes).value).candidateHint?)

private def answerRequest (analyze : ByteAnalyzer) (requested : ByteRequest) : FlowPlan :=
  analyze requested.1 requested.2

private abbrev PreviousBytes (analyze : ByteAnalyzer) :=
  Option (CertifiedCache.Entry (answerRequest analyze))

/-- The answer already belongs to the ticket’s exact range and hint.
    Re-read the same cells through Query to install both receipts, without
    constructing the previous candidate declaration a second time. -/
private def answeredBytes (answer : FlowPlan) :
    Query Domain Fact (List (Domain × Fact) × LocalStatus) := do
  let _ ← Query.require .ranges
  let old ← Query.discover .bytes
  return byteOutcome old.isSome (byteValue old) answer

/-- The byte rule requires the ranges and discovers the old byte result in
    the same ticket. Substituting the answer for that exact range/hint pair
    preserves its complete delta and all self-dependency receipts. -/
private theorem evaluateByteAnswer (input : Input) (analyze : ByteAnalyzer)
    (run : DomainRun) (answer : FlowPlan)
    (correct : answer = answerRequest analyze (byteRequest run.snapshot)) :
    run.evaluate (answeredBytes answer) =
      run.evaluate (rule input analyze .bytes) := by
  subst answer
  rfl

/-- The cache retains the last actual byte analysis, including a refusal or
    limited result, even if the rule emitted no write. Other domains run in
    their original snapshot and do not replace the previous byte request. -/
private def evaluateCached (input : Input) (analyze : ByteAnalyzer)
    (run : DomainRun) (previous : PreviousBytes analyze) : DomainDelta × PreviousBytes analyze :=
  match run.task with
  | .bytes =>
    let requested := byteRequest run.snapshot
    let checked := CertifiedCache.resolve (answerRequest analyze) requested previous
    (run.evaluate (answeredBytes checked.result),some checked)
  | task => (run.evaluate (rule input analyze task),previous)

private theorem evaluateCached_eq (input : Input) (analyze : ByteAnalyzer)
    (run : DomainRun) (previous : PreviousBytes analyze) :
    (evaluateCached input analyze run previous).1 = run.evaluate (rule input analyze run.task) := by
  cases task : run.task with
  | ranges => simp only [evaluateCached,task]
  | layouts => simp only [evaluateCached,task]
  | bytes =>
    simp only [evaluateCached,task]
    exact evaluateByteAnswer input analyze run _ (CertifiedCache.resolve_result _ _ _)

/-- Recording an actual request does not depend on whether the job wrote a
    new fact. Intervening range/layout jobs keep the previous request. -/
private theorem evaluateCached_key (input : Input) (analyze : ByteAnalyzer)
    (run : DomainRun) (previous : PreviousBytes analyze) :
    (evaluateCached input analyze run previous).2.map (·.input) =
      if run.task = .bytes then some (byteRequest run.snapshot)
      else previous.map (·.input) := by
  cases task : run.task with
  | ranges => simp [evaluateCached,task]
  | layouts => simp [evaluateCached,task]
  | bytes => simp [evaluateCached,task,CertifiedCache.resolve_input]

/-- Carry the previous byte request alongside the scheduler. Tickets,
    read receipts, self-wakeups, commit/retry handling and logical steps
    still use the original start/evaluate/commit operations. -/
private def cachedRounds (input : Input) (analyze : ByteAnalyzer) :
    Nat → DomainState → PreviousBytes analyze → DomainSolution
  | 0,state,_ => {state,steps := 0,exhausted := state.jobs.any Job.isReady}
  | fuel+1,state,previous =>
    match state.start? with
    | none => {state,steps := 0,exhausted := false}
    | some (run,active) =>
      let evaluation := evaluateCached input analyze run previous
      let next := (active.commit evaluation.1).state
      let result := cachedRounds input analyze fuel next evaluation.2
      {result with steps := result.steps+1}

/-- Equality covers complete snapshots, jobs, versions, dependency receipts,
    remaining work and exhaustion, for arbitrary starting scheduler states,
    fuel and certified cache contents. No freshness or closure premise is
    needed to share one complete pure computation. -/
private theorem cachedRounds_eq (input : Input) (analyze : ByteAnalyzer)
    (fuel : Nat) (state : DomainState) (previous : PreviousBytes analyze) :
    cachedRounds input analyze fuel state previous = state.solve (rule input analyze) fuel := by
  induction fuel generalizing state previous with
  | zero => rfl
  | succ fuel ih =>
    cases started : state.start? with
    | none => simp only [cachedRounds,State.solve,started]
    | some pair =>
      rcases pair with ⟨run,active⟩
      simp only [cachedRounds,State.solve,started,ih,evaluateCached_eq]

structure Result where
  ranges : CooperativeRange.Table
  content : FlowPlan
  layouts : Layouts
  report : Report
  steps : Nat
  exhausted : Bool

/-- Domain fuel is distinct from the byte solver's transfer budget. Exhaustion
    remains observable and does not publish a falsely closed coupled result.
    The fallback reuses only the independent conservative source analyses. -/
private def solveUsing (input : Input) (analyzeBytes : ByteAnalyzer)
    (run : DomainState → DomainSolution) : Result :=
  let seed := input.ranges.map (·.resultRanges) |>.getD {}
  let initial : DomainState := .initial [.ranges,.bytes,.layouts]
    (fun key => if key == .ranges then some (.ranges seed) else none)
  let solved := run initial
  let report := solved.state.report
  let closed := report.closure == .closed
  let content := if closed then byteValue ((solved.state.snapshot.lookup .bytes).value)
    else analyzeBytes {} none
  let layouts := if closed then layoutValue ((solved.state.snapshot.lookup .layouts).value) else {}
  {ranges := if closed then rangeValue ((solved.state.snapshot.lookup .ranges).value) else seed,
    content,layouts,report,
    steps := solved.steps, exhausted := solved.exhausted}

private def solve (input : Input) (budget : Nat)
    (analyzeBytes : ByteAnalyzer) : Result :=
  solveUsing input analyzeBytes (fun initial => initial.solve (rule input analyzeBytes) budget)

private def solveCached (input : Input) (budget : Nat)
    (analyzeBytes : ByteAnalyzer) : Result :=
  solveUsing input analyzeBytes (fun initial => cachedRounds input analyzeBytes budget initial none)

private theorem solveCached_eq (input : Input) (budget : Nat)
    (analyzeBytes : ByteAnalyzer) :
    solveCached input budget analyzeBytes = solve input budget analyzeBytes := by
  apply congrArg (solveUsing input analyzeBytes)
  funext initial
  exact cachedRounds_eq input analyzeBytes budget initial none

/-- Source certification is performed before constructing the shared handle.
    The original range certificate is fixed for this invocation; the range
    domain's later tables remain separate arguments to byte analysis. -/
private def checkedInput (input : Input) : Input :=
  {input with ranges := input.ranges.filter fun plan =>
    plan.matchesBody (IR.Body.compile (IR.Code.compile input.source) plan.fork)}

/-- Cold analysis retains the independent candidate order on every round. -/
def analyzeCold (input : Input) (budget : Nat := 48) : Result :=
  let input := checkedInput input
  let control := MemoryBytes.ControlCache.prepare input.tree input.source input.lines input.ranges input.byteBudget true
  solveCached input budget (fun ranges _ => control.analyze ranges (profile := input.profile))

/-- Cold control preparation can be shared or recreated on every rule firing,
    with equality of the complete result even when the domain fuel is exhausted. -/
theorem analyzeCold_eq_fresh (input : Input) (budget : Nat) :
    analyzeCold input budget =
      let input := checkedInput input
      solve input budget (fun ranges _ => MemoryBytes.analyze input.tree input.source input.lines
        input.ranges input.byteBudget ranges (profile := input.profile)) := by
  unfold analyzeCold
  rw [solveCached_eq]
  exact congrArg (solve (checkedInput input) budget) (funext fun ranges => funext fun _ =>
    MemoryBytes.ControlCache.analyze_eq
      (MemoryBytes.ControlCache.prepare (checkedInput input).tree (checkedInput input).source
        (checkedInput input).lines (checkedInput input).ranges (checkedInput input).byteBudget true)
      ranges true (checkedInput input).profile)

/-- Only the previous declaration proposal crosses a scalar-domain round.
    Every attempted byte solution uses the current table and the original
    closed-edge and publication checks. Exhaustion requests a fresh cold solve. -/
def analyze (input : Input) (budget : Nat := 48) : Result :=
  let input := checkedInput input
  let control := MemoryBytes.ControlCache.prepare input.tree input.source input.lines input.ranges input.byteBudget true
  solveCached input budget (fun ranges hint => control.analyzeWithProposal hint ranges (profile := input.profile))

/-- Hoisting the immutable preparation also preserves the full result for the
    proposal-driven schedule, including its separate attempt diagnostics. -/
theorem analyze_eq_fresh (input : Input) (budget : Nat) :
    analyze input budget =
      let input := checkedInput input
      solve input budget (fun ranges hint =>
        (MemoryBytes.ControlCache.prepare input.tree input.source input.lines input.ranges input.byteBudget true).analyzeWithProposal
          hint ranges (profile := input.profile)) := by
  unfold analyze
  rw [solveCached_eq]

end Decompiler.Reading.Cooperative
