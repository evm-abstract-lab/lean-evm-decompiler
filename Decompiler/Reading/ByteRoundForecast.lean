import Decompiler.Memory.ByteFlow
import Decompiler.Memory.CooperativeRangeEquality

namespace Decompiler.Reading.ByteRoundForecast

open EvmSemantics MemoryBytes

/- Equality covers both complete catalogs, phase, control mode, fallback,
    selected slots and cells, and their exact order. -/
deriving instance DecidableEq for CandidateHint

abbrev Table := CooperativeRange.Table

structure Guess where
  input : Table
  /-- A site changed while calculating the guess. Most calls with an unrelated
      table reject at this lookup before comparing thousands of buckets. -/
  witness : Nat

private def sampledAdd : Expr → Option Nat
  | .binary 0x01 (.ref (.word site)) (.lit _) | .binary 0x01 (.lit _) (.ref (.word site)) => some site
  | _ => none

structure Opportunity where
  producer : Nat
  atom : Nat
  expression : Expr

/-- A load can already contain an expanded address involving an earlier sampled
    word. Predict an ensuing range version only for an immediately preceding
    physical ADD supplying that load, and only when the source atom changed.
    This calculation supplies no range fact. Even an arbitrary wrong address,
    stale word or malformed instruction list can only cause an unconsumed task. -/
def opportunities (lines : Array SSA.Line) (first : FlowPlan) : Array Opportunity := Id.run do
  let mut found := #[]
  for i in [:lines.size-1] do
    let some producer := lines[i]? | continue
    if producer.instruction.opcode != 0x01 then continue
    let some consumer := lines[i+1]? | continue
    if consumer.instruction.opcode != 0x51 || consumer.pc != producer.pc+producer.instruction.size ||
        consumer.inputs.head? != some (.word producer.pc) then continue
    let some expression := (first.accessArgs[consumer.pc]?.bind (·[0]?)).join | continue
    let some atom := sampledAdd expression | continue
    found := found.push ⟨producer.pc,atom,expression⟩
  return found

/-- Only changed operands can produce a forecast. Multiple distinct sites may
    rely on the same sampled word, so all predictions use the current table. -/
def guess (opportunities : Array Opportunity) (old current : Table) : Option Guess := Id.run do
  let mut predicted := current
  let mut witness := none
  for site in opportunities do
    if old[site.atom]? == current[site.atom]? then continue
    let some prior := predicted[site.producer]? | continue
    let bound := prior.meet (boundsWith (CooperativeRange.forExprs current [site.expression]) site.expression)
    if bound != prior then
      predicted := predicted.insert site.producer bound
      witness := some site.producer
  return witness.map fun site => ⟨predicted,site⟩

/-- The complete pure input consists of the entire range table and the
    optional proposal passed by the byte rule on that exact ticket. -/
structure Future {α : Type} (analyze : Table → Option CandidateHint → α) where
  predicted : Guess
  hint : Option CandidateHint
  task : Task α
  correct : task.get = analyze predicted.input hint

/-- Instantiate the future before resuming the scheduler, so repeated rule
    calls use the same task. The previous hint only predicts a future input. -/
@[noinline] def start {α : Type} (analyze : Table → Option CandidateHint → α)
    (predicted : Guess) (hint : Option CandidateHint) : Future analyze :=
  ⟨predicted,hint,Task.spawn (fun _ => analyze predicted.input hint),rfl⟩

/-- Check the entire optional hint and range table before retrieving a future
    result, including its proposal attempt, refusal and closure diagnostics. -/
@[noinline] def Future.resolve {α : Type} {analyze : Table → Option CandidateHint → α}
    (future : Future analyze) (requested : Table) (hint : Option CandidateHint) : α :=
  letI : DecidableEq Table := CooperativeRange.structuralDecEq
  if hint = future.hint then
    if requested[future.predicted.witness]? == future.predicted.input[future.predicted.witness]? &&
        decide (requested = future.predicted.input) then future.task.get else analyze requested hint
  else analyze requested hint

theorem Future.resolve_eq {α : Type} {analyze : Table → Option CandidateHint → α} (future : Future analyze)
    (requested : Table) (hint : Option CandidateHint) : future.resolve requested hint = analyze requested hint := by
  letI : DecidableEq Table := CooperativeRange.structuralDecEq
  unfold Future.resolve
  split
  · rename_i matchingHint
    split
    · rename_i hit
      have exactInput : requested = future.predicted.input :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
      rw [exactInput,matchingHint,future.correct]
    · rfl
  · rfl

end Decompiler.Reading.ByteRoundForecast
