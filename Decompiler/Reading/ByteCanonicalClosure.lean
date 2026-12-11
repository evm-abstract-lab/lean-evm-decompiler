import Decompiler.Reading.ByteCanonical
import Decompiler.Reading.ByteCanonicalChoices
import Decompiler.Reading.ByteCanonicalRanges
import Decompiler.Reading.ByteCanonicalRangeCache
import Decompiler.Reading.ByteCanonicalConditionalPadding
import Decompiler.Memory.ByteNormalizeFacts

namespace Decompiler.Reading.ByteCanonical

open MemoryBytes MemoryBytes.ByteNormalize

/-- Canonicalization may expose a fresh slice after a word resolver succeeds;
    ordinary byte normalization may in turn expose adjacent pieces. Both
    consumers participate in the same checked iteration rather than assuming
    that one traversal has already propagated all newly available facts. -/
def closureStep (facts : List Fact) (resolve : WordBytes) (value : Value) : Value :=
  let refined := Ranges.facts facts
  normalizeUnder refined
    (ConditionalPadding.pass refined
      (Choices.specialize refined (canonicalizeValue refined resolve (Ranges.value facts value))))

theorem closureStep_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (resolve : WordBytes) (resolved : resolve.Holds env)
    (value : Value) :
    Same ((closureStep facts resolve value).eval env) (value.eval env) := by
  have known := Ranges.facts_sound env.words facts valid
  have same := (normalizeUnder_sound env (Ranges.facts facts) known _).trans
    ((ConditionalPadding.pass_same env (Ranges.facts facts) known _).trans
      ((Choices.specialize_same env (Ranges.facts facts) known _).trans
        (canonicalizeValue_same env (Ranges.facts facts) known resolve resolved (Ranges.value facts value))))
  rw [Ranges.value_eval env facts valid] at same
  exact same

/-- Charge structural passes, never runtime byte lengths or storage-loop
    iterations. This is an explicit resource budget, not a claim that an
    arbitrary caller-supplied resolver must converge within the allowance. -/
def closureFuel (value : Value) : Nat := min 127 (2 * value.nodes) + 1

/-- The range context and transported facts are immutable for a complete
    normalization attempt. Only the value changes during its fixed point.
    Branch-specific assumptions are still prepared inside `context.value`. -/
private def preparedClosureStep {facts : List Fact} (context : RangeCache.Prepared facts)
    (refined : List Fact) (resolve : WordBytes) (value : Value) : Value :=
  normalizeUnder refined
    (ConditionalPadding.pass refined
      (Choices.specialize refined (canonicalizeValue refined resolve (context.value value))))

private theorem preparedClosureStep_eq {facts : List Fact} (context : RangeCache.Prepared facts)
    (refined : List Fact) (checked : refined = Ranges.facts facts)
    (resolve : WordBytes) (value : Value) :
    preparedClosureStep context refined resolve value = closureStep facts resolve value := by
  simp only [preparedClosureStep,checked,RangeCache.Prepared.value_eq,closureStep]

def canonicalizeWithFuel (facts : List Fact) (resolve : WordBytes)
    (fuel : Nat) (value : Value) : Analysis.FixedPoint.Result Value :=
  match fuel with
  | 0 => {candidate := value,stable := false,steps := 0}
  | fuel+1 =>
      let context := RangeCache.prepare facts
      let refined := context.facts
      Analysis.FixedPoint.iterate (preparedClosureStep context refined resolve) (fuel+1) value

/-- This equality includes the candidate, stability flag and charged steps
    for every fuel. It preserves the historical iterator and all refusal
    behavior while sharing fact preparation across expressions and rounds. -/
theorem canonicalizeWithFuel_eq (facts : List Fact) (resolve : WordBytes)
    (fuel : Nat) (value : Value) :
    canonicalizeWithFuel facts resolve fuel value =
      Analysis.FixedPoint.iterate (closureStep facts resolve) fuel value := by
  have same : preparedClosureStep (RangeCache.prepare facts)
      (RangeCache.prepare facts).facts resolve = closureStep facts resolve := by
    funext current
    exact preparedClosureStep_eq _ _ (RangeCache.Prepared.facts_eq _) resolve current
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [canonicalizeWithFuel,same]

def canonicalizeReport (facts : List Fact) (resolve : WordBytes)
    (value : Value) : Analysis.FixedPoint.Result Value :=
  canonicalizeWithFuel facts resolve (closureFuel value) value

/-- Only a value whose next actual combined pass is unchanged is admitted.
    A limited attempt retains the exact input; its report remains available
    so that a consumer cannot present resource exhaustion as convergence. -/
def canonicalize (facts : List Fact) (resolve : WordBytes) (value : Value) : Value :=
  (canonicalizeReport facts resolve value).accepted value

theorem canonicalizeWithFuel_steps_le (facts : List Fact) (resolve : WordBytes)
    (fuel : Nat) (value : Value) :
    (canonicalizeWithFuel facts resolve fuel value).steps ≤ fuel := by
  simpa only [canonicalizeWithFuel_eq] using
    Analysis.FixedPoint.iterate_steps_le (closureStep facts resolve) fuel value

theorem canonicalizeReport_fixed (facts : List Fact) (resolve : WordBytes)
    (value : Value) (stable : (canonicalizeReport facts resolve value).stable = true) :
    closureStep facts resolve (canonicalizeReport facts resolve value).candidate =
      (canonicalizeReport facts resolve value).candidate := by
  simpa only [canonicalizeReport,canonicalizeWithFuel_eq] using
    Analysis.FixedPoint.stable_fixed (closureStep facts resolve) (closureFuel value) value
      (by simpa only [canonicalizeReport,canonicalizeWithFuel_eq] using stable)

theorem canonicalize_fixed_or_original (facts : List Fact) (resolve : WordBytes)
    (value : Value) :
    closureStep facts resolve (canonicalize facts resolve value) =
      canonicalize facts resolve value ∨ canonicalize facts resolve value = value := by
  simpa only [canonicalize,canonicalizeReport,canonicalizeWithFuel_eq] using
    Analysis.FixedPoint.accepted_fixed_or_original (closureStep facts resolve) (closureFuel value) value

/-- Idempotence covers both a checked fixed point and a deliberately unchanged
    limited attempt. Only `canonicalizeReport_fixed` certifies convergence. -/
theorem canonicalize_idempotent (facts : List Fact) (resolve : WordBytes) (value : Value) :
    canonicalize facts resolve (canonicalize facts resolve value) =
      canonicalize facts resolve value := by
  simpa only [canonicalize,canonicalizeReport,canonicalizeWithFuel_eq] using
    Analysis.FixedPoint.accepted_idempotent (closureStep facts resolve) closureFuel
      (fun _ => Nat.zero_lt_succ _) value

/-- Even the diagnostic candidate preserves success/failure and every byte.
    The relation is proved for the actual production iterator. -/
theorem canonicalizeWithFuel_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (resolve : WordBytes) (resolved : resolve.Holds env)
    (fuel : Nat) (value : Value) :
    Same ((canonicalizeWithFuel facts resolve fuel value).candidate.eval env) (value.eval env) := by
  simpa only [canonicalizeWithFuel_eq] using
    Analysis.FixedPoint.iterate_related (closureStep facts resolve)
      (fun left right => Same (left.eval env) (right.eval env))
      (fun _ => Same.refl _) (fun first second => first.trans second)
      (closureStep_same env facts valid resolve resolved) fuel value

theorem canonicalizeReport_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (resolve : WordBytes) (resolved : resolve.Holds env)
    (value : Value) :
    Same ((canonicalizeReport facts resolve value).candidate.eval env) (value.eval env) :=
  canonicalizeWithFuel_same env facts valid resolve resolved (closureFuel value) value

theorem canonicalize_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (resolve : WordBytes) (resolved : resolve.Holds env)
    (value : Value) :
    Same ((canonicalize facts resolve value).eval env) (value.eval env) := by
  simpa only [canonicalize,canonicalizeReport,canonicalizeWithFuel_eq] using
    Analysis.FixedPoint.accepted_related (closureStep facts resolve)
      (fun left right => Same (left.eval env) (right.eval env))
      (fun _ => Same.refl _) (fun first second => first.trans second)
      (closureStep_same env facts valid resolve resolved) (closureFuel value) value

theorem canonicalize_bytes (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (resolve : WordBytes) (resolved : resolve.Holds env)
    (value : Value) :
    ((canonicalize facts resolve value).eval env).map Sequence.toBytes =
      (value.eval env).map Sequence.toBytes :=
  (canonicalize_same env facts valid resolve resolved value).bytes

end Decompiler.Reading.ByteCanonical
