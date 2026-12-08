import Std

namespace Decompiler.Analysis.FixedPoint

variable {α : Type}

/-- A bounded rewrite attempt. `stable` is established by comparing the next
    actual rewrite with the current value; exhausting fuel is not stability. -/
structure Result (α : Type) where
  candidate : α
  stable : Bool
  steps : Nat
  deriving Repr, DecidableEq

/-- Consumers that require a closed normal form can retain the original value
    when the attempted normalization did not finish. The candidate is retained
    in the report for diagnostics, not silently admitted as a fixed point. -/
def Result.accepted (result : Result α) (original : α) : α :=
  if result.stable then result.candidate else original

def iterate [DecidableEq α] (step : α → α) : Nat → α → Result α
  | 0, value => {candidate := value, stable := false, steps := 0}
  | fuel+1, value =>
    let next := step value
    if next = value then {candidate := value, stable := true, steps := 1}
    else
      let result := iterate step fuel next
      {result with steps := result.steps+1}

theorem iterate_steps_le [DecidableEq α] (step : α → α) (fuel : Nat) (value : α) :
    (iterate step fuel value).steps ≤ fuel := by
  induction fuel generalizing value with
  | zero => simp [iterate]
  | succ fuel ih =>
    by_cases equal : step value = value
    · simp [iterate, equal]
    · simpa [iterate, equal] using Nat.add_le_add_right (ih (step value)) 1

theorem stable_fixed [DecidableEq α] (step : α → α) (fuel : Nat) (value : α)
    (stable : (iterate step fuel value).stable = true) :
    step (iterate step fuel value).candidate = (iterate step fuel value).candidate := by
  induction fuel generalizing value with
  | zero => simp [iterate] at stable
  | succ fuel ih =>
    by_cases equal : step value = value
    · simp [iterate, equal]
    · simpa [iterate, equal] using ih (step value) (by simpa [iterate, equal] using stable)

/-- A reusable preservation theorem for the actual bounded iterator, including
    its incomplete candidates. The relation may express byte equality with
    failure preservation, abstract refinement, or another transitive contract. -/
theorem iterate_related [DecidableEq α] (step : α → α) (relation : α → α → Prop)
    (reflexive : ∀ value, relation value value)
    (transitive : ∀ {a b c}, relation a b → relation b c → relation a c)
    (preserves : ∀ value, relation (step value) value)
    (fuel : Nat) (value : α) :
    relation (iterate step fuel value).candidate value := by
  induction fuel generalizing value with
  | zero => exact reflexive value
  | succ fuel ih =>
    by_cases equal : step value = value
    · simpa [iterate, equal] using reflexive value
    · simpa [iterate, equal] using transitive (ih (step value)) (preserves value)

theorem accepted_related [DecidableEq α] (step : α → α) (relation : α → α → Prop)
    (reflexive : ∀ value, relation value value)
    (transitive : ∀ {a b c}, relation a b → relation b c → relation a c)
    (preserves : ∀ value, relation (step value) value)
    (fuel : Nat) (value : α) :
    relation ((iterate step fuel value).accepted value) value := by
  unfold Result.accepted
  split
  · exact iterate_related step relation reflexive transitive preserves fuel value
  · exact reflexive value

theorem accepted_fixed_or_original [DecidableEq α]
    (step : α → α) (fuel : Nat) (value : α) :
    step ((iterate step fuel value).accepted value) =
      (iterate step fuel value).accepted value ∨
      (iterate step fuel value).accepted value = value := by
  unfold Result.accepted
  split
  · exact Or.inl (stable_fixed step fuel value ‹_›)
  · exact Or.inr rfl

theorem iterate_of_fixed [DecidableEq α] (step : α → α) (fuel : Nat) (value : α)
    (fixed : step value = value) (positive : 0 < fuel) :
    iterate step fuel value = {candidate := value, stable := true, steps := 1} := by
  cases fuel with
  | zero => omega
  | succ fuel => simp [iterate, fixed]

/-- Idempotence of the admitted result does not certify every attempt as
    stable: an incomplete attempt deliberately returns the unchanged input. -/
theorem accepted_idempotent [DecidableEq α] (step : α → α) (budget : α → Nat)
    (positive : ∀ value, 0 < budget value) (value : α) :
    let result := (iterate step (budget value) value).accepted value
    (iterate step (budget result) result).accepted result = result := by
  dsimp only
  by_cases stable : (iterate step (budget value) value).stable = true
  · have admitted : (iterate step (budget value) value).accepted value =
        (iterate step (budget value) value).candidate := by
      simp [Result.accepted, stable]
    rw [admitted]
    rw [iterate_of_fixed step _ _ (stable_fixed step _ _ stable) (positive _)]
    rfl
  · have retained : (iterate step (budget value) value).accepted value = value := by
      simp [Result.accepted, stable]
    rw [retained]
    exact retained

end Decompiler.Analysis.FixedPoint
