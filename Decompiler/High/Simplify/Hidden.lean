import Decompiler.High.Simplify.Fragment

/-!
An environment read may be evaluated directly at its original position.
Its result is unknown. Hiding its name requires a fresh binding and a
checked continuation, including all price operands.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High

theorem Extension.hide (n : Nat) (w : Scalar) :
    Extension {} (Scope.hide n) [(n,w)] [] where
  table := rfl
  grows := Nat.zero_le _
  left := by simp [Scope.hide]
  right := by simp
  nonempty := by simp
  agrees := by
    intro x y same i
    by_cases h : i = n
    · subst i
      simp [Scope.hide, Scope.visible, Scope.tracks]
    · have agree := same i
      simpa [Scope.hide, Scope.visible, Scope.tracks, List.lookup, h, Ne.symm h, beq_eq_false_iff_ne.mpr h] using agree

end Decompiler.High.Simplify
