import Decompiler.High.Simplify.Scope

/-!
Rename operands, never combine or skip charges. In particular, equality
must include failed evaluation, every intermediate expansion of memory,
and the failure state produced by a strict return-data range.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow

inductive Bill (q : Scope) : List Fee → List Fee → Prop where
  | nil : Bill q [] []
  | cons {f g fs gs} :
      (∀ {x y : Locals}, q.agree x y → ∀ s : State, charge x s f = charge y s g) →
      Bill q fs gs → Bill q (f::fs) (g::gs)

theorem Bill.keep {q : Scope} {fs : List Fee} (paid : fs.all q.keepFee = true) :
    Bill q fs fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨yes,rest⟩ := (Bool.and_eq_true _ _).mp paid
    exact .cons (fun agree s => agree.fee s yes) (ih rest)

theorem Bill.length {q fs gs} (h : Bill q fs gs) : fs.length = gs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

end Decompiler.High.Simplify
