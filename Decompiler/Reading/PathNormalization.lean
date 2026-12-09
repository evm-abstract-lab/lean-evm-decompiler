import Decompiler.Reading.CaptureJoins
import Decompiler.Expression

namespace Decompiler.Reading.PathNormalization

open EvmSemantics CaptureJoins

/-- The same typed predicate conversion used by regional source matching.
    Scalar preparation is supplied by the frontend; stripping ISZERO flips
    the requested polarity rather than changing its word-valued meaning. -/
def condition (normalize : Expr → Expr) (input : Expr × Bool) : Expr × Bool :=
  (normalize input.1).predicate input.2

def path (normalize : Expr → Expr) (input : Path) : Path :=
  input.map (condition normalize)

private theorem selected_iff (env : SSA.Ref → UInt256) (expression : Expr) (want : Bool) :
    (∃ word, expression.eval env = some word ∧ (word.toNat != 0) = want) ↔
      observesWord env expression want = some true := by
  cases computed : expression.eval env <;> simp [observesWord,computed]

/-- The actual normalizer preserves predicate failure, truth and falsity.
    Its scalar-equivalence premise includes the upstream alias, saved sample,
    and name equations; matching printed text is never such an equation. -/
theorem condition_observes (env : SSA.Ref → UInt256) (normalize : Expr → Expr)
    (agree : ∀ expression, (normalize expression).eval env = expression.eval env)
    (input : Expr × Bool) :
    observesWord env (condition normalize input).1 (condition normalize input).2 =
      observesWord env input.1 input.2 := by
  unfold condition
  rw [Expr.predicate_sound]
  simp only [observesWord,agree]

theorem condition_holds (env : SSA.Ref → UInt256) (normalize : Expr → Expr)
    (agree : ∀ expression, (normalize expression).eval env = expression.eval env)
    (input : Expr × Bool) :
    (∃ word, (condition normalize input).1.eval env = some word ∧
      (word.toNat != 0) = (condition normalize input).2) ↔
    (∃ word, input.1.eval env = some word ∧ (word.toNat != 0) = input.2) := by
  rw [selected_iff,selected_iff,condition_observes env normalize agree]

/-- Correctness of the mapped path consumed by CaptureRegions: every actual
    selected predicate, including its polarity and evaluation success, is
    equivalent before and after the supplied scalar preparation. Unselected
    branch predicates are not added to the path. -/
theorem path_holds (env : SSA.Ref → UInt256) (normalize : Expr → Expr)
    (agree : ∀ expression, (normalize expression).eval env = expression.eval env)
    (input : Path) : Path.Holds env (path normalize input) ↔ Path.Holds env input := by
  constructor
  · intro selected original member
    have matched := selected (condition normalize original)
      (List.mem_map.mpr ⟨original,member,rfl⟩)
    exact (condition_holds env normalize agree original).mp matched
  · intro selected normalized member
    obtain ⟨original,present,rfl⟩ := List.mem_map.mp member
    exact (condition_holds env normalize agree original).mpr (selected original present)

end Decompiler.Reading.PathNormalization
