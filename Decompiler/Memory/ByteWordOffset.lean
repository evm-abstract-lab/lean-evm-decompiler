import Decompiler.Reading.WordLayout
import Decompiler.Simplify

namespace Decompiler.MemoryBytes.ByteWordOffset

open EvmSemantics

/-- A strict word-arithmetic relative-address proposal. The certified
    normalizer collects constant offsets before cancellation; the final
    scalar rewrite removes a resulting zero addition or folds literals.
    This preserves failed evaluation as well as every successful word.

    The result remains a difference modulo 2^256. Clients must independently
    prove natural containment or natural separation before interpreting it
    as a byte-window relation. -/
def relative (base point : Expr) : Expr :=
  let candidate := Reading.WordLayout.normalize
    (.binary 3 (Reading.WordLayout.normalize point) (Reading.WordLayout.normalize base))
  match candidate with
  | .binary op left right => (Expr.reduceBinary op left right).val
  | other => other

theorem relative_eval (env : SSA.Ref → UInt256) (base point : Expr) :
    (relative base point).eval env = (Expr.binary 3 point base).eval env := by
  let candidate := Reading.WordLayout.normalize
    (.binary 3 (Reading.WordLayout.normalize point) (Reading.WordLayout.normalize base))
  have normalized : candidate.eval env = (Expr.binary 3 point base).eval env := by
    dsimp only [candidate]
    rw [Reading.WordLayout.normalize_eval]
    simp only [Expr.eval,Reading.WordLayout.normalize_eval]
  change (match candidate with
    | .binary op left right => (Expr.reduceBinary op left right).val
    | other => other).eval env = _
  cases shape : candidate <;> rw [shape] at normalized
  case binary op left right =>
    exact ((Expr.reduceBinary op left right).property env).trans normalized
  all_goals exact normalized

end Decompiler.MemoryBytes.ByteWordOffset
