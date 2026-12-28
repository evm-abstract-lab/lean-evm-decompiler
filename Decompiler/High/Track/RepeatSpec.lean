import Decompiler.High.Track.Steps
import Decompiler.High.Outline.Payments

/-!
The value of a pure local calculation on successful completion. Fees
affect whether it completes, never the chosen scalar or tuple itself.
Only the measured evaluator witnesses can enter the transformation.
-/
namespace Decompiler.High.Track.Repeat
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

def result (m : ByteArray) (x : Locals) : EvmLang.High.Expr → Option (List Scalar)
  | .meter _ e => result m x e
  | .branch c a b => do
    let .boolean flag ← fetch m x c | none
    if flag then result m x a else result m x b
  | .tuple es => readTerms (some (.bytes m.data.toList)) x es
  | e => (fetch m x e).map (fun v => [v])
termination_by structural e => e

/-- Do not assume expression totality or a sufficient gas balance. The
    paired machine execution must supply the exact list on both sides. -/
structure Evaluates (e : EvmLang.High.Expr) (arity : Nat) : Prop where
  run : ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
      {R : Machine → Machine → Prop}, s.isDone = false → Scope.agree {} x y →
    (∀ {t : State} {vs : List Scalar}, t.isDone = false → t.memory = s.memory →
      result s.memory x e = some vs → vs.length = arity →
      Pair d d' R (machine t x a (.values vs)) (machine t y b (.values vs))) →
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e))

abbrev Recognize := (e : EvmLang.High.Expr) → (arity : Nat) → Option (PLift (Evaluates e arity))

def Closes (e : EvmLang.High.Expr) : Prop :=
  ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont} {R : Machine → Machine → Prop},
    s.isDone = false → Scope.agree {} x y →
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e))

end Decompiler.High.Track.Repeat
