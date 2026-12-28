import Decompiler.High.Track.EnvSteps

/-!
A conditional or a message can deliver several values at a time.
Only preserve caller fields that remain visible outside every inner
binding. The new values carry no assumed environment facts.
-/
namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

def Yields (q : Names) (u v : EvmLang.High.Expr) : Prop :=
  ∀ {src d s x a b}, Ready src s → Holds q s x →
    (∀ {t vs}, Ready src t → Holds q t x →
      Run d (machine t x a (.values vs)) (machine t x b (.values vs))) →
    Run d (machine s x a (.eval u)) (machine s x b (.eval v))

def free (q : Names) (names : List (Option Nat)) : Bool :=
  names.all (fun n => n.all fun i => q.all (fun p => p.1 != i))

theorem Gives.yields {q u v k} (first : Gives q u v k) : Yields q u v :=
  fun r h next => first r h (fun rt kept _ => next rt kept)

end Decompiler.High.Track.Decisions
