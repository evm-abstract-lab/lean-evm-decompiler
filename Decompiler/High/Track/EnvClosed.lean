import Decompiler.High.Track.EnvGroup

/-! A statically failing guard cannot run its sequential successor.
    Require an actual exit derivation for the selected arm. A
    failed predicate or a successful lookup alone is insufficient. -/
namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Decompiler.High.Track.Decisions.pay Decompiler.High.Track.Decisions.chosen
  from Decompiler.High.Track.EnvSteps

def Stops (q : Names) (u v : EvmLang.High.Expr) : Prop :=
  ∀ {src d s x a b}, Ready src s → Holds q s x →
    Run d (machine s x a (.eval u)) (machine s x b (.eval v))

namespace Stops
variable {q : Names} {u v c e f : EvmLang.High.Expr} {fees : List Fee} {key : Option Key} {n k : Nat}

theorem closed (ok : Tail true (fun _ _ => True) u u) : Stops q u u :=
  fun r _ => ok r trivial (by simp)

theorem priced (ok : Stops q u v) : Stops q (.meter fees u) (.meter fees v) :=
  fun r h => Decompiler.High.Track.Decisions.pay _ r h (fun live kept => ok live kept)

theorem pick (test : admissible true k c = true) (decision : Test q c)
    (part : Stops q (if decision.val then e else u) v) : Stops q (.branch c e u) v :=
  fun r h => Decompiler.High.Track.Decisions.chosen test decision r h (part r h)

theorem bind (first : Gives q e f key) (rest : Stops (push q n key) u v) :
    Stops q (.bind false [some n] e u) (.bind false [some n] f v) := by
  intro src d s x a b r h
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first r h
  intro t w live kept word
  have enter (body ks) : d.step (machine t x (.bind [some n] body::ks) (.values [w])) =
      some (machine t ((n,w)::x) (.pop 1::ks) (.eval body),[]) := by
    apply liveStep live; cases w <;> rfl
  exact Run.step (enter u a) (enter v b) (rest live (kept.add n word))

theorem skip (head : Stops q e f) : Safe q (.seq e u) f := by
  intro src d s x ks r h
  exact Run.left r.live (.one (liveStep r rfl)) (head r h)

end Stops
end Decompiler.High.Track.Decisions
