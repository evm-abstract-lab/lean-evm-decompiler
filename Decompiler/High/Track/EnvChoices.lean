import Decompiler.High.Track.EnvGroup
import Decompiler.High.Track.LoopScan

namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Decompiler.High.Track.choose from Decompiler.High.Track.Control
open private Decompiler.High.Track.Decisions.pay from Decompiler.High.Track.EnvSteps

variable {q : Names} {u v e f c : EvmLang.High.Expr} {out : Option Key} {k : Nat} {fees : List Fee}

/-- Re-enter the analysis after a certified loop or compound expression.
    Its updates are visible, but no fact from the incoming frame survives. -/
theorem Yields.again (verified : Scoped.Cert false [] e) : Yields [] e e := by
  intro src d s x a b r _ next
  refine verified.keep (m := s.memory) r rfl (by simp) ?_
  intro t m vs _ ready eq
  subst m
  exact next ready (by simp [Holds])

theorem Safe.fresh (q : Names) (clean : Safe [] u v) : Safe q u v :=
  fun r _ => clean r (by simp [Holds])

theorem Yields.tuple {es} (q : Names) (ok : admissibleList true k es = true) :
    Yields q (.tuple es) (.tuple es) := by
  intro src d s x a b r pre after
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply Scoped.Follows.complete
  intro n
  apply Scoped.arguments r ok
  intro vs _
  exact .ofRun (Run.step (liveStep r rfl) (liveStep r rfl) (after r pre))

theorem Yields.priced (ok : Yields q u v) :
    Yields q (.meter fees u) (.meter fees v) :=
  fun r h next => Decompiler.High.Track.Decisions.pay _ r h (fun live kept => ok live kept next)

theorem Yields.both (test : admissible true k c = true) (yes : Yields q e f) (no : Yields q u v) :
    Yields q (.branch c e u) (.branch c f v) :=
  fun r h next => Decompiler.High.Track.choose r test (fun _ => yes r h next) (fun _ => no r h next)

theorem Yields.seq (first : Yields q e f) (tail : Yields q u v) :
    Yields q (.seq e u) (.seq f v) := by
  intro src d s x a b r h next
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first r h
  intro t vs live kept
  exact Run.step (liveStep live rfl) (liveStep live rfl) (tail live kept next)

theorem Safe.discard (first : Yields q e f) (tail : Safe q u v) :
    Safe q (.seq e u) (.seq f v) := by
  intro src d s x ks r h
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first r h
  intro t vs live kept
  exact Run.step (liveStep live rfl) (liveStep live rfl) (tail live kept)

theorem Gives.seq (first : Yields q e f) (tail : Gives q u v out) :
    Gives q (.seq e u) (.seq f v) out := by
  intro src d s x a b r h next
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first r h
  intro t vs live kept
  exact Run.step (liveStep live rfl) (liveStep live rfl) (tail live kept next)

end Decompiler.High.Track.Decisions
