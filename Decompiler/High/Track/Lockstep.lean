import Batteries.Tactic.OpenPrivate
import Decompiler.High.Track.Run

/-!
Postcompose a checked optimization with a lockstep change of representation.
The synchronized part may execute arbitrarily many child instructions.
No finite budget is imposed on the original continuation.
-/
namespace Decompiler.High.Track.Run
open EvmLang.High EvmSemantics EVM Flow
open private Walk Walk.closed from Decompiler.High.Track.Run

def Lockstep (d : Document) (R : Machine → Machine → Prop) : Prop :=
  ∀ x y, R x y → x.done = y.done ∧ ∀ t es, d.step x = some (t,es) →
    ∃ u, d.step y = some (u,es) ∧ R t u

variable {d : Document} {x y z : Machine} {R : Machine → Machine → Prop}

theorem followed (start : Run d x y) (stable : Lockstep d R) (current : R y z) :
    Run d x z := by
  obtain ⟨k,start⟩ := start
  induction start generalizing z with
  | same =>
    apply Run.sync R current
    intro p q h
    obtain ⟨done,step⟩ := stable _ _ h
    exact ⟨done,fun a es hit => by
      obtain ⟨b,other,rest⟩ := step _ _ hit
      exact ⟨b,other,.inl rest⟩⟩
  | closed done fail =>
    exact ⟨_,Walk.closed (done.trans (stable _ _ current).1) fail⟩
  | paid one two _ ih =>
    obtain ⟨t,hit,rest⟩ := (stable _ _ current).2 _ _ two
    exact Run.step one hit (ih rest)
  | before live step _ ih =>
    exact Run.left ((stable _ _ current).1.symm.trans live) (.one step) (ih current)
  | after live step _ ih =>
    obtain ⟨t,hit,rest⟩ := (stable _ _ current).2 _ _ step
    exact Run.right live (.one hit) (ih rest)
  | @sync x y S post first advance resume ih =>
    apply Run.sync (fun a b => ∃ c, S a c ∧ R c b) ⟨_,first,current⟩
    rintro p q ⟨m,h,r⟩
    obtain ⟨done,step⟩ := advance _ _ h
    refine ⟨done.trans (stable _ _ r).1,?_⟩
    intro t es hit
    obtain ⟨u,one,progress⟩ := step _ _ hit
    obtain ⟨v,two,next⟩ := (stable _ _ r).2 _ _ one
    refine ⟨v,two,?_⟩
    rcases progress with again | ⟨i,endAt⟩
    · exact .inl ⟨_,again,next⟩
    · exact .inr (ih i t u endAt next)

end Decompiler.High.Track.Run
