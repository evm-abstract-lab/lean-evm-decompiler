import Decompiler.High.Track.WhileTest

/-!
The result binding on the left and the sequence on the right enclose
the same paid counter initialization. Both machines reach their first
loop boundary with the very same scalar, including non-word values.
-/
namespace Decompiler.High.Track.WhileTest
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private install now from Decompiler.High.Track.WhileTest

theorem start (p : Counter) (result : Nat) (fees : List Fee) (init : Expr)
    (ok : admissible true 65536 init = true) :
    p.Starts result
      (.meter fees (.bind true [some p.index] init (.loop [.number] p.original)))
      (.meter fees (.bind true [some p.index] init (.whileDo p.condition p.iteration))) := by
  intro d d' s live x y eq a b u v
  apply Outline.beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
  apply Repeat.priced live eq
  intro t active _
  apply Outline.before (now active rfl) (now active rfl)
  apply Choice.scalar ok active (fun i _ => Condition.locals eq i)
  intro w _
  apply Outline.before (install active) (install active)
  apply Outline.before (now active rfl) (now active rfl)
  exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,active,active,.success .start⟩

end Decompiler.High.Track.WhileTest
