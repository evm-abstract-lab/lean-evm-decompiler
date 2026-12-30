import Decompiler.High.Outline.WordLoop
import Decompiler.High.Simplify.Stack

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

/-- Bind all three outgoing scalars before updating the loop registers.
    Continue drops only the temporary bindings, leaving the outer locals intact. -/
theorem back {d : Document} {s : State} (live : s.isDone = false)
    (c : Template) (i : Nat) (captured : Bool) (x : Locals) (a : List Kont) (old next : Words) :
    Silent d (machine s (old.locals i x) (frame c i captured a) (.values next.values))
      (machine s (next.locals i x) a (.runLoop (.repeatBody (body c i captured)))) := by
  let boundary := Kont.boundary (.repeatBody (body c i captured)) :: a
  let ks := Kont.pop 3 :: boundary
  let env (w : Words) := next.locals (i+3) (w.locals i x)
  have bind : d.step (machine s (old.locals i x) (frame c i captured a) (.values next.values)) =
      some (machine s (env old) ks (.eval (update i)),[]) := by
    rw [step_live live]; rfl
  have move (u v : Words) (n t : Nat) (val : Scalar) {rest : Expr}
      (read : (env u).lookup t = some val)
      (write : Simplify.update.run n val (env u) = some (env v)) :
      Silent d (machine s (env u) ks (.eval (.seq (.assign n (.var t)) rest)))
        (machine s (env v) ks (.eval rest)) := by
    let k := Kont.next rest :: ks
    have get : d.step (machine s (env u) (.assign n::k) (.eval (.var t))) =
        some (machine s (env u) (.assign n::k) (.values [val]),[]) := by
      rw [step_live live]
      change (do let w ← (env u).lookup t
                 some (machine s (env u) (.assign n::k) (.values [w]),[])) = _
      rw [read]; rfl
    have put : d.step (machine s (env u) (.assign n::k) (.values [val])) =
        some (machine s (env v) k (.values [.unit]),[]) := by
      rw [step_live live,Simplify.update.step,write]; rfl
    refine (Silent.one (b := machine s (env u) k (.eval (.assign n (.var t)))) ?_).then
      ((Silent.one ?_).then ((Silent.one get).then ((Silent.one put).then (.one ?_))))
    all_goals rw [step_live live]; rfl
  have resume : Silent d (machine s (env next) ks (.eval .nextIter))
      (machine s (next.locals i x) a (.runLoop (.repeatBody (body c i captured)))) := by
    refine (Silent.one (b := machine s (env next) ks (.transfer none)) ?_).then
      ((Silent.one (b := machine s (next.locals i x) boundary (.transfer none)) ?_).then (.one ?_))
    all_goals rw [step_live live]; rfl
  let first : Words := ⟨next.src,old.dst,old.size⟩
  let second : Words := ⟨next.src,next.dst,old.size⟩
  apply (Silent.one bind).then
  unfold update
  refine (move old first i (i+3) next.src ?_ ?_).then <|
    (move first second (i+1) (i+4) next.dst ?_ ?_).then <|
    (move second next (i+2) (i+5) next.size ?_ ?_).then resume
  all_goals
    simp [env,first,second,Words.locals,List.lookup,Simplify.update.cons,Nat.add_assoc,
      beq_eq_false_iff_ne.mpr (show i+1 ≠ i by simp),
      beq_eq_false_iff_ne.mpr (show i+2 ≠ i by simp)]

end Decompiler.High.Outline.WordLoop
