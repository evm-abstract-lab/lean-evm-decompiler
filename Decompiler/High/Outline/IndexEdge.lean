import Decompiler.High.Outline.IndexLoop
import Decompiler.High.Simplify.Stack

namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow
variable {s : State} {d : Document}

private theorem move (live : s.isDone = false) {env after : Locals} {ks : List Kont}
    {dst src : Nat} {rest : Expr} (val : Scalar) (read : env.lookup src = some val)
    (write : Simplify.update.run dst val env = some after) :
    Silent d (machine s env ks (.eval (.seq (.assign dst (.var src)) rest)))
      (machine s after ks (.eval rest)) := by
  let k := Kont.next rest :: ks
  have get : d.step (machine s env (.assign dst::k) (.eval (.var src))) =
      some (machine s env (.assign dst::k) (.values [val]),[]) := by
    rw [step_live live]
    change (do let w ← env.lookup src
               some (machine s env (.assign dst::k) (.values [w]),[])) = _
    rw [read]; rfl
  have put : d.step (machine s env (.assign dst::k) (.values [val])) =
      some (machine s after k (.values [.unit]),[]) := by
    rw [step_live live,Simplify.update.step,write]; rfl
  refine (Silent.one (b := machine s env k (.eval (.assign dst (.var src)))) ?_).then
    ((Silent.one ?_).then ((Silent.one get).then ((Silent.one put).then (.one ?_))))
  all_goals rw [step_live live]; rfl

private theorem resume (live : s.isDone = false) {env : Locals} {ks : List Kont}
    {n : Nat} {body : Expr} :
    Silent d (machine s env (.pop n::.boundary (.repeatBody body)::ks) (.eval .nextIter))
      (machine s (env.drop n) ks (.runLoop (.repeatBody body))) := by
  let boundary := Kont.boundary (.repeatBody body) :: ks
  refine (Silent.one (b := machine s env (.pop n::boundary) (.transfer none)) ?_).then
    ((Silent.one (b := machine s (env.drop n) boundary (.transfer none)) ?_).then (.one ?_))
  all_goals rw [step_live live]; rfl

theorem back (live : s.isDone = false) (i : Nat) (e : Expr) (x : Locals)
    (a : List Kont) (v w : Scalar) :
    Silent d (machine s (localWord i v x) (oldFrame i e a) (.values [w]))
      (machine s (localWord i w x) a (.runLoop (.repeatBody (old i e)))) := by
  unfold oldFrame update
  apply (Silent.one (letStep live w)).then
  refine (move live (after := (i+1,w)::localWord i w x) w ?_ ?_).then (resume live)
  all_goals simp (disch := omega) [localWord,List.lookup,Simplify.update.cons,beq_eq_false_iff_ne.mpr]

theorem backImage (live : s.isDone = false) (k : Nat) (e : Expr) (y : Locals)
    (b : List Kont) (v w : Scalar) (m out : ByteArray) :
    Silent d (machine s (locals k v m y) (newFrame k e b) (.values [w,contents out]))
      (machine s (locals k w out y) b (.runLoop (.repeatBody (new k e)))) := by
  let env (u : Scalar) (buf : ByteArray) := (k+2,w)::(k+3,contents out)::locals k u buf y
  let ks := Kont.pop 2 :: .boundary (.repeatBody (new k e)) :: b
  refine (Silent.one (b := machine s (env v m) ks (.eval (change k))) ?_).then ?_
  · rw [step_live live]; rfl
  unfold change
  refine (move live (after := env w m) w ?_ ?_).then <|
    (move live (after := env w out) (contents out) ?_ ?_).then (resume live)
  all_goals
    simp (disch := omega) [env,locals,List.lookup,Simplify.update.cons,beq_eq_false_iff_ne.mpr]

end Decompiler.High.Outline.IndexLoop
