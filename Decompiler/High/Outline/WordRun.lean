import Decompiler.High.Outline.WordCopy
import Decompiler.High.Outline.WordEdge
import Decompiler.High.Outline.WordReturn
import Decompiler.High.Outline.IndexGate

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {d d' : Document} {s : State} {m : ByteArray} {x y env : Locals}
  {rel : Machine → Machine → Prop} {a b : List Kont}

private theorem enterGuard (live : s.isDone = false) (c : Template) (i : Nat)
    (xs : Locals) (ks : List Kont) :
    Silent d (machine s xs ks (.runLoop (.repeatBody (body c i))))
      (machine s xs (frame c i ks) (.eval (.meter (c.guard.map Fee.fixed) (choose c i)))) := by
  let next := Kont.boundary (.repeatBody (body c i)) :: ks
  refine (Silent.one (b := machine s xs next (.eval (body c i))) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

private def yes (i : Nat) := Expr.exitLoop (.tuple (refs i))
private def again (c : Template) := Kont.boundary (.repeatBody (localBody c))

private theorem enterWhile (live : s.isDone = false) (c : Template) (ys : Locals) (ks : List Kont) :
    Silent d' (machine s ys ks (.runLoop (.repeatBody (localBody c))))
      (machine s ys (.choose (copy c 4 true) quit::again c::ks) (.eval (ready c))) := by
  refine (Silent.one (b := machine s ys (again c::ks) (.eval (localBody c))) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

/-- The new condition complements the old exit test. Retain the source's
    possible failed read rather than assuming that every scalar is numeric. -/
private theorem decideCopy (live : s.isDone = false) (c : Template) (i : Nat) (v : Words)
    (exit : Pair d d' rel
      (machine (withMemory s m) (v.locals i x) a (.eval (yes i)))
      (machine s (v.captured m env) b (.eval quit)))
    (more : oneValue "<" [] [v.size,.uint 32] = some (.boolean false) → Pair d d' rel
      (machine (withMemory s m) (v.locals i x) a (.eval (copy c i false)))
      (machine s (v.captured m env) b (.eval (copy c 4 true)))) :
    Pair d d' rel (machine (withMemory s m) (v.locals i x) a (.eval (choose c i)))
      (machine s (v.captured m env) (.choose (copy c 4 true) quit::b)
        (.eval (.apply ">=" [] [.var 6,width]))) := by
  let xs := v.locals i x
  let ys := v.captured m env
  let left := Kont.choose (yes i) (copy c i false)::a
  let right := Kont.choose (copy c 4 true) quit::b
  have active : (withMemory s m).isDone = false := live
  have compare : d.step (machine (withMemory s m) xs a (.eval (choose c i))) =
      some (machine (withMemory s m) xs left (.eval (condition i)),[]) := by
    rw [step_live active]; rfl
  apply before (.one compare) ⟨0,.nil _⟩
  have ok : admissible true (i+3) (condition i) = true := by
    simp [condition,admissible,admissibleList,width,show unaryOutput "<" [] = true from rfl]
  have test := evaluateWith (d := d) true xs left active (condition i) ok
  have eq : readTerm (some (contents m)) xs (condition i) = oneValue "<" [] [v.size,.uint 32] := by
    simp [condition,width,readTerm,readTerms,xs,Words.locals,List.lookup,indices]
  change Arrives _ _ ((readTerm (some (contents m)) xs (condition i)).map _) at test
  rw [eq] at test
  cases out : oneValue "<" [] [v.size,.uint 32] with
  | none =>
    rw [out] at test
    obtain ⟨_,path,alive,blocked⟩ := test
    exact ⟨_,_,path,⟨0,.nil _⟩,alive,live,.stuck blocked⟩
  | some val =>
    rw [out] at test
    cases val <;> try exact before test ⟨0,.nil _⟩ (stuck active live (by rw [step_live active]; rfl))
    case boolean flag =>
      let g := IndexLoop.gate true (condition 4)
      have other := evaluate (d := d') ys right live _ (g.simple 8 rfl)
      rw [g.test ys flag out] at other
      apply before test other
      cases flag
      · apply before _ _ (more out) <;> apply Silent.one <;> first | rw [step_live active]; rfl | rw [step_live live]; rfl
      · apply before _ _ exit <;> apply Silent.one <;> first | rw [step_live active]; rfl | rw [step_live live]; rfl

/-- Each completed back edge consumes 32 bytes from the remaining count.
    A failed charge or operation cannot start the next iteration. -/
theorem runLocal {s : State} {m : ByteArray} {tail : Expr}
    (c : Template) (i : Nat) (v : Words) (live : s.isDone = false)
    (after : ∀ (t : State), t.isDone = false → ∀ (buf : ByteArray) (u : Words),
      Pair d d' rel (machine (withMemory t buf) x a (.values u.values))
        (machine t (u.captured buf env) (.pop 4::b) (.eval tail))) :
    Pair d d' rel
      (machine (withMemory s m) (v.locals i x) (.pop 3::a) (.runLoop (.repeatBody (body c i))))
      (machine s (v.captured m env) (afterLoop tail b) (.runLoop (.repeatBody (localBody c)))) := by
  apply before (enterGuard (show (withMemory s m).isDone = false from live) c i _ _)
    (enterWhile live c _ _)
  apply payFixed live
  intro t active
  have h : (withMemory t m).isDone = false := active
  apply decideCopy active c i v
  · exact before (leave h c i x a v) (leaveLocal active c _ tail b) (after t active m v)
  · intro test
    apply runCopy active c i v test
    intro z valid buf u smaller
    have resume : Silent d'
        (machine z (u.captured buf env) (again c::afterLoop tail b) (.values [.unit]))
        (machine z (u.captured buf env) (afterLoop tail b) (.runLoop (.repeatBody (localBody c)))) :=
      .one ((step_live valid).trans rfl)
    exact before (back (show (withMemory z buf).isDone = false from valid) c i x _ v u)
      resume (runLocal (s := z) (m := buf) c i u valid after)
termination_by remaining v.size
decreasing_by exact smaller

/-- A standalone copy restores the caller immediately after the loop. -/
theorem runLoop {s : State} {m : ByteArray} (c : Template) (i : Nat) (v : Words) (live : s.isDone = false)
    (after : ∀ (t : State), t.isDone = false → ∀ (buf : ByteArray) (u : Words),
      Pair d d' rel (machine (withMemory t buf) x a (.values u.values))
        (machine t y b (.values (u.values ++ [contents buf])))) :
    Pair d d' rel
      (machine (withMemory s m) (v.locals i x) (.pop 3::a) (.runLoop (.repeatBody (body c i))))
      (machine s (v.captured m env) (afterLoop finalWords (.restore y::b))
        (.runLoop (.repeatBody (localBody c)))) := by
  apply runLocal (s := s) (m := m) (env := env) c i v live
  intro t active buf u
  exact before ⟨0,.nil _⟩ (leaveCaptured active buf env y b u) (after t active buf u)

end Decompiler.High.Outline.WordLoop
