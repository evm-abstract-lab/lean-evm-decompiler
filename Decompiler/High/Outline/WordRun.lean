import Decompiler.High.Outline.WordCopy
import Decompiler.High.Outline.WordEdge
import Decompiler.High.Outline.WordReturn

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {d d' : Document} {s : State} {m : ByteArray} {x y env : Locals}
  {rel : Machine → Machine → Prop} {a b : List Kont}

private theorem enterGuard (live : s.isDone = false) (c : Template) (i : Nat) (localImage : Bool)
    (xs : Locals) (ks : List Kont) :
    Silent d (machine s xs ks (.runLoop (.repeatBody (body c i localImage))))
      (machine s xs (frame c i localImage ks)
        (.eval (.meter (c.guard.map Fee.fixed) (choose c i localImage)))) := by
  let next := Kont.boundary (.repeatBody (body c i localImage)) :: ks
  refine (Silent.one (b := machine s xs next (.eval (body c i localImage))) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

private def arms (c : Template) (i : Nat) (localImage : Bool) :=
  Kont.choose (.exitLoop (.tuple (results i localImage))) (copy c i localImage)

private theorem compareStep (live : s.isDone = false) (c : Template) (i : Nat) (localImage : Bool)
    (xs : Locals) (ks : List Kont) :
    d.step (machine s xs ks (.eval (choose c i localImage))) =
      some (machine s xs (arms c i localImage::ks) (.eval (condition i)),[]) := by
  rw [step_live live]; rfl

private theorem selectArm (live : s.isDone = false) (c : Template) (i : Nat) (localImage : Bool)
    (xs : Locals) (ks : List Kont) (flag : Bool) :
    d.step (machine s xs (arms c i localImage::ks) (.values [.boolean flag])) =
      some (machine s xs ks (.eval (if flag then .exitLoop (.tuple (results i localImage))
        else copy c i localImage)),[]) := by
  rw [step_live live]; rfl

/-- Resume inside the helper after popping the loop locals. Each back edge
    decreases the remaining byte count. A failed payment need not terminate
    a child frame, so the proof uses this count as its loop bound. -/
theorem runLocal {s : State} {m : ByteArray} (c : Template) (i : Nat) (v : Words) (live : s.isDone = false)
    (after : ∀ (t : State), t.isDone = false → ∀ (buf : ByteArray) (u : Words) (z : Locals),
      Pair d d' rel (machine (withMemory t buf) x a (.values u.values))
        (machine t z b (.values (u.values ++ [contents buf])))) :
    Pair d d' rel
      (machine (withMemory s m) (v.locals i x) (.pop 3::a) (.runLoop (.repeatBody (body c i false))))
      (machine s (v.captured m env) (.pop 4::b) (.runLoop (.repeatBody (body c 4 true)))) := by
  let left := frame c i false (.pop 3::a)
  let right := frame c 4 true (.pop 4::b)
  apply before (enterGuard (show (withMemory s m).isDone = false from live) c i false _ _)
    (enterGuard live c 4 true _ _)
  apply payFixed live
  intro t active
  have h : (withMemory t m).isDone = false := active
  apply before (.one (compareStep h c i false _ left)) (.one (compareStep active c 4 true _ right))
  have ok : admissible true (i+3) (condition i) = true := by
    simp [condition,admissible,admissibleList,width,show unaryOutput "<" [] = true from rfl]
  apply runValue active ok (show simple 12 (condition 4) = true from rfl)
  · simp [condition,width,readTerm,readTerms,compute,Words.captured,Words.locals,List.lookup,indices]
  intro value result
  change oneValue "<" [] [v.size,.uint 32] = some value at result
  cases value <;> try exact stuck h active (by rw [step_live h]; rfl)
  case boolean flag =>
    apply before (.one (selectArm h c i false _ left flag)) (.one (selectArm active c 4 true _ right flag))
    cases flag with
    | true => exact before (leave h c i x a v) (leaveLocal active c m env b v) (after t active m v env)
    | false =>
      apply runCopy active c i v result
      intro z valid buf u smaller
      exact before (back (show (withMemory z buf).isDone = false from valid) c i false x _ v u)
        (back valid c 4 true ((11,contents buf)::env) _ v u) (runLocal (s := z) (m := buf) c i u valid after)
termination_by remaining v.size
decreasing_by exact smaller

/-- A standalone copy restores the caller immediately after the loop. -/
theorem runLoop {s : State} {m : ByteArray} (c : Template) (i : Nat) (v : Words) (live : s.isDone = false)
    (after : ∀ (t : State), t.isDone = false → ∀ (buf : ByteArray) (u : Words),
      Pair d d' rel (machine (withMemory t buf) x a (.values u.values))
        (machine t y b (.values (u.values ++ [contents buf])))) :
    Pair d d' rel
      (machine (withMemory s m) (v.locals i x) (.pop 3::a) (.runLoop (.repeatBody (body c i false))))
      (machine s (v.captured m env) (.pop 4::.restore y::b) (.runLoop (.repeatBody (body c 4 true)))) := by
  apply runLocal (s := s) (m := m) (env := env) c i v live
  intro t active buf u z
  exact before ⟨0,.nil _⟩ (.one (restoreStep active)) (after t active buf u)

end Decompiler.High.Outline.WordLoop
