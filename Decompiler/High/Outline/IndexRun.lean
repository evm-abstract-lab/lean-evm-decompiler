import Decompiler.High.Outline.IndexModel
import Decompiler.High.Outline.IndexPayload
import Decompiler.High.Outline.IndexBoundary
import Decompiler.High.Outline.IndexEdge

/-! Match the guard and one iteration, or return to the caller. Neither
    side assumes that the index increases as a natural number. In
    particular, the proof does not rule out a wrapped induction variable. -/
namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {d d' : Document} {s : State} {m : ByteArray} {x y : Locals} {a b : List Kont}
  {p : Site} {ns : List Nat} {ρ : Names} {rel : Machine → Machine → Prop}

private theorem choose {test yes no pass fail : Expr} (live : s.isDone = false)
    (h : Matches ρ x y m) (term : Value ρ test) (leave : Bool)
    (exit : Pair d d' rel (machine (withMemory s m) x a (.eval yes))
      (machine s y b (.eval pass)))
    (step : Pair d d' rel (machine (withMemory s m) x a (.eval no))
      (machine s y b (.eval fail))) :
    Pair d d' rel (machine (withMemory s m) x a (.eval (decideArm test leave yes no)))
      (machine s y b (.eval (decideArm term.term leave pass fail))) := by
  have active : (withMemory s m).isDone = false := live
  have branch {t : State} (doc env ks c l r) (alive : t.isDone = false) :
      Document.step doc (machine t env ks (.eval (.branch c l r))) =
        some (machine t env (.choose l r::ks) (.eval c),[]) := by rw [step_live alive]; rfl
  cases leave <;> unfold decideArm <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    apply before (.one (branch _ _ _ _ _ _ active)) (.one (branch _ _ _ _ _ _ live))
    apply value live h term
    intro w
    cases w <;> try exact stuck active live (by rw [step_live active]; rfl)
    case boolean flag =>
      cases flag <;> first
        | apply before _ _ step <;> apply Silent.one <;> first | rw [step_live active]; rfl | rw [step_live live]; rfl
        | apply before _ _ exit <;> apply Silent.one <;> first | rw [step_live active]; rfl | rw [step_live live]; rfl

/-- The two cursors are the same scalar and the current buffer lives
    in a private slot on the right. Each iteration starts with the
    *updated* image, even if a write overlaps the next read. -/
private def head (withIndex : Bool) (plan : Lowered p ns) (x y : Locals) (a b : List Kont) : Machine → Machine → Prop :=
  fun l r => ∃ (t : State) (buf : ByteArray) (w : Scalar), t.isDone = false ∧
    l = machine (withMemory t buf) (localWord p.index w x) (.pop 1::a)
      (.runLoop (.repeatBody (old p.index p.rhs))) ∧
    r = machine t (locals (cursor ns) w buf y) (.pop 2::b)
      (.runLoop (.repeatBody (new (cursor ns) (plan.rhs withIndex))))

private abbrev result (withIndex : Bool) (plan : Lowered p ns) (x y : Locals) (a b : List Kont)
    (rel : Machine → Machine → Prop) (l r : Machine) := head withIndex plan x y a b l r ∨ rel l r

/-- The exit continuation may install the image and keep the returned
    word in the caller. No callee-local bindings remain at that point. -/
theorem Lowered.run (plan : Lowered p ns) (withIndex : Bool) (live : s.isDone = false)
    (h : Matches (initial ns) x y s.memory)
    (done : ∀ (d d' : Document) (t : State), t.isDone = false → ∀ (w : Scalar) (mem : ByteArray),
      Pair d d' (result withIndex plan x y a b rel)
        (machine (withMemory t mem) x a (.values [w])) (machine t y b (.values (returned withIndex w mem)))) :
    Repeats rel
      (machine s (localWord p.index (.uint p.seed) x) (.pop 1::a)
        (.runLoop (.repeatBody (old p.index p.rhs))))
      (machine s (locals (cursor ns) (.uint p.seed) s.memory y) (.pop 2::b)
        (.runLoop (.repeatBody (new (cursor ns) (plan.rhs withIndex))))) := by
  refine ⟨head withIndex plan x y a b,⟨s,s.memory,_,live,rfl,rfl⟩,?_⟩
  rintro doc doc' _ _ ⟨t,buf,w,active,rfl,rfl⟩
  let xs := localWord p.index w x
  let ys := locals (cursor ns) w buf y
  let l := old p.index p.rhs
  let r := new (cursor ns) (plan.rhs withIndex)
  let left := oldFrame p.index p.rhs (.pop 1::a)
  let right := newFrame (cursor ns) (plan.rhs withIndex) (.pop 2::b)
  have ready : (withMemory t buf).isDone = false := active
  have beginPart {z : State} (running : z.isDone = false) (code env ks body) :
      Document.step code (machine z env ks (.runLoop (.repeatBody body))) =
        some (machine z env (.boundary (.repeatBody body)::ks) (.eval body),[]) := by
    rw [step_live running]
    rfl
  have one : doc.step (machine (withMemory t buf) xs (.boundary (.repeatBody l)::.pop 1::a) (.eval l)) =
      some (machine (withMemory t buf) xs left (.eval p.rhs),[]) := by rw [step_live ready]; rfl
  have two : doc'.step (machine t ys (.boundary (.repeatBody r)::.pop 2::b) (.eval r)) =
      some (machine t ys right (.eval (plan.rhs withIndex)),[]) := by rw [step_live active]; rfl
  apply beginBoth (beginPart ready doc xs _ l) (beginPart active doc' ys _ r)
  apply before (.one one) (.one two)
  have bound : Matches (loopNames ns p.index) xs ys buf := atHead h w
  apply plan.choice.run bound.lookup active
  intro u now _
  apply choose now bound plan.test p.onTrue
  · exact before (leaveOld (show (withMemory u buf).isDone = false from now) p.index p.rhs x a w)
      (leaveNew withIndex now (cursor ns) (plan.rhs withIndex) y b w buf) (done doc doc' u now w buf)
  · apply IndexLoop.payload plan.code.lowered plan.final plan.step plan.image now bound
    intro z valid next out
    exact ⟨_,_,back (show (withMemory z out).isDone = false from valid) p.index p.rhs x _ w next,
      backImage valid (cursor ns) (plan.rhs withIndex) y _ w next buf out,valid,valid,
      .success (.inl ⟨z,out,next,valid,rfl,rfl⟩)⟩

end Decompiler.High.Outline.IndexLoop
