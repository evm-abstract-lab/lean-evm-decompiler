import Decompiler.High.Outline.CheckedTree

namespace Decompiler.High.Outline.Checked
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open Selection
variable {image : Bool} {ρ : Names} {d d' : Document} {s : State} {x z : Locals}
    {a b : List Kont} {rel : Machine → Machine → Prop} {src dst : Expr}

private theorem failedPair (live : s.isDone = false)
    (done : Pair d d' rel (machine s x a (.eval reject))
      (machine s z b (.values [.uint 0,.boolean false]))) :
    Pair d d' rel (machine s x a (.eval reject)) (machine s z b (.eval failed)) := by
  have start : d'.step (machine s z b (.eval failed)) =
      some (machine s z b (.args .tuple [] [.literal (.uint 0),.literal (.boolean false)]),[]) := by
    rw [step_live live]; rfl
  have values : Silent d' (machine s z b (.args .tuple [] [.literal (.uint 0),.literal (.boolean false)]))
      (machine s z b (.args .tuple [.boolean false,.uint 0] [])) :=
    evaluateList (d := d') (limit := 0) false z b live .tuple []
      [.literal (.uint 0),.literal (.boolean false)] rfl
  refine before ⟨0,.nil _⟩ (((Silent.one start).then values).then (.one ?_)) done
  rw [step_live live]; rfl

private theorem Denied.run (h : Denied ρ src dst) (input : Reads ρ x z) (live : s.isDone = false)
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory →
      Pair d d' rel (machine t x a (.eval reject))
        (machine t z b (.values [.uint 0,.boolean false]))) :
    Pair d d' rel (machine s x a (.eval src)) (machine s z b (.eval dst)) := by
  cases h with
  | bail bill =>
    apply bill.run (m := s.memory) input live
    intro t active same
    rw [← same]
    exact failedPair active (done t active same)

/-- On the exceptional branch the source is still inside the failing
    operator, including any surrounding let bindings. The helper pops
    its own locals and returns the flag before the caller rejects. -/
theorem Tree.run (ok : Tree image ρ src dst)
    (inputs : Available image ρ x z s.memory) (live : s.isDone = false)
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory → ∀ w : Scalar, Pair d d' rel
      (machine t x a (.values [w])) (machine t z b (.values [w,.boolean true])))
    (exit : ∀ t : State, t.isDone = false → t.memory = s.memory → ∀ l k, Pair d d' rel
      (machine t l k (.eval reject)) (machine t z b (.values [.uint 0,.boolean false]))) :
    Pair d d' rel (machine s x a (.eval src)) (machine s z b (.eval dst)) := by
  induction ok generalizing s x z a b with
  | value val =>
    exact successValue val live inputs.reads inputs.buffer (done s live rfl)
  | failure => exact failedPair live (exit s live rfl _ _)
  | priced bill _ ih =>
    apply bill.run (m := s.memory) inputs.reads live
    intro t active same
    rw [← same]
    exact ih (same.symm ▸ inputs) active (fun u h m => done u h (m.trans same))
      (fun u h m => exit u h (m.trans same))
  | @bind ρ ns e v left right names rhs _ tail =>
    let aa := Kont.bind ns left::a
    let bb := Kont.bind names.target right::b
    have one : d.step (machine s x a (.eval (.bind false ns e left))) =
        some (machine s x aa (.eval e),[]) := by rw [step_live live]; rfl
    have two : d'.step (machine s z b (.eval (.bind false names.target v right))) =
        some (machine s z bb (.eval v),[]) := by rw [step_live live]; rfl
    apply before (.one one) (.one two)
    apply rhs.run inputs live
    intro t active kept args
    apply bindBoth names active (by rw [kept]; exact inputs) args
    intro xs ys bound
    apply tail bound active
    · intro last running same w
      exact before (.one (pop running x xs a _)) (.one (pop running z ys b _))
        (done last running (same.trans kept) w)
    · intro last running same l k
      exact before ⟨0,.nil _⟩ (.one (pop running z ys b _))
        (exit last running (same.trans kept) l k)
  | cut test bills bad _ good =>
    apply guarded bills test live inputs.reads inputs.buffer
    · intro t active same
      exact good (same.symm ▸ inputs) active (fun u h m => done u h (m.trans same))
        (fun u h m => exit u h (m.trans same))
    · intro t active same
      exact bad.run inputs.reads active (fun u h m => exit u h (m.trans same) _ _)
  | @fork _ c yes no l r cond _ _ lhs rhs =>
    have eval : d.step (machine s x a (.eval (.branch c yes no))) =
        some (machine s x (.choose yes no::a) (.eval c),[]) := by rw [step_live live]; rfl
    have test : d'.step (machine s z b (.eval (.branch cond.term l r))) =
        some (machine s z (.choose l r::b) (.eval cond.term),[]) := by rw [step_live live]; rfl
    apply before (.one eval) (.one test)
    apply termValue (m := s.memory) live inputs.reads inputs.buffer cond
    rw [show withMemory s s.memory = s from rfl]
    intro w
    cases w <;> try exact stuck (by exact live) (by exact live) (by rw [step_live live]; rfl)
    case boolean flag =>
      cases flag
      · apply before _ _ (rhs inputs live done exit) <;> apply Silent.one <;> rw [step_live live] <;> rfl
      · apply before _ _ (lhs inputs live done exit) <;> apply Silent.one <;> rw [step_live live] <;> rfl

end Decompiler.High.Outline.Checked
