import Decompiler.High.Outline.Selection

namespace Decompiler.High.Outline.Checked
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
variable {image : Bool} {ρ : Names} {d d' : Document} {s : State} {x z : Locals}
    {a b : List Kont} {rel : Machine → Machine → Prop}

/-- Evaluate the result once before appending the helper's success flag. -/
theorem successValue {e : Expr} (term : Term image ρ e) (live : s.isDone = false)
    (reads : Reads ρ x z) (buf : image = true → z.lookup ρ.current = some (contents s.memory))
    (done : ∀ w : Scalar, Pair d d' rel
      (machine s x a (.values [w])) (machine s z b (.values [w,.boolean true]))) :
    Pair d d' rel (machine s x a (.eval e))
      (machine s z b (.eval (.tuple [term.term,.literal (.boolean true)]))) := by
  let flag := Expr.literal (.boolean true)
  let first := Kont.collect .tuple [] [flag]
  have start : d'.step (machine s z b (.eval (.tuple [term.term,flag]))) =
      some (machine s z b (.args .tuple [] [term.term,flag]),[]) := by rw [step_live live]; rfl
  have push : d'.step (machine s z b (.args .tuple [] [term.term,flag])) =
      some (machine s z (first::b) (.eval term.term),[]) := by rw [step_live live]; rfl
  apply before ⟨0,.nil _⟩ ((Silent.one start).then (.one push))
  apply termValue (m := s.memory) live reads buf term
  intro w
  have save : d'.step (machine s z (first::b) (.values [w])) =
      some (machine s z b (.args .tuple [w] [flag]),[]) := by rw [step_live live]; rfl
  have valid : Silent d' (machine s z b (.args .tuple [w] [flag]))
      (machine s z b (.args .tuple [.boolean true,w] [])) :=
    evaluateList (d := d') (limit := 0) false z b live .tuple [w] [flag] rfl
  refine before ⟨0,.nil _⟩ (((Silent.one save).then valid).then (.one ?_)) (done w)
  rw [step_live live]; rfl

private theorem enterBranch {c l r : Expr} (live : s.isDone = false) :
    Silent d (machine s x a (.eval (.branch c l r)))
      (machine s x (.choose l r::a) (.eval c)) := by
  apply Silent.one
  rw [step_live live]; rfl

/-- Put the rejected arm first. The old sequence placed its abort
    before the normal continuation in the charge and source indices. -/
def invert (c : Expr) : Expr := .apply "!" [] [c]

private theorem pushNot {c : Expr} (live : s.isDone = false) :
    Silent d (machine s z b (.eval (invert c)))
      (machine s z (.collect (.prim "!" []) [] []::b) (.eval c)) := by
  have applyOp : d.step (machine s z b (.eval (invert c))) =
      some (machine s z b (.args (.prim "!" []) [] [c]),[]) := by rw [step_live live]; rfl
  refine (Silent.one applyOp).then (.one ?_)
  rw [step_live live]
  rfl

private theorem popNot (flag : Bool) (live : s.isDone = false) :
    Silent d (machine s z (.collect (.prim "!" []) [] []::b) (.values [.boolean flag]))
      (machine s z b (.values [.boolean (!flag)])) := by
  have applyOp : d.step (machine s z (.collect (.prim "!" []) [] []::b) (.values [.boolean flag])) =
      some (machine s z b (.args (.prim "!" []) [.boolean flag] []),[]) := by rw [step_live live]; rfl
  refine (Silent.one applyOp).then (.one ?_)
  rw [step_live live]
  rfl

/-- Only a passing guard consumes the source sequence's continuation.
    The caller handles the failing arm with that continuation still pending. -/
theorem guarded {c yes no ok bad : Expr} {fs gs : List Fee} (prices : Prices ρ fs gs)
    (test : Term image ρ c) (live : s.isDone = false)
    (reads : Reads ρ x z) (buf : image = true → z.lookup ρ.current = some (contents s.memory))
    (take : ∀ t : State, t.isDone = false → t.memory = s.memory → Pair d d' rel
      (machine t x a (.eval yes)) (machine t z b (.eval ok)))
    (leave : ∀ t : State, t.isDone = false → t.memory = s.memory → Pair d d' rel
      (machine t x (.next yes::a) (.eval no)) (machine t z b (.eval bad))) :
    Pair d d' rel (machine s x a
      (.eval (.seq (Meters fs (.branch c (.literal .unit) no)) yes)))
      (machine s z b (.eval (Meters gs (.branch (invert test.term) bad ok)))) := by
  let guardExpr := Meters fs (.branch c (.literal .unit) no)
  have seq : d.step (machine s x a (.eval (.seq guardExpr yes))) =
      some (machine s x (.next yes::a) (.eval guardExpr),[]) := by rw [step_live live]; rfl
  apply before (.one seq) ⟨0,.nil _⟩
  apply prices.run (m := s.memory) reads live
  intro t active same
  have source : (withMemory t s.memory).isDone = false := active
  apply before (enterBranch source) (enterBranch active)
  apply before ⟨0,.nil _⟩ (pushNot active)
  apply termValue (m := s.memory) active reads buf test
  rw [← same,show withMemory t t.memory = t from rfl]
  intro w
  cases w <;> try exact stuck active active (by rw [step_live active]; rfl)
  case boolean flag =>
    apply before ⟨0,.nil _⟩ (popNot flag active)
    cases flag with
    | false =>
      refine before (.one ?_) (.one ?_) (leave t active same) <;> rw [step_live active] <;> rfl
    | true =>
      have unit : d.step (machine t x (.next yes::a) (.eval (.literal .unit))) =
          some (machine t x (.next yes::a) (.values [.unit]),[]) := by rw [step_live active]; rfl
      refine before (((Silent.one ?_).then (.one unit)).then (.one ?_)) (.one ?_) (take t active same)
      all_goals rw [step_live active]; rfl

end Decompiler.High.Outline.Checked
