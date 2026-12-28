import Decompiler.High.Outline.WordPrices
import Decompiler.High.Outline.Remaining

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {d d' : Document} {s : State} {m : ByteArray} {x y : Locals}
  {rel : Machine → Machine → Prop} {a b : List Kont}

private def nextWords (v : Words) : Option Words := do
  return ⟨← oneValue "+" [] [.uint 32,v.src],← oneValue "+" [] [.uint 32,v.dst],
    ← oneValue "-" [] [v.size,.uint 32]⟩

private theorem advanceValue (i : Nat) (v : Words) (w : Scalar) (env : Locals) :
    computeList ((i+6,w)::v.locals i env) (advance i) = (nextWords v).map Words.values := by
  simp [advance,width,computeList,readTerms,readTerm,Words.locals,List.lookup,nextWords,
    Words.values,Option.bind_eq_bind,Option.bind_assoc,Function.comp_def,indices]

private theorem shrinking {v u : Words} (test : oneValue "<" [] [v.size,.uint 32] = some (.boolean false))
    (step : nextWords v = some u) : remaining u.size < remaining v.size := by
  simp only [nextWords,bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,_,_,_,sub,h⟩ := step
  cases Option.some.inj h
  exact decreases test sub

private theorem simpleAdvance (i : Nat) : simpleList (i+3) (advance i) = true := by
  simp [simpleList,admissibleList,admissible,advance,width,show unaryOutput "+" [] = true from rfl,
    show unaryOutput "-" [] = true from rfl]

private theorem takeStep (live : s.isDone = false) (env : Locals) (i : Nat)
    (v u : Words) (w : Scalar) (ks : List Kont) (next : nextWords v = some u) :
    Silent d (machine s ((i+6,w)::v.locals i env) (.pop 1::ks) (.eval (.tuple (advance i))))
      (machine s (v.locals i env) ks (.values u.values)) := by
  let z := (i+6,w)::v.locals i env
  have openTuple : d.step (machine s z (.pop 1::ks) (.eval (.tuple (advance i)))) =
      some (machine s z (.pop 1::ks) (.args .tuple [] (advance i)),[]) := by rw [step_live live]; rfl
  have ok := simpleAdvance i
  have run := evaluateList false (d := d) z (.pop 1::ks) live .tuple [] _ ok
  change Arrives _ _ ((computeList ((i+6,w)::v.locals i env) (advance i)).map _) at run
  rw [advanceValue,next] at run
  have done : d.step (machine s z (.pop 1::ks) (.args .tuple (u.values.reverse ++ []) [])) =
      some (machine s z (.pop 1::ks) (.values u.values),[]) := by rw [step_live live]; rfl
  exact (Silent.one openTuple).then ((show Silent _ _ _ from run).then
    ((Silent.one done).then (.one (by rw [step_live live]; rfl))))

/-- The arithmetic may be partial. A successful step consumes exactly
    32 remaining bytes, independently of wraparound in either cursor. -/
theorem runAdvance (live : s.isDone = false) (c : Costs) (i : Nat) (v : Words) (w : Scalar)
    (test : oneValue "<" [] [v.size,.uint 32] = some (.boolean false))
    (after : ∀ (t : State), t.isDone = false → ∀ u : Words, remaining u.size < remaining v.size →
      Pair d d' rel (machine (withMemory t m) (v.locals i x) a (.values u.values))
        (machine t (v.captured m y) b (.values u.values))) :
    Pair d d' rel
      (machine (withMemory s m) ((i+6,w)::v.locals i x) (.pop 1::a)
        (.eval (.meter (c.advance.map Fee.fixed) (.tuple (advance i)))))
      (machine s ((10,w)::v.captured m y) (.pop 1::b)
        (.eval (.meter (c.advance.map Fee.fixed) (.tuple (advance 4))))) := by
  apply payFixed live
  intro t active
  cases out : nextWords v with
  | some u =>
    exact before (takeStep (show (withMemory t m).isDone = false from active) x i v u w a out)
      (takeStep active ((11,contents m)::y) 4 v u w b out) (after t active u (shrinking test out))
  | none =>
    let z := (i+6,w)::v.locals i x
    have openTuple : d.step (machine (withMemory t m) z (.pop 1::a) (.eval (.tuple (advance i)))) =
        some (machine (withMemory t m) z (.pop 1::a) (.args .tuple [] (advance i)),[]) := by
      rw [step_live (show (withMemory t m).isDone = false from active)]; rfl
    have ok := simpleAdvance i
    have run := evaluateList false (d := d) z (.pop 1::a)
      (show (withMemory t m).isDone = false from active) .tuple [] _ ok
    change Arrives _ _ ((computeList ((i+6,w)::v.locals i x) (advance i)).map _) at run
    rw [advanceValue,out] at run
    obtain ⟨h,path,r,bad⟩ := run
    exact ⟨h,_,(Silent.one openTuple).then path,⟨0,.nil _⟩,r,active,.stuck bad⟩

end Decompiler.High.Outline.WordLoop
