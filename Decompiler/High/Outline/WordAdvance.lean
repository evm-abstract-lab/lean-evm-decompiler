import Decompiler.High.Simplify.Stack
import Decompiler.High.Outline.WordPrices
import Decompiler.High.Outline.Remaining

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {d d' : Document} {s : State} {m : ByteArray} {x y : Locals}
  {rel : Machine → Machine → Prop} {a b : List Kont}

private def nextWords (c : Template) (v : Words) : Option Words := do
  return ⟨← oneValue "+" [] (addends c.srcFirst v.src (.uint 32)),
    ← oneValue "+" [] (addends c.dstFirst v.dst (.uint 32)),
    ← oneValue "-" [] [v.size,.uint 32]⟩

private theorem advanceValue (c : Template) (i : Nat) (v : Words) (w : Scalar) (env : Locals) :
    computeList ((i+6,w)::v.locals i env) (advance c i) = (nextWords c v).map Words.values := by
  cases a : c.srcFirst <;> cases b : c.dstFirst <;>
    simp [advance,shifted,shorter,a,b,addends,width,computeList,readTerms,readTerm,Words.locals,List.lookup,nextWords,
    Words.values,Option.bind_eq_bind,Option.bind_assoc,Function.comp_def,indices]

private theorem shrinking {c : Template} {v u : Words} (test : oneValue "<" [] [v.size,.uint 32] = some (.boolean false))
    (step : nextWords c v = some u) : remaining u.size < remaining v.size := by
  simp only [nextWords,bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,_,_,_,sub,h⟩ := step
  cases Option.some.inj h
  exact decreases test sub

private theorem simpleAdvance (c : Template) (i : Nat) : simpleList (i+3) (advance c i) = true := by
  cases a : c.srcFirst <;> cases b : c.dstFirst <;>
    simp [addends,a,b,simpleList,admissibleList,admissible,advance,shifted,shorter,width,show unaryOutput "+" [] = true from rfl,
    show unaryOutput "-" [] = true from rfl]

private theorem takeStep (c : Template) (live : s.isDone = false) (env : Locals) (i : Nat)
    (v u : Words) (w : Scalar) (ks : List Kont) (next : nextWords c v = some u) :
    Silent d (machine s ((i+6,w)::v.locals i env) (.pop 1::ks) (.eval (.tuple (advance c i))))
      (machine s (v.locals i env) ks (.values u.values)) := by
  let z := (i+6,w)::v.locals i env
  have openTuple : d.step (machine s z (.pop 1::ks) (.eval (.tuple (advance c i)))) =
      some (machine s z (.pop 1::ks) (.args .tuple [] (advance c i)),[]) := by rw [step_live live]; rfl
  have ok := simpleAdvance c i
  have run := evaluateList false (d := d) z (.pop 1::ks) live .tuple [] _ ok
  change Arrives _ _ ((computeList ((i+6,w)::v.locals i env) (advance c i)).map _) at run
  rw [advanceValue,next] at run
  have done : d.step (machine s z (.pop 1::ks) (.args .tuple (u.values.reverse ++ []) [])) =
      some (machine s z (.pop 1::ks) (.values u.values),[]) := by rw [step_live live]; rfl
  exact (Silent.one openTuple).then ((show Silent _ _ _ from run).then
    ((Silent.one done).then (.one (by rw [step_live live]; rfl))))

private theorem assignValue {n : Nat} {e : Expr} {v : Scalar} {z : Locals}
    (live : s.isDone = false) (small : simple 9 e = true) (read : compute y e = some v)
    (write : Simplify.update.run n v y = some z) :
    Silent d (machine s y b (.eval (.assign n e))) (machine s z b (.values [.unit])) := by
  have result := evaluate (d := d) y (.assign n::b) live e small
  rw [read] at result
  refine (Silent.one ?_).then (Silent.then result (.one ?_))
  · rw [step_live live]; rfl
  · rw [step_live live,Simplify.update.step,write]; rfl

/-- The second addition reads the old destination even after the
    source cursor has advanced. The subtraction still reads the old
    size after both additions. No price intervenes in these updates. -/
private theorem moveLocal (c : Template) (live : s.isDone = false) (v u : Words)
    (w : Scalar) (next : nextWords c v = some u) :
    Silent d (machine s ((10,w)::v.captured m y) (.next (advanceTail c 4)::.pop 1::b)
        (.eval (.assign 4 (shifted c.srcFirst 4))))
      (machine s (u.captured m y) b (.values [.unit])) := by
  simp only [nextWords,bind,Option.bind_eq_some_iff] at next
  obtain ⟨src,one,dst,two,size,three,eq⟩ := next
  cases Option.some.inj eq
  let env (t : Words) := (10,w)::t.captured m y
  let first : Words := ⟨src,v.dst,v.size⟩
  let both : Words := ⟨src,dst,v.size⟩
  let done : Words := ⟨src,dst,size⟩
  have read1 : compute (env v) (shifted c.srcFirst 4) = some src := by
    cases test : c.srcFirst <;> rw [test] at one <;> exact one
  have read2 : compute (env first) (shifted c.dstFirst 5) = some dst := by
    cases test : c.dstFirst <;> rw [test] at two <;> exact two
  have read3 : compute (env both) (shorter 6) = some size := three
  have step1 : Simplify.update.run 4 src (env v) = some (env first) := by
    simp [env,first,Words.captured,Words.locals,Simplify.update.cons]
  have step2 : Simplify.update.run 5 dst (env first) = some (env both) := by
    simp [env,first,both,Words.captured,Words.locals,Simplify.update.cons]
  have step3 : Simplify.update.run 6 size (env both) = some (env done) := by
    simp [env,both,done,Words.captured,Words.locals,Simplify.update.cons]
  have now {z k control r} (h : transition d (machine s z k control) = some (r,[])) :
      Silent d (machine s z k control) r := .one ((step_live live).trans h)
  apply Silent.then (assignValue live (by cases c.srcFirst <;> rfl) read1 step1)
  apply Silent.then (now rfl)
  apply Silent.then (now rfl)
  apply Silent.then (assignValue live (by cases c.dstFirst <;> rfl) read2 step2)
  apply Silent.then (now rfl)
  exact (assignValue live rfl read3 step3).then (now rfl)

/-- The arithmetic may be partial. A successful step consumes exactly
    32 remaining bytes, independently of wraparound in either cursor. -/
theorem runAdvance (live : s.isDone = false) (c : Template) (i : Nat) (v : Words) (w : Scalar)
    (test : oneValue "<" [] [v.size,.uint 32] = some (.boolean false))
    (after : ∀ (t : State), t.isDone = false → ∀ u : Words, remaining u.size < remaining v.size →
      Pair d d' rel (machine (withMemory t m) (v.locals i x) a (.values u.values))
        (machine t (u.captured m y) b (.values [.unit]))) :
    Pair d d' rel
      (machine (withMemory s m) ((i+6,w)::v.locals i x) (.pop 1::a)
        (.eval (.meter (c.advance.map Fee.fixed) (.tuple (advance c i)))))
      (machine s ((10,w)::v.captured m y) (.pop 1::b) (.eval (advanceLocal c 4))) := by
  have enter : d'.step (machine s ((10,w)::v.captured m y) (.pop 1::b) (.eval (advanceLocal c 4))) =
      some (machine s ((10,w)::v.captured m y) (.next (advanceTail c 4)::.pop 1::b)
        (.eval (.meter (c.advance.map Fee.fixed) (.assign 4 (shifted c.srcFirst 4)))),[]) := by
    rw [step_live live]; rfl
  apply before ⟨0,.nil _⟩ (.one enter)
  apply payFixed live
  intro t active
  cases out : nextWords c v with
  | some u =>
    exact before (takeStep c (show (withMemory t m).isDone = false from active) x i v u w a out)
      (moveLocal c active v u w out) (after t active u (shrinking test out))
  | none =>
    let z := (i+6,w)::v.locals i x
    have openTuple : d.step (machine (withMemory t m) z (.pop 1::a) (.eval (.tuple (advance c i)))) =
        some (machine (withMemory t m) z (.pop 1::a) (.args .tuple [] (advance c i)),[]) := by
      rw [step_live (show (withMemory t m).isDone = false from active)]; rfl
    have ok := simpleAdvance c i
    have run := evaluateList false (d := d) z (.pop 1::a)
      (show (withMemory t m).isDone = false from active) .tuple [] _ ok
    change Arrives _ _ ((computeList ((i+6,w)::v.locals i x) (advance c i)).map _) at run
    rw [advanceValue,out] at run
    obtain ⟨h,path,r,bad⟩ := run
    exact ⟨h,_,(Silent.one openTuple).then path,⟨0,.nil _⟩,r,active,.stuck bad⟩

end Decompiler.High.Outline.WordLoop
