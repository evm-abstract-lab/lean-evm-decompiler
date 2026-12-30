import Decompiler.High.Outline.CheckedRun

namespace Decompiler.High.Outline.Checked
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open Selection

variable {d d' : Document} {s : State} {q : Scope} {x y z : Locals} {a b : List Kont}
  {u v : Expr} {image : Bool} {ρ : Names} {src dst : Expr}

private theorem conclude {n : Nat} (ok : Tree image ρ src dst)
    (inputs : Available image ρ x z s.memory) (live : s.isDone = false) :
    Pair d d' (Resume q q x y a b u v) (machine s x a (.eval src))
      (machine s z (.restore y::frame n::b) (.eval dst)) := by
  apply ok.run inputs live
  · intro t active _ w
    exact ⟨_,_,⟨0,.nil _⟩,(returnFrom active [w,.boolean true] 0).then (succeed n w active),
      active,active,.success .returned⟩
  · intro t active _ l k
    exact before ⟨0,.nil _⟩ (returnFrom active [.uint 0,.boolean false] 0) (refuse n active)

private theorem entered {n : Nat} (live : s.isDone = false) (pre : Bool) (name : Nat) (args : List Expr) :
    ∃ head, d.step (Prepared s y b (receive n (.invoke name args)) pre) = some (head,[]) ∧
      Silent d head (machine s y (frame n::b) (.args (.fn name) [] args)) := by
  cases pre
  · refine ⟨machine s y (frame n::b) (.eval (.invoke name args)),?_,.one ?_⟩ <;>
      exact (step_live live).trans rfl
  · exact ⟨_,(step_live live).trans rfl,⟨0,.nil _⟩⟩

/-- The result and the flag exist only inside this right-hand side.
    The original name and the entire surrounding scope survive unchanged. -/
theorem share {ns : List Nat} {f : Func} (n : Nat) (code : Choice image (root image ns) src f.body)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ j ∈ ns, q.visible j = true)
    (found : q.table.find? (·.name == f.name) = some f)
    (params : f.params.map Prod.fst = indices image ns) (u v : Expr) :
    Fragment q q src (receive n (.invoke f.name (actuals image ns))) u v where
  statement := by generalize h : f.body = body at code; cases code; rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    obtain ⟨values,original,actual⟩ := capture active clean agree known
    let callee := Kont.restore y::frame n::b
    obtain ⟨_,beginCall,args⟩ := entered (d := d') (y := y) (b := b) (n := n) live pre
      f.name (actuals image ns)
    obtain ⟨env,inputs,path⟩ := start (d := d') (b := frame n::b) live actual original params
      (by rw [← table]; exact found)
    generalize h : f.body = body at code path
    cases code with
    | @choose c yes no l r cond left right =>
      have eval : d.step (machine s x a (.eval (.branch c yes no))) =
          some (machine s x (.choose yes no::a) (.eval c),[]) := by rw [step_live live]; rfl
      have test : d'.step (machine s env callee (.eval (.branch cond.term l r))) =
          some (machine s env (.choose l r::callee) (.eval cond.term),[]) := by rw [step_live live]; rfl
      apply beginBoth eval beginCall
      apply before ⟨0,.nil _⟩ (args.then (path.then (.one test)))
      apply termValue (m := s.memory) live inputs.reads inputs.buffer cond
      intro w
      rw [show withMemory s s.memory = s from rfl]
      cases w <;> try exact stuck (by exact live) (by exact live) (by rw [step_live live]; rfl)
      case boolean flag =>
        cases flag
        · apply before _ _ (conclude (n := n) right inputs live) <;> apply Silent.one <;>
            rw [step_live live] <;> rfl
        · apply before _ _ (conclude (n := n) left inputs live) <;> apply Silent.one <;>
            rw [step_live live] <;> rfl

end Decompiler.High.Outline.Checked
