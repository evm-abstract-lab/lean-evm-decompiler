import Decompiler.High.Simplify.Relation

namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured

variable {d d' : Document} {q : Scope} {s : State} {x y : Locals} {a b : List Kont}
  {n : Nat} {e e' u v : Expr} {more : List Fee} {inner : Expr}

private theorem entered (stack : Stacks d'.functions q x y a b) (body : Code q u v)
    (prior : 0 < q.limit) :
    ∃ k, Related d d' k (machine s x a (.eval u)) (machine s y (feeStack v b) (.eval (feeOperand v))) := by
  cases v <;> first | exact ⟨1,.eval stack body⟩ | exact ⟨2,.inside stack body rfl prior⟩

/-- Paying the last old price leaves either a pending empty meter in
    the target or the first original price of the next expression. -/
private theorem resumePrices (live : s.isDone = false)
    (shape : (more = [] ∧ v = inner) ∨ v = .meter more inner) :
    Silent d' (machine s y b (.eval (.meter more inner))) (machine s y b (.eval v)) := by
  rcases shape with ⟨rfl,rfl⟩|eq
  · apply Silent.one; rw [step_live live]; rfl
  · rw [eq]; exact ⟨0,.nil _⟩

private theorem finish (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (fresh : q.limit ≤ n) (input : simple n e = true) (output : simple n e' = true)
    (term : Code q e e') (body : Code (q.define n e') u v)
    (shape : (more = [] ∧ feeOperand v = inner) ∨ feeOperand v = .meter more inner) :
    ∃ k, Related d d' k (machine s x (.bind [some n] u::a) (.eval (.meter [] e)))
        (machine s y (feeStack v b) (.eval (.meter more inner))) := by
  let ks := Kont.bind [some n] u::a
  let target := machine s y (feeStack v b) (.eval (.meter more inner))
  have first : d.step (machine s x ks (.eval (.meter [] e))) = some (machine s x ks (.eval e),[]) := by
    rw [step_live live]; rfl
  have run := evaluate (d := d) x ks live e input
  cases value : compute x e with
  | none =>
    rw [value] at run
    obtain ⟨stuck,⟨m,path⟩,ready,bad⟩ := run
    exact ⟨_,.silent (m := 0) (n := m) live (.cons first path) (.nil target)
      (.closed (ready.trans live.symm) bad)⟩
  | some word =>
    rw [value] at run
    have install : d.step (machine s x ks (.values [word])) =
        some (machine s ((n,word)::x) (.pop 1::a) (.eval u),[]) := by rw [step_live live]; cases word <;> rfl
    have get : compute y e' = some word := (term.compute_eq stack.agree input).symm.trans value
    obtain ⟨k,next⟩ := entered (d := d) (d' := d') (s := s)
      (.remove stack fresh output get) body (Nat.zero_lt_succ n)
    have resume : Silent d' target (machine s y (feeStack v b) (.eval (feeOperand v))) :=
      resumePrices live shape
    obtain ⟨m,back⟩ := resume
    have rest : Silent d (machine s x ks (.eval e)) (machine s ((n,word)::x) (.pop 1::a) (.eval u)) :=
      Silent.then run (.one install)
    obtain ⟨j,path⟩ := rest
    exact ⟨_,.silent (m := m) (n := j) live (.cons first path) back next⟩

private theorem afterFees {ks} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (after : AfterFees q n e u b ks more inner) :
    ∃ k, Related d d' k (machine s x (.bind [some n] u::a) (.eval (.meter [] e)))
        (machine s y ks (.eval (.meter more inner))) := by
  cases after with
  | move fresh input output term body shape => exact finish live stack fresh input output term body shape
  | inlineLocal run shape =>
    obtain ⟨p,t,⟨r,left⟩,right,active,ready,out⟩ := run d d' s live x y stack.agree a b
    have next : ∃ j, Related d d' j p t := by
      cases out with
      | stuck bad => exact ⟨_,.closed (active.trans ready.symm) bad⟩
      | exit l h lo hi => exact ⟨_,.exit active ready l h lo hi⟩
      | success ok => cases ok; exact ⟨_,.values stack⟩
    obtain ⟨j,rel⟩ := next
    let ks := Kont.bind [some n] u::a
    have clear : d.step (machine s x ks (.eval (.meter [] e))) =
        some (machine s x ks (.eval e),[]) := by rw [step_live live]; rfl
    obtain ⟨_,back⟩ := (resumePrices live shape).then right
    exact ⟨_,.silent live (.cons clear left) back rel⟩

theorem Advances.charging {f fs g gs ks} (stack : Stacks d'.functions q x y a b)
    (bill : Bill q (f::fs) (g::gs)) (after : AfterFees q n e u b ks more inner) :
    Advances d d' 0 (machine s x (.bind [some n] u::a) (.eval (.meter (f::fs) e)))
      (machine s y ks (.eval (.meter (g::(gs++more)) inner))) := by
  cases live : s.isDone with
  | true => apply Advances.inactive; exact live
  | false =>
    cases bill with | cons same fees =>
    intro z es actual
    rw [step_live live] at actual
    change (do
      let t ← charge x s f
      some (machine t x (.bind [some n] u::a) (.eval (.meter fs e)),observeExit t)) = some (z,es) at actual
    rw [same stack.agree s] at actual
    cases paid : charge y s g with
    | none => simp [paid] at actual
    | some t =>
      rw [paid] at actual
      cases actual
      have step : d'.step (machine s y ks (.eval (.meter (g::(gs++more)) inner))) =
          some (machine t y ks (.eval (.meter (gs++more) inner)),observeExit t) := by
        rw [step_live live]
        change (do
          let w ← charge y s g
          some (machine w y ks (.eval (.meter (gs++more) inner)),observeExit w)) = _
        rw [paid]; rfl
      cases fees with
      | cons next rest => exact .one step (.charging stack (.cons next rest) after)
      | nil =>
        cases active : t.isDone with
        | true => exact .one step (.closed rfl (Document.halted active))
        | false =>
          obtain ⟨_,rel⟩ := afterFees (d := d) (d' := d') active stack after
          exact .one step rel

private theorem enter (live : s.isDone = false) (fees : List Fee) (v : Expr) (y : Locals) (b : List Kont) :
    Silent d' (machine s y b (.eval (payFirst fees v)))
      (machine s y (feeStack v b) (.eval (appendPrices fees (feeOperand v)))) := by
  cases v <;> first | exact ⟨0,.nil _⟩ | (apply Silent.one; rw [step_live live]; rfl)

theorem Advances.omit {f fs g gs} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (fresh : q.limit ≤ n) (bill : Bill q (f::fs) (g::gs)) (input : simple n e = true)
    (output : simple n e' = true) (term : Code q e e') (body : Code (q.define n e') u v) :
    Advances d d' 1 (machine s x a (.eval (.bind false [some n] (.meter (f::fs) e) u)))
      (machine s y b (.eval (payFirst (g::gs) v))) := by
  intro z es actual
  rw [step_live live] at actual
  cases actual
  obtain ⟨m,path⟩ := enter (d' := d') live (g::gs) v y b
  unfold appendPrices at path
  cases h : pending (g::gs) (feeOperand v) with
  | mk more inner =>
    rw [h] at path
    exact ⟨0,_,m,path,.charging stack bill (.move fresh input output term body (afterPrices h)),by omega⟩

theorem Advances.inlineLocal {f fs} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (bill : (f::fs).all q.keepFee = true) (join : LocalEvaluation q n e u v) :
    Advances d d' 1 (machine s x a (.eval (.bind false [some n] (.meter (f::fs) e) u)))
      (machine s y b (.eval (appendPrices (f::fs) v))) := by
  intro z es first
  rw [step_live live] at first
  cases first
  unfold appendPrices
  cases h : pending (f::fs) v with
  | mk more inner =>
    exact .wait (.charging stack (Bill.keep bill) (.inlineLocal join (afterPrices h))) (by decide)

theorem Advances.enteredOmit {f fs g gs} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (fresh : q.limit ≤ n) (bill : Bill q (f::fs) (g::gs)) (input : simple n e = true)
    (output : simple n e' = true) (term : Code q e e') (body : Code (q.define n e') u v)
    (inside : meterInOperand (payFirst (g::gs) v) = true) :
    Advances d d' 2 (machine s x a (.eval (.bind false [some n] (.meter (f::fs) e) u)))
      (machine s y (feeStack (payFirst (g::gs) v) b) (.eval (feeOperand (payFirst (g::gs) v)))) := by
  have same : feeStack (payFirst (g::gs) v) b = feeStack v b ∧
      feeOperand (payFirst (g::gs) v) = appendPrices (g::gs) (feeOperand v) := by
    cases v <;> first | contradiction | exact ⟨rfl,rfl⟩
  rw [same.1,same.2]
  intro z es actual
  rw [step_live live] at actual
  cases actual
  unfold appendPrices
  cases h : pending (g::gs) (feeOperand v) with
  | mk more inner =>
    exact .wait (.charging stack bill (.move fresh input output term body (afterPrices h))) (by decide)

end Decompiler.High.Simplify
