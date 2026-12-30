import Decompiler.High.Outline.ChoiceDeliver

/-!
An arm evaluates its original expressions in order, including their
partial cases. The extra byte image is read only after the final result.
-/
namespace Decompiler.High.Outline.ImageChoice
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private Selection.tupleStep from Decompiler.High.Outline.Selection

variable {d d' : Document} {s : State} {q : Scope} {x y z : Locals} {m : ByteArray}
  {a b : List Kont} {u v : Expr} {ns : List Nat} {ρ : Names} {es : List Expr}

private theorem width {im : Option Scalar} {vs : List Scalar} (ok : readTerms im x es = some vs) :
    vs.length = es.length := by
  induction es generalizing vs with
  | nil => rw [readTerms] at ok; cases ok; rfl
  | cons e es ih =>
    simp only [readTerms,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,rest,final⟩ := ok
    cases final
    exact congrArg Nat.succ (ih rest)

private theorem appendImage {vs : List Scalar} {i : Nat} {w : Scalar}
    (ok : computeList z es = some vs) (last : z.lookup i = some w) :
    computeList z (es ++ [.var i]) = some (vs ++ [w]) := by
  induction es generalizing vs with
  | nil =>
    rw [computeList,readTerms] at ok
    cases ok
    simp [computeList,readTerms,readTerm,last]
  | cons e es ih =>
    simp only [computeList,readTerms,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨val,get,rest,tail,final⟩ := ok
    cases final
    rw [List.cons_append,computeList,readTerms,get,show readTerms none z (es ++ [.var i]) = _ from ih tail]
    rfl

private theorem simpleAppend {i limit : Nat} (small : i < limit) (ok : simpleList limit es = true) :
    simpleList limit (es ++ [.var i]) = true := by
  induction es with
  | nil => simp [simpleList,admissibleList,admissible,small]
  | cons e es ih =>
    obtain ⟨one,rest⟩ := (Bool.and_eq_true _ _).mp ok
    exact (Bool.and_eq_true _ _).mpr ⟨one,ih rest⟩

private theorem tuple {R : Machine → Machine → Prop} (live : s.isDone = false)
    (matched : Matches ρ x z m) (image : ρ.image = true) (vs : Terms true ρ es)
    (done : ∀ vals, vals.length = es.length → Pair d d' R
      (machine (withMemory s m) x a (.values vals))
      (machine s z b (.values (vals ++ [contents m])))) :
    Pair d d' R (machine (withMemory s m) x a (.eval (.tuple es)))
      (machine s z b (.eval (.tuple (vs.terms ++ [.var ρ.current])))) := by
  let old := withMemory s m
  let args := vs.terms ++ [.var ρ.current]
  have running : old.isDone = false := live
  have left : d.step (machine old x a (.eval (.tuple es))) =
      some (machine old x a (.args .tuple [] es),[]) := by rw [step_live running]; rfl
  have right : d'.step (machine s z b (.eval (.tuple args))) =
      some (machine s z b (.args .tuple [] args),[]) := by rw [step_live live]; rfl
  apply before (.one left) (.one right)
  have first := evaluateList (d := d) true x a running .tuple [] es vs.source
  have second := evaluateList (d := d') false z b live .tuple [] args
    (simpleAppend (matched.bound image) vs.pure)
  change Arrives _ _ ((readTerms (some (contents m)) x es).map _) at first
  change Arrives _ _ ((computeList z (vs.terms ++ [.var ρ.current])).map _) at second
  have same := vs.equal (m := m) matched.lookup (fun _ => matched.buffer image)
  cases out : readTerms (some (contents m)) x es with
  | none =>
    rw [out] at first
    obtain ⟨_,steps,active,bad⟩ := first
    exact ⟨_,_,steps,⟨0,.nil _⟩,active,live,.stuck bad⟩
  | some vals =>
    rw [out] at first
    rw [appendImage (same.symm.trans out) (matched.buffer image)] at second
    apply before first second
    exact before (.one (Selection.tupleStep d running x a vals))
      (.one (Selection.tupleStep d' live z b (vals ++ [contents m]))) (done vals (width out))

private theorem finish (out : Destination) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (live : s.isDone = false) (xs : Locals) (cnt : Nat) (matched : Matches ρ (xs++x) z m)
    (current : ρ.image = true) (vs : Terms true ρ es) (size : out.count = es.length) :
    Pair d d' (Resume q (out.next q) x y a b u v)
      (machine (withMemory s m) (xs++x) (popMany xs (out.left u a)) (.eval (ending es)))
      (machine s z (List.replicate cnt (.pop 1) ++ .restore y::out.right v b)
        (.eval (withImage es vs.terms ρ.current))) := by
  cases out with
  | update =>
    have empty := List.length_eq_zero_iff.mp size.symm
    subst es
    refine before (.one ?_) (.one ?_) (Destination.updateDone (m := m) (z := z) live xs cnt)
    · rw [step_live (show (withMemory s m).isDone = false from live)]; rfl
    · rw [step_live live]
      change (do
        let w ← z.lookup ρ.current
        some (machine s z (List.replicate cnt (Kont.pop 1) ++ Kont.restore y::Kont.setBuffer::Kont.next v::b)
          (.values [w]),[])) = _
      rw [matched.buffer current]; rfl
  | values ids tmp nonempty separate =>
    change ids.length = es.length at size
    have more : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr (fun eq =>
      nonempty (List.length_eq_zero_iff.mp (size.trans (by rw [eq]; rfl))))
    simp only [ending,withImage,more,Bool.false_eq_true,ite_false]
    apply tuple live matched current vs
    intro vals count
    exact Destination.valuesDone live active clean nonempty separate xs cnt vals (size.trans count.symm)
  | nested ids tmp nonempty separate distinct =>
    change ids.length = es.length at size
    have more : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr (fun eq =>
      nonempty (List.length_eq_zero_iff.mp (size.trans (by rw [eq]; rfl))))
    simp only [ending,withImage,more,Bool.false_eq_true,ite_false]
    apply tuple live matched current vs
    intro vals count
    exact Destination.scopedDone live active clean nonempty separate distinct xs cnt vals (size.trans count.symm)

theorem Lowered.run {arm : Arm} (t : Lowered arm ns) (out : Destination)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true) (live : s.isDone = false)
    (matched : Matches (initial ns) x z s.memory) (size : out.count = arm.values.length) :
    Pair d d' (Resume q (out.next q) x y a b u v)
      (machine s x (out.left u a) (.eval arm.source))
      (machine s z (.restore y::out.right v b) (.eval t.body)) := by
  refine t.code.lowered.run (d := d) (d' := d') (u := Meters arm.fees (ending arm.values))
    (v := Meters t.fees (withImage arm.values t.results.terms t.code.finalNames.current))
    live matched false (by simp) ?_
  intro state running _ xs env mem _ _ agreement
  apply t.paid.run agreement.lookup running
  intro last ready _
  exact finish out active clean ready xs _ agreement t.buffer t.results size

end Decompiler.High.Outline.ImageChoice
