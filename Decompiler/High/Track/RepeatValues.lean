import Decompiler.High.Track.RepeatSpec
import Decompiler.High.Track.Facts

/-!
Repeatable values may still fail to evaluate or run out of gas. Match the
actual charges and use the unchanged memory image to identify each result.
-/
namespace Decompiler.High.Track.Repeat
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private EvmLang.High.contextual from EvmLang.Resources

private theorem valuesRetains (i : Nat) : Scope.retains {} i = true := by
  simp [Scope.retains,Scope.visible,Scope.tracks]

private theorem valuesKeepFee (fee : Fee) : Scope.keepFee {} fee = true := by
  have keep (o : Operand) : Scope.keep {} o = true := by
    cases o <;> simp [Scope.keep,valuesRetains]
  cases fee <;> simp [Scope.keepFee,valuesRetains,keep]

private theorem valuesPayMemory (s : State) (cost words : Nat) :
    (pay s cost words).memory = s.memory := by
  unfold pay
  split <;> rfl

private theorem valuesChargeMemory {s t : State} {x : Locals} {fee : Fee}
    (paid : charge x s fee = some t) : t.memory = s.memory := by
  cases q : fee.quote x s.activeWords.toNat with
  | some bill =>
    obtain ⟨cost,words⟩ := bill
    rw [charge_of_quote q] at paid
    cases paid
    exact valuesPayMemory s cost words
  | none =>
    simp only [charge,q] at paid
    cases fee <;> try contradiction
    case returnRange base dst source n rate =>
      cases off : source.resolve x <;> simp [EvmLang.High.contextual,off] at paid
      cases size : n.resolve x <;> simp [size] at paid
      cases quoted : (Fee.memory base dst n rate).quote x s.activeWords.toNat <;>
        simp [quoted] at paid
      split at paid <;> simp at paid <;> subst t
      · rfl
      · exact valuesPayMemory _ _ _
    case accountRange base owner dst n rate =>
      cases addr : owner.resolve x <;> simp [EvmLang.High.contextual,addr] at paid
      cases quoted : (Fee.memory base dst n rate).quote x s.activeWords.toNat <;>
        simp [quoted] at paid
      subst t
      exact valuesPayMemory _ _ _

/-- The two bodies can differ. A failed charge can block the source or exit
    on both sides before either body is reached. -/
theorem chargePrefix {fs more : List Fee} {e f : EvmLang.High.Expr} {d d' : Document} {s : State}
    {x y : Locals} {a b : List Kont} {R : Machine → Machine → Prop}
    (live : s.isDone = false) (eq : Scope.agree {} x y)
    (next : ∀ {t : State}, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.eval e)) (machine t y b (.eval (.meter more f)))) :
    Pair d d' R (machine s x a (.eval (.meter fs e))) (machine s y b (.eval (.meter (fs ++ more) f))) := by
  induction fs generalizing s with
  | nil =>
    refine Outline.before (.one ?_) ⟨0,.nil _⟩ (next live rfl)
    rw [step_live live]; rfl
  | cons fee fees ih =>
    have step (doc : Document) (env : Locals) (ks : List Kont) (body : Expr) (fees : List Fee) :
        doc.step (machine s env ks (.eval (.meter (fee::fees) body))) =
          (do let t ← charge env s fee
              some (machine t env ks (.eval (.meter fees body)),observeExit t)) := by
      rw [step_live live]; rfl
    cases paid : charge x s fee with
    | none => exact Outline.stuck live live (by rw [step,paid]; rfl)
    | some t =>
      have left := step d x a e fees
      have right := step d' y b f (fees ++ more)
      rw [← eq.fee s (valuesKeepFee fee)] at right
      simp only [paid,bind,Option.bind] at left right
      cases running : t.isDone with
      | true => exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit left right running running⟩
      | false =>
        have silent : observeExit t = [] := by simp [observeExit,running]
        rw [silent] at left right
        apply Outline.before (.one left) (.one right)
        exact ih running (fun active same => next active (same.trans (valuesChargeMemory paid)))

theorem priced {fs : List Fee} {e f : EvmLang.High.Expr} {d d' : Document} {s : State}
    {x y : Locals} {a b : List Kont} {R : Machine → Machine → Prop}
    (live : s.isDone = false) (eq : Scope.agree {} x y)
    (next : ∀ {t : State}, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.eval e)) (machine t y b (.eval f))) :
    Pair d d' R (machine s x a (.eval (.meter fs e))) (machine s y b (.eval (.meter fs f))) := by
  simpa only [List.append_nil] using
    (chargePrefix (fs := fs) (more := []) (e := e) (f := f) (a := a) (b := b)
      (d := d) (d' := d') (R := R) live eq (by
        intro t ready mem
        refine Outline.before ⟨0,.nil _⟩ (.one ?_) (next ready mem)
        rw [step_live ready]; rfl))

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {R : Machine → Machine → Prop} {n k : Nat} {e : Expr}

mutual
private theorem valuesRead (im : Option Scalar) (eq : Scope.agree {} x y) (e : Expr) :
    readTerm im x e = readTerm im y e := by
  cases e <;> try rfl
  case var i => exact eq.present (valuesRetains i)
  case apply op fs es => rw [readTerm,readTerm,valuesReads im eq es]
termination_by structural e

private theorem valuesReads (im : Option Scalar) (eq : Scope.agree {} x y) (es : List Expr) :
    readTerms im x es = readTerms im y es := by
  cases es with
  | nil => rfl
  | cons v vs => rw [readTerms,readTerms,valuesRead im eq v,valuesReads im eq vs]
termination_by structural es
end

private theorem valuesLength {im : Option Scalar} {es : List Expr} {vs : List Scalar}
    (hit : readTerms im x es = some vs) : vs.length = es.length := by
  induction es generalizing vs with
  | nil => rw [readTerms] at hit; cases hit; rfl
  | cons e es ih =>
    simp only [readTerms,bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,rest,final⟩ := hit
    cases final
    exact congrArg Nat.succ (ih rest)

/-- Only a successful read reaches the continuation. -/
private theorem valuesArrive {α : Type} {v : Option α} {u w : Machine} {l r : α → Machine}
    (left : Arrives d u (v.map l)) (right : Arrives d' w (v.map r)) (live : w.done = false)
    (next : ∀ z, v = some z → Pair d d' R (l z) (r z)) : Pair d d' R u w := by
  cases v with
  | none =>
    obtain ⟨_,path,active,bad⟩ := left
    exact Outline.before path ⟨0,.nil _⟩ (Outline.stuck active live bad)
  | some z => exact Outline.before left right (next z rfl)

private theorem valuesTerm (live : s.isDone = false) (eq : Scope.agree {} x y)
    (ok : admissible true n e = true)
    (next : ∀ v, fetch s.memory x e = some v →
      Pair d d' R (machine s x a (.values [v])) (machine s y b (.values [v]))) :
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e)) := by
  have left := evaluateWith (d := d) true x a live e ok
  have right := evaluateWith (d := d') true y b live e ok
  rw [← valuesRead _ eq e] at right
  exact valuesArrive left right live next

private theorem valuesScalar (ok : admissible true n e = true) : Evaluates e 1 where
  run := by
    intro d d' s x y a b R live eq next
    apply valuesTerm live eq ok
    intro v hit
    refine next live rfl ?_ rfl
    have shape : result s.memory x e = (fetch s.memory x e).map (fun w => [w]) := by
      cases e <;> try contradiction
      all_goals rfl
    rw [shape,hit]; rfl

private theorem valuesTuple {es : List Expr} (ok : admissibleList true n es = true) :
    Evaluates (.tuple es) es.length where
  run := by
    intro d d' s x y a b R live eq next
    have start (doc : Document) (env : Locals) (ks : List Kont) :
        doc.step (machine s env ks (.eval (.tuple es))) =
          some (machine s env ks (.args .tuple [] es),[]) := by rw [step_live live]; rfl
    apply Outline.before (.one (start d x a)) (.one (start d' y b))
    have left := evaluateList (d := d) true x a live .tuple [] es ok
    have right := evaluateList (d := d') true y b live .tuple [] es ok
    rw [← valuesReads _ eq es] at right
    apply valuesArrive left right live
    intro vs hit
    have finish (doc : Document) (env : Locals) (ks : List Kont) :
        doc.step (machine s env ks (.args .tuple (vs.reverse ++ []) [])) =
          some (machine s env ks (.values vs),[]) := by
      rw [step_live live,List.append_nil]
      simp only [transition,List.reverse_reverse]
      rfl
    exact Outline.before (.one (finish d x a)) (.one (finish d' y b))
      (next live rfl hit (valuesLength hit))

private theorem valuesMeter {fs : List Fee} (body : Evaluates e k) :
    Evaluates (.meter fs e) k where
  run := by
    intro d d' s x y a b R live eq next
    apply priced live eq
    intro t active same
    apply body.run active eq
    intro u vs running mem hit len
    refine next running (mem.trans same) ?_ len
    rw [result,← same]
    exact hit

private theorem valuesBranch {c yes no : Expr} (test : admissible true n c = true)
    (left : Evaluates yes k) (right : Evaluates no k) : Evaluates (.branch c yes no) k where
  run := by
    intro d d' s x y a b R live eq next
    have start (doc : Document) (env : Locals) (ks : List Kont) :
        doc.step (machine s env ks (.eval (.branch c yes no))) =
          some (machine s env (.choose yes no::ks) (.eval c),[]) := by rw [step_live live]; rfl
    apply Outline.before (.one (start d x a)) (.one (start d' y b))
    apply valuesTerm live eq test
    intro v hit
    cases v <;> try exact Outline.stuck live live (by rw [step_live live]; rfl)
    case boolean flag =>
      have choose (doc : Document) (env : Locals) (ks : List Kont) :
          doc.step (machine s env (.choose yes no::ks) (.values [.boolean flag])) =
            some (machine s env ks (.eval (if flag then yes else no)),[]) := by
        rw [step_live live]; cases flag <;> rfl
      apply Outline.before (.one (choose d x a)) (.one (choose d' y b))
      have arm : Evaluates (if flag then yes else no) k := by
        cases flag
        · exact right
        · exact left
      apply arm.run live eq
      intro t vs running mem values len
      refine next running mem ?_ len
      rw [result,hit]
      cases flag <;> exact values

/-- Both arms must deliver the requested arity on success. Prices on the
    selected path are checked by the evaluator even when the read fails. -/
def recognize : Recognize
  | .meter _ e,k => do
    let body ← recognize e k
    return ⟨valuesMeter body.down⟩
  | .branch c yes no,k =>
    if test : admissible true Track.limit c then do
      let left ← recognize yes k
      let right ← recognize no k
      return ⟨valuesBranch test left.down right.down⟩
    else none
  | .tuple es,k =>
    if ok : es.length = k ∧ admissibleList true Track.limit es then
      some ⟨ok.1 ▸ valuesTuple ok.2⟩
    else none
  | e,1 => if ok : admissible true Track.limit e then some ⟨valuesScalar ok⟩ else none
  | _,_ => none
termination_by structural e _ => e

end Decompiler.High.Track.Repeat
