import Decompiler.High.Track.RepeatValues

/-!
A second evaluation of an immutable conditional value can keep the
original price schedule by consulting the first choice. Each charge
on the chosen arm remains a separate operation. An inactive charge
is a silent zero-cost step, including when no gas is left.
-/
namespace Decompiler.High.Track.Choice
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Decompiler.High.Track.Repeat.valuesChargeMemory from Decompiler.High.Track.RepeatValues

/-- A temporary Boolean may shadow one name. No use of that name is
    permitted until a new binding or a verified substitution. -/
def Apart (k : Nat) (x y : Locals) : Prop := ∀ i, i ≠ k → x.lookup i = y.lookup i

theorem Apart.push {k x y} (agree : Apart k x y) (n : Nat) (v : Scalar) :
    Apart k ((n,v)::x) ((n,v)::y) := by
  intro i ne
  simp only [List.lookup,agree i ne]

private def allowed (k : Nat) : Operand → Bool
  | .var n => n != k
  | .const _ => true

private theorem resolve {k x y} (agree : Apart k x y) (o : Operand) (ok : allowed k o = true) :
    o.resolve x = o.resolve y := by
  cases o with
  | const => rfl
  | var n => simp [Operand.resolve,agree n (by simpa [allowed] using ok)]

def independent (k : Nat) : Fee → Bool
  | .fixed _ => true
  | .memory _ off size _ => allowed k off && allowed k size
  | _ => false

inductive Prices (x y : Locals) : List Fee → List Fee → Prop where
  | nil : Prices x y [] []
  | step {f g fs gs} : (∀ s, charge x s f = charge y s g) → Prices x y fs gs →
      Prices x y (f::fs) (g::gs)
  | skip {g fs gs} : (∀ s, charge y s g = some s) → Prices x y fs gs →
      Prices x y fs (g::gs)

variable {k : Nat} {x y : Locals} {fs gs : List Fee}

theorem Prices.keep (agree : Apart k x y) (ok : fs.all (independent k) = true) :
    Prices x y fs fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
    refine .step (fun s => ?_) (ih tail)
    cases f <;> try contradiction
    case fixed => rfl
    case memory base off size rate =>
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp head
      simp only [charge,Fee.quote,resolve agree off a,resolve agree size b]
      rfl

theorem Prices.append {fs' gs' : List Fee} (first : Prices x y fs gs)
    (second : Prices x y fs' gs') : Prices x y (fs ++ fs') (gs ++ gs') := by
  induction first with
  | nil => exact second
  | step ok _ ih => exact .step ok ih
  | skip ok _ ih => exact .skip ok ih

def charges (k : Nat) (arm : Bool) (costs : List Nat) : List Fee :=
  costs.map fun n => if arm then .branch k n 0 else .branch k 0 n

def schedule (k : Nat) (yes no : List Nat) : List Fee :=
  charges k true yes ++ charges k false no

private theorem zeroPrice (s : State) : pay s 0 s.activeWords.toNat = s := by
  have id : UInt256.ofNat s.activeWords.toNat = s.activeWords := by
    unfold UInt256.ofNat UInt256.toNat
    simp
  simp [pay,id]

private theorem selected {flag : Bool} (read : y.lookup k = some (.boolean flag)) (costs : List Nat) :
    Prices x y (costs.map Fee.fixed) (charges k flag costs) := by
  induction costs with
  | nil => exact .nil
  | cons n ns ih =>
    refine .step (fun s => ?_) ih
    cases flag <;> simp [charge,Fee.quote,read]

private theorem skipped {flag : Bool} (read : y.lookup k = some (.boolean flag)) (costs : List Nat) :
    Prices x y [] (charges k (!flag) costs) := by
  induction costs with
  | nil => exact .nil
  | cons n ns ih =>
    refine .skip (fun s => ?_) ih
    cases flag <;> simp [charge,Fee.quote,read,zeroPrice]

theorem Prices.branch {flag : Bool} (read : y.lookup k = some (.boolean flag)) (yes no : List Nat) :
    Prices x y ((if flag then yes else no).map Fee.fixed) (schedule k yes no) := by
  cases flag
  · exact (skipped read yes).append (selected read no)
  · simpa [schedule] using (selected (x := x) read yes).append (skipped read no)

variable {d d' : Document} {s : State} {a b : List Kont} {R : Machine → Machine → Prop}
    {e f : EvmLang.High.Expr}

/-- The original failing step must still match, even if the charge is
    the last operation in one arm and the other arm is longer. -/
theorem Prices.prefix {more : List Fee} (fees : Prices x y fs gs)
    (live : s.isDone = false)
    (next : ∀ {t : State}, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.eval e)) (machine t y b (.eval (.meter more f)))) :
    Pair d d' R (machine s x a (.eval (.meter fs e)))
      (machine s y b (.eval (.meter (gs ++ more) f))) := by
  induction fees generalizing s with
  | nil =>
    refine Outline.before (.one ?_) ⟨0,.nil _⟩ (next live rfl)
    rw [step_live live]; rfl
  | @skip g fs gs zero _ ih =>
    refine Outline.before ⟨0,.nil _⟩ (.one ?_) (ih live next)
    rw [step_live live]
    change (do let t ← charge y s g
               some (machine t y b (.eval (.meter (gs ++ more) f)),observeExit t)) = _
    simp [zero,observeExit,live]
  | @step fee target fs gs same _ ih =>
    have step (doc : Document) (env : Locals) (ks : List Kont) (body : Expr) (cost : Fee)
        (fees : List Fee) :
        doc.step (machine s env ks (.eval (.meter (cost::fees) body))) =
          (do let t ← charge env s cost
              some (machine t env ks (.eval (.meter fees body)),observeExit t)) := by
      rw [step_live live]; rfl
    cases paid : charge x s fee with
    | none => exact Outline.stuck live live (by rw [step,paid]; rfl)
    | some t =>
      have left := step d x a e fee fs
      have right := step d' y b f target (gs ++ more)
      rw [← same] at right
      simp only [paid,bind,Option.bind] at left right
      cases running : t.isDone with
      | true => exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit left right running running⟩
      | false =>
        have silent : observeExit t = [] := by simp [observeExit,running]
        rw [silent] at left right
        apply Outline.before (.one left) (.one right)
        exact ih running (fun active eq => next active
          (eq.trans (Decompiler.High.Track.Repeat.valuesChargeMemory paid)))

theorem Prices.run (fees : Prices x y fs gs) (live : s.isDone = false)
    (next : ∀ {t : State}, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.eval e)) (machine t y b (.eval f))) :
    Pair d d' R (machine s x a (.eval (.meter fs e))) (machine s y b (.eval (.meter gs f))) := by
  simpa only [List.append_nil] using
    (fees.prefix (more := []) (e := e) (f := f) (a := a) (b := b)
      (d := d) (d' := d') (R := R) live (by
        intro t ready mem
        refine Outline.before ⟨0,.nil _⟩ (.one ?_) (next ready mem)
        rw [step_live ready]; rfl))

end Decompiler.High.Track.Choice
