import Decompiler.High.Simplify.Stack

/-!
The correspondence includes both the point before entering the next
statement and the point just inside its first operand. This distinction
lets a moved price precede a binding or a sequence without introducing
an extra block. A finite silent prefix accounts for evaluating the old
pure term and installing its value in the old lexical environment.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured

/-- A normal omission may join the next price list and resume with
    a lexical substitution. A terminal join finishes inside the binding
    with no outstanding substitution. Both preserve each individual fee. -/
inductive AfterFees (q : Scope) (n : Nat) (e u : Expr) (b : List Kont) :
    List Kont → List Fee → Expr → Prop where
  | move {e' v more inner} : q.limit ≤ n → simple n e = true → simple n e' = true →
      Code q e e' → Code (q.define n e') u v →
      ((more = [] ∧ feeOperand v = inner) ∨ feeOperand v = .meter more inner) →
      AfterFees q n e u b (feeStack v b) more inner
  | inlineLocal {v more inner} : LocalEvaluation q n e u v →
      ((more = [] ∧ v = inner) ∨ v = .meter more inner) →
      AfterFees q n e u b b more inner

inductive Related (d d' : Document) : Nat → Machine → Machine → Prop where
  | start {q s x y a b u v} : Stacks d'.functions q x y a b → Code q u v →
      Related d d' 0 (machine s x a (.start u)) (machine s y b (.start v))
  | eval {q s x y a b u v} : Stacks d'.functions q x y a b → Code q u v →
      Related d d' 1 (machine s x a (.eval u)) (machine s y b (.eval v))
  | discard {q s x y a b e e' u v} : Stacks d'.functions q x y a b → Discard q e e' → Code q u v →
      Related d d' 1 (machine s x (.next u::a) (.eval e)) (machine s y (.next v::b) (.eval e'))
  | inside {q s x y a b u v} : Stacks d'.functions q x y a b → Code q u v → meterInOperand v = true →
      Related d d' 2 (machine s x a (.eval u)) (machine s y (feeStack v b) (.eval (feeOperand v)))
  | values {q s x y a b vs} : Stacks d'.functions q x y a b →
      Related d d' a.length (machine s x a (.values vs)) (machine s y b (.values vs))
  | transfer {q s x y a b vs} : Stacks d'.functions q x y a b →
      Related d d' a.length (machine s x a (.transfer vs)) (machine s y b (.transfer vs))
  | run {q s x y a b u v} : Stacks d'.functions q x y a b → Code q u v →
      Related d d' 0 (machine s x a (.runLoop (.repeatBody u))) (machine s y b (.runLoop (.repeatBody v)))
  | args {q s x y a b t vs us us'} : Stacks d'.functions q x y a b → Direct t → Codes q us us' →
      Related d d' 0 (machine s x a (.args t vs us)) (machine s y b (.args t vs us'))
  | child {q s x y a b name} : Stacks d'.functions q x y a b →
      Related d d' 0 (machine s x a (.child name)) (machine s y b (.child name))
  | charging {q : Scope} {s x y a b n f fs u e more inner ks} :
      Stacks d'.functions q x y a b → (f::fs).all q.keepFee = true →
      AfterFees q n e u b ks more inner →
      Related d d' 0 (machine s x (.bind [some n] u::a) (.eval (.meter (f::fs) e)))
        (machine s y ks (.eval (.meter (f::(fs++more)) inner)))
  | silent {k m n x y x' y'} : y.done = false →
      Steps (language d) (n+1) x [] x' → Steps (language d') m y [] y' →
      Related d d' k x' y' → Related d d' (k+n+1) x y
  | exit {x y a b events} : x.done = false → y.done = false → d.step x = some (a,events) →
      d'.step y = some (b,events) → a.done = true → b.done = true → Related d d' 0 x y
  | closed {x y} : x.done = y.done → d.step x = none → Related d d' 0 x y

variable {d d' : Document} {k : Nat} {x y z : Machine} {es : List Event}

def Follows (d d' : Document) (k : Nat) (y z : Machine) (es : List Event) : Prop :=
  ∃ j w n, Steps (language d') n y es w ∧ Related d d' j z w ∧ (n = 0 → j < k)

def Advances (d d' : Document) (k : Nat) (x y : Machine) : Prop :=
  ∀ {z es}, d.step x = some (z,es) → Follows d d' k y z es

theorem Related.done (ok : Related d d' k x y) : x.done = y.done := by
  cases ok <;> try rfl
  case exit => exact Eq.trans (by assumption : x.done = false) (Eq.symm (by assumption : y.done = false))
  case closed => assumption
  case silent =>
    rename_i path notDone moved
    rw [notDone]
    apply Bool.eq_false_iff.mpr
    intro halt
    have active {a b events n} (h : Steps (language d) (n+1) a events b) (bad : a.done = true) : False := by
      cases h with
      | cons first _ =>
        change d.step a = _ at first
        rw [Document.halted bad] at first; contradiction
    exact active path halt

theorem Follows.one {w j} (step : d'.step y = some (w,es)) (more : Related d d' j z w) :
    Follows d d' k y z es :=
  ⟨j,w,1,Steps.one step,more,by omega⟩

theorem Follows.wait {j} (more : Related d d' j z y) (lt : j < k) :
    Follows d d' k y z [] := ⟨j,y,0,.nil _,more,fun _ => lt⟩

theorem Advances.ofStep {s a b c} (live : State.isDone s = false)
    (first : d.step x = some (z,es)) {j w}
    (step : transition d' (machine s a b c) = some (w,es)) (more : Related d d' j z w) :
    Advances d d' k x (machine s a b c) := by
  intro last events actual
  cases Option.some.inj (first.symm.trans actual)
  exact Follows.one ((step_live live).trans step) more

theorem Advances.pair {s a b c t u v z' es'} (live : State.isDone s = false)
    (first : transition d (machine s a b c) = some (z',es')) {j next}
    (step : transition d' (machine s t u v) = some (next,es')) (more : Related d d' j z' next) :
    Advances d d' k (machine s a b c) (machine s t u v) :=
  Advances.ofStep live ((step_live live).trans first) step more

theorem Advances.idle {s a b c z' j} (live : State.isDone s = false)
    (first : transition d (machine s a b c) = some (z',[])) (more : Related d d' j z' y) (lt : j < k) :
    Advances d d' k (machine s a b c) y := by
  intro last events actual
  rw [step_live live,first] at actual
  cases actual
  exact Follows.wait more lt

theorem Advances.inactive (h : x.done = true) : Advances d d' k x y := by
  intro _ _ first
  rw [Document.halted h] at first; contradiction

theorem Advances.stuck (h : d.step x = none) : Advances d d' k x y := by
  intro _ _ first
  rw [h] at first; contradiction

private theorem split_silent {n x' z'} (path : Steps (language d) (n+1) x [] x')
    (step : d.step x = some (z',es)) : es = [] ∧ Steps (language d) n z' [] x' := by
  suffices aux : ∀ {events}, Steps (language d) (n+1) x events x' →
      ∃ rest, events = es ++ rest ∧ Steps (language d) n z' rest x' by
    obtain ⟨rest,eq,left⟩ := aux path
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨rfl,left⟩
  intro _ run
  cases run with
  | cons first later =>
    cases Option.some.inj (step.symm.trans first)
    exact ⟨_,rfl,later⟩

theorem Advances.silent {n m x' y'} (notDone : y.done = false)
    (path : Steps (language d) (n+1) x [] x') (moved : Steps (language d') m y [] y')
    (more : Related d d' k x' y') : Advances d d' (k+n+1) x y := by
  intro z es first
  obtain ⟨rfl,steps⟩ := split_silent path first
  cases n with
  | zero => cases steps; exact ⟨k,y',m,moved,more,by omega⟩
  | succ n => exact Follows.wait (.silent notDone steps moved more) (by omega)

/-- Two nonempty silent prefixes can be compared independently of their
    lengths. The first target step provides progress for this source step. -/
theorem Advances.segments {x' y' : Machine} {j} (target : y'.done = false)
    (path : Segment (language d) x [] x') (moved : Segment (language d') y [] y')
    (last : Related d d' j x' y') : Advances d d' k x y := by
  obtain ⟨n,path⟩ := path
  obtain ⟨m,moved⟩ := moved
  intro z es first
  obtain ⟨rfl,left⟩ := split_silent path first
  cases n with
  | zero =>
    cases left
    exact ⟨j,_,_,moved,last,by omega⟩
  | succ n =>
    exact ⟨_,_,_,moved,.silent target left (.nil y') last,by omega⟩

theorem Advances.fragment {q next : Scope} {x y : Locals} {a b : List Kont} {s : State}
    {u v src dst} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (h : Fragment q next src dst u v) (body : Code next u v) (pre : Bool) :
    Advances d d' k (machine s x a (.eval src)) (Prepared s y b dst pre) := by
  obtain ⟨p,r,path,moved,active,open',out⟩ :=
    h.runs d d' stack.library s live x y stack.agree a b pre
  have nextStep : ∃ j, Related d d' j p r := by
    cases out with
    | stuck bad => exact ⟨_,.closed (active.trans open'.symm) bad⟩
    | exit l t lo hi => exact ⟨_,.exit active open' l t lo hi⟩
    | success ok =>
      cases ok with
      | returned => exact ⟨_,.values stack⟩
      | nextExpr ext =>
        cases ext with
        | same => exact ⟨_,.eval stack body⟩
        | frame ext => exact ⟨_,.eval (.fragment stack ext) body⟩
      | operand ext =>
        cases ext with
        | same => exact ⟨_,.values (.push stack (.collect .prim .nil))⟩
        | frame ext => exact ⟨_,.values (.push (.fragment stack ext) (.collect .prim .nil))⟩
  obtain ⟨j,nextStep⟩ := nextStep
  exact fun {_ _} step => Advances.segments open' path moved nextStep step

end Decompiler.High.Simplify
