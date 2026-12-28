import Decompiler.High.Track.RepeatSteps
import Decompiler.High.Track.RepeatValues

/-! Guards consume the same ordered fees even when a prior observation
    or a local alias determines every successful Boolean result. -/
namespace Decompiler.High.Track.Repeat
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured
open Outline (before beginBoth stuck)

def Tests (P Q : Pre) (e f : EvmLang.High.Expr) : Prop :=
  ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont} {R : Machine → Machine → Prop},
    s.isDone = false → Scope.agree {} x y → P s.memory x →
    (∀ {t : State}, t.isDone = false → Q t.memory x →
      Pair d d' R (machine t x a (.values [.unit])) (machine t y b (.values [.unit]))) →
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval f))

variable {d d' : Document} {x y : Locals} {s : State} {a b : List Kont} {R : Machine → Machine → Prop}
    {P Q : Pre} {e f u v c h : EvmLang.High.Expr} {fs : List Fee} {flag : Bool} {n : Nat}

private theorem now {i : Control} {m : Machine} (live : s.isDone = false)
    (go : transition d (machine s x a i) = some (m,[])) :
    Silent d (machine s x a i) m :=
  .one ((step_live live).trans go)

theorem Tests.seq (ok : Tests P Q e f) : Leads P Q (.seq e u) (.seq f v) u v := by
  intro d d' s x y a b R live eq pre next
  apply beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
  apply ok live eq pre
  intro t active known
  exact before (now active rfl) (now active rfl) (next active eq .base known)

private theorem scalar {m x} (ok : admissible true n c = true) :
    result m x c = (fetch m x c).map (fun value => [value]) := by
  cases c <;> first | rfl | contradiction

private def passFrame (c : EvmLang.High.Expr) (flag : Bool) : Kont :=
  if flag then .choose (.literal .unit) c else .choose c (.literal .unit)

private theorem beginTest (live : s.isDone = false) :
    Silent d (machine s x a (.eval (guardArm c flag e)))
      (machine s x (passFrame e flag::a) (.eval c)) := by
  cases flag <;> exact now live rfl

private theorem accept (live : s.isDone = false) :
    Silent d (machine s x (passFrame e flag::a) (.values [.boolean flag]))
      (machine s x a (.values [.unit])) := by
  cases flag <;> exact (now live rfl).then (now live rfl)

private theorem reject (live : s.isDone = false) :
    Silent d (machine s x (passFrame e flag::a) (.values [.boolean (!flag)]))
      (machine s x a (.eval e)) := by
  cases flag <;> exact now live rfl

private theorem check {w : Scalar} (live : s.isDone = false) (eq : Scope.agree {} x y)
    (closed : Closes e)
    (pass : w = .boolean flag →
      Pair d d' R (machine s x a (.values [.unit])) (machine s y b (.values [.unit]))) :
    Pair d d' R (machine s x (passFrame e flag::a) (.values [w]))
      (machine s y (passFrame e flag::b) (.values [w])) := by
  cases w with
  | boolean actual =>
    by_cases hit : actual = flag
    · subst actual
      exact before (accept live) (accept live) (pass rfl)
    · have opposite : actual = !flag := by cases flag <;> cases actual <;> simp_all
      subst actual
      exact before (reject live) (reject live) (closed live eq)
  | _ => exact stuck live live (by cases flag <;> rw [step_live live] <;> rfl)

theorem Tests.learn (simple : admissible true n c = true) (test : Evaluates c 1)
    (closed : Closes e) (know : ∀ {m x}, P m x → fetch m x c = some (.boolean flag) → Q m x) :
    Tests P Q (guardArm c flag e) (guardArm c flag e) := by
  intro d d' s x y a b R live eq pre next
  apply before (beginTest live) (beginTest live)
  apply test.run live eq
  intro t vs active mem hit _
  rw [scalar simple] at hit
  obtain ⟨w,observed,rfl⟩ := Option.map_eq_some_iff.mp hit
  apply check active eq closed
  intro same
  subst w
  exact next active (mem.symm ▸ know pre observed)

/-- A comparison of two aliases need not be defined. Only a Boolean
    result can select an arm. -/
def Predicts (P : Pre) (c : EvmLang.High.Expr) (flag : Bool) : Prop :=
  ∀ {m x actual}, P m x → fetch m x c = some (.boolean actual) → actual = flag

theorem Predicts.ofKnown (known : ∀ {m x}, P m x → fetch m x c = some (.boolean flag)) :
    Predicts P c flag :=
  fun pre hit => Scalar.boolean.inj (Option.some.inj (hit.symm.trans (known pre)))

/-- Evaluate the source guard up to the choice. A failed read stops in
    the term, and a non-Boolean stops at the choice frame. The target
    waits through these silent steps, including the accepted unit. -/
private theorem passGuard (simple : admissible true n c = true) (known : Predicts P c flag)
    (live : s.isDone = false) (pre : P s.memory x)
    (next : Pair d d' R (machine s x a (.values [.unit])) (machine s y b (.eval f))) :
    Pair d d' R (machine s x a (.eval (guardArm c flag e))) (machine s y b (.eval f)) := by
  refine before (beginTest live) ⟨0,.nil _⟩ ?_
  have path := evaluateWith (d := d) true x (passFrame e flag::a) live c simple
  cases hit : readTerm (image s true) x c with
  | none =>
    rw [hit] at path
    obtain ⟨_,stopped,active,bad⟩ := path
    exact before stopped ⟨0,.nil _⟩ (stuck active live bad)
  | some w =>
    rw [hit] at path
    refine before (head := machine s x (passFrame e flag::a) (.values [w])) path ⟨0,.nil _⟩ ?_
    cases w with
    | boolean actual =>
      rw [known pre hit]
      exact before (accept live) ⟨0,.nil _⟩ next
    | _ => exact stuck live live (by cases flag <;> rw [step_live live] <;> rfl)

theorem Tests.accept (simple : admissible true n c = true) (known : Predicts P c flag) :
    Tests P P (guardArm c flag e) (.literal .unit) := by
  intro d d' s x y a b R live _ pre next
  apply passGuard simple known live pre
  exact before ⟨0,.nil _⟩ (now live rfl) (next live pre)

/-- An earlier passing test can exclude the only continuation of
    a later guard. The target may halt on its very first charge.
    Establish progress with the preceding interval, so that no dummy
    statement is needed before that charge. -/
def Rejects (P : Pre) (src dst : EvmLang.High.Expr) : Prop :=
  ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont} {R : Machine → Machine → Prop},
    s.isDone = false → Scope.agree {} x y → P s.memory x →
    Pair d d' R (machine s x a (.eval src)) (machine s y b (.eval dst))

theorem Leads.stop (one : Leads P Q e f u v) (last : Rejects Q u v) :
    Leads P Q e f h c := by
  intro d d' s x y a b R live eq pre _
  apply one live eq pre
  intro t l r left right active same _ valid
  exact last active same valid

theorem Rejects.guard (simple : admissible true n c = true)
    (known : ∀ {m x}, P m x → fetch m x c = some (.boolean (!flag))) (closed : Closes e) :
    Rejects P (.seq (.meter fs (guardArm c flag e)) u) (.meter fs e) := by
  intro d d' s x y a b R live eq pre
  let left := Kont.next u::a
  have step : d.step (machine s x a (.eval (.seq (.meter fs (guardArm c flag e)) u))) =
      some (machine s x left (.eval (.meter fs (guardArm c flag e))),[]) := (step_live live).trans rfl
  apply before (.one step) ⟨0,.nil _⟩
  apply priced live eq
  intro t active same
  have read : readTerm (image t true) x c = some (.boolean (!flag)) :=
    known (same.symm ▸ pre)
  have path := evaluateWith (d := d) true x (passFrame e flag::left) active c simple
  rw [read] at path
  exact before ((beginTest active).then (path.then (reject active))) ⟨0,.nil _⟩ (closed active eq)

open private install from Decompiler.High.Track.RepeatSteps

/-- If the verified check is immediately followed by another binding,
    move its charge list onto the binding. The new program enters that
    binding before paying, while the old one enters after the test. No
    operand is evaluated in advance. -/
theorem Leads.skipBind {ns : List Nat} {gs : List Fee}
    (simple : admissible true n c = true)
    (known : Predicts P c flag)
    (value : Delivers P Q ns (.meter gs h)) :
    Leads P Q (.seq (.meter fs (guardArm c flag e)) (.bind false (ns.map some) (.meter gs h) u))
      (.bind false (ns.map some) (.meter (fs ++ gs) h) v) u v := by
  intro d d' s x y a b R live eq pre next
  apply beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
  apply chargePrefix (fs := fs) (more := gs) live eq
  intro t active unchanged
  have kept : P t.memory x := unchanged.symm ▸ pre
  apply passGuard simple known active kept
  let step := Kont.next (.bind false (ns.map some) (.meter gs h) u)
  have enter : Silent d (machine t x (step::a) (.values [.unit]))
      (machine t x (.bind (ns.map some) u :: a) (.eval (.meter gs h))) :=
    (now active rfl).then (now active rfl)
  apply before enter ⟨0,.nil _⟩
  apply value.run active eq kept
  intro z vs running len valid
  apply before (.one (install running len)) (.one (install running len))
  exact next running (eq.push (ns.zip vs) (fun _ _ => Nat.zero_le _)) (.push _ .base) valid

end Decompiler.High.Track.Repeat
