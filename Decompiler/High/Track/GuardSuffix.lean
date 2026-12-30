import Decompiler.High.Track.ReadTest

/-!
After a field comparison, keep checking subsequent guard pairs under
the resulting lexical scope. The caller may already have entered the
first operand of the resulting sequence. Put its original prices on
the combined test, so the branch itself always takes a silent step.
-/
namespace Decompiler.High.Track.Choice.GuardSuffix
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before stuck)
open private passFrame beginTest accept reject from Decompiler.High.Track.RepeatGuards
open private GuardPair.openTest GuardPair.proceed GuardPair.stop
  GuardPair.advance from Decompiler.High.Track.GuardPair
open private valuesArrive from Decompiler.High.Track.RepeatValues

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {u v e : EvmLang.High.Expr} {R : Machine → Machine → Prop}
  {r : Scope} {p : GuardPair.Plan}

private theorem evaluateTest (live : s.isDone = false) (eq : r.agree x y)
    (ok : admissible true 65536 e = true) (uses : ReadTest.readable r e = true)
    (next : ∀ w, Pair d d' R (machine s x a (.values [w])) (machine s y b (.values [w]))) :
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e)) := by
  have left := evaluateWith (d := d) true x a live e ok
  have right := evaluateWith (d := d') true y b live e ok
  rw [← ReadTest.readSame _ eq uses] at right
  exact valuesArrive left right live (fun w _ => next w)

private structure Valid (r : Scope) (p : GuardPair.Plan) : Prop where
  first : p.first.all (ReadTest.paid r none) = true
  second : p.second.all (ReadTest.paid r none) = true
  left : ReadTest.readable r p.left = true
  right : ReadTest.readable r p.right = true
  exit : ReadTest.Closes r none p.fail

private def condition (p : GuardPair.Plan) :=
  EvmLang.High.Expr.meter p.first (GuardPair.test p.pass p.left (.meter p.second p.right))

private def joined (p : GuardPair.Plan) := guardArm (condition p) p.pass p.fail

private theorem later (ok : Valid r p) (live : s.isDone = false) (eq : r.agree x y)
    (next : ∀ {t : State}, t.isDone = false →
      Pair d d' R (machine t x a (.eval u)) (machine t y b (.eval v))) :
    Pair d d' R (machine s x (.next u::a) (.eval p.secondArm))
      (machine s y (passFrame p.fail p.pass::.next v::b) (.eval (.meter p.second p.right))) := by
  apply (ReadTest.prices (q := r) (name := none) eq ok.second).run live
  intro t active _
  apply before (beginTest active) ⟨0,.nil _⟩
  apply evaluateTest active eq p.test₂ ok.right
  intro w
  cases w with
  | boolean bit =>
    by_cases hit : bit = p.pass
    · subst bit
      exact before ((accept active).then (GuardPair.advance active))
        ((accept active).then (GuardPair.advance active)) (next active)
    · have other : bit = !p.pass := by cases hp : p.pass <;> cases bit <;> simp_all
      subst bit
      exact before (reject active) (reject active) (ok.exit active eq)
  | _ => exact stuck active active (by rw [step_live active]; cases p.pass <;> rfl)

private theorem entered (live : s.isDone = false) :
    d.step (machine s x a (.eval (joined p))) =
      some (machine s x (passFrame p.fail p.pass::a) (.eval (condition p)),[]) := by
  rw [step_live live]
  unfold joined
  cases p.pass <;> rfl

private theorem fragment (ok : Valid r p) (u v : EvmLang.High.Expr) :
    Fragment r r (.seq p.firstArm (.seq p.secondArm u)) (.seq (joined p) v) u v where
  statement := rfl
  runs := by
    intro d d' _ s live x y eq a b pre _
    have core : Pair d d' (Resume r r x y a b u v)
        (machine s x (.next (.seq p.secondArm u)::a) (.eval p.firstArm))
        (machine s y (passFrame p.fail p.pass::.next v::b) (.eval (condition p))) := by
      apply (ReadTest.prices (q := r) (name := none) eq ok.first).run live
      intro t active _
      apply before (beginTest active) (GuardPair.openTest active)
      apply evaluateTest active eq p.test₁ ok.left
      intro w
      cases w with
      | boolean bit =>
        by_cases hit : bit = p.pass
        · subst bit
          apply before ((accept active).then (GuardPair.advance active)) (GuardPair.proceed active)
          apply before (.one ((step_live active).trans rfl)) ⟨0,.nil _⟩
          apply later ok active eq
          intro z ready
          exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,ready,ready,.success (.nextExpr (.same r))⟩
        · have other : bit = !p.pass := by cases hv : p.pass <;> cases bit <;> simp_all
          subst bit
          exact before (reject active) ((GuardPair.stop active).then (reject active))
            (ok.exit active eq)
      | _ => exact stuck active active (by rw [step_live active]; cases p.pass <;> rfl)
    cases pre with
    | false =>
      apply Outline.beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
      exact before ⟨0,.nil _⟩ (.one (entered live)) core
    | true => exact Outline.beginBoth ((step_live live).trans rfl) (entered live) core

structure Pick (r : Scope) (a b : EvmLang.High.Expr) where
  first : List Fee
  second : List Fee
  term : EvmLang.High.Expr
  valid : ∀ {u v}, Code r u v → Code r (.seq a (.seq b u)) (.seq term v)

def pick? (r : Scope) (a b : EvmLang.High.Expr) : Option (Pick r a b) := do
  let ⟨p,first,second⟩ ← GuardPair.pick? a b
  if ok : p.first.all (ReadTest.paid r none) = true ∧ p.second.all (ReadTest.paid r none) = true ∧
      ReadTest.readable r p.left = true ∧ ReadTest.readable r p.right = true then
    let exit ← ReadTest.closes? r none p.fail
    return ⟨p.first,p.second,joined p,by
      intro u v code
      rw [first,second]
      have safe : Valid r p := ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,exit.down⟩
      exact .extract (fragment safe u v) code⟩
  else none

end Decompiler.High.Track.Choice.GuardSuffix
