import Decompiler.High.Track.ConditionTest

/-!
Two consecutive tests with the same closed failure arm. Retain both
ordered price lists. The second test pays only after the first passed.
-/
namespace Decompiler.High.Track.Choice.GuardPair
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before stuck)
open private passFrame beginTest accept reject check from Decompiler.High.Track.RepeatGuards

structure Plan where
  first : List Fee
  second : List Fee
  left : Expr
  right : Expr
  pass : Bool
  fail : Expr
  test₁ : admissible true 65536 left = true
  test₂ : admissible true 65536 right = true
  closed : Repeat.Closes fail

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {e f u v : Expr} {flag : Bool} {R : Machine → Machine → Prop}

def test (flag : Bool) (e f : Expr) :=
  if flag then Expr.andThen e f else Expr.orElse e f

private def saved (flag : Bool) (f : Expr) : Kont :=
  if flag then .choose f (.literal (.boolean false)) else .choose (.literal (.boolean true)) f

private theorem openTest (live : s.isDone = false) :
    Silent d (machine s x a (.eval (test flag e f)))
      (machine s x (saved flag f::a) (.eval e)) := by
  apply Silent.one
  rw [step_live live]
  cases flag <;> rfl

private theorem proceed (live : s.isDone = false) :
    Silent d (machine s x (saved flag f::a) (.values [.boolean flag]))
      (machine s x a (.eval f)) := by
  apply Silent.one
  rw [step_live live]
  cases flag <;> rfl

private theorem stop (live : s.isDone = false) :
    Silent d (machine s x (saved flag f::a) (.values [.boolean (!flag)]))
      (machine s x a (.values [.boolean (!flag)])) := by
  have take : d.step (machine s x (saved flag f::a) (.values [.boolean (!flag)])) =
      some (machine s x a (.eval (.literal (.boolean (!flag)))),[]) := by
    rw [step_live live]
    cases flag <;> rfl
  exact (Silent.one take).then (.one ((step_live live).trans rfl))

private theorem advance (live : s.isDone = false) :
    Silent d (machine s x (.next u::a) (.values [.unit])) (machine s x a (.eval u)) :=
  .one ((step_live live).trans rfl)

namespace Plan
variable (p : Plan)

def firstArm : Expr := .meter p.first (guardArm p.left p.pass p.fail)
def secondArm : Expr := .meter p.second (guardArm p.right p.pass p.fail)
def joined : Expr :=
  .meter p.first (guardArm (test p.pass p.left (.meter p.second p.right)) p.pass p.fail)

private theorem later (live : s.isDone = false) (eq : Scope.agree {} x y)
    (next : ∀ {t : State}, t.isDone = false →
      Pair d d' R (machine t x a (.eval u)) (machine t y b (.eval v))) :
    Pair d d' R (machine s x (.next u::a) (.eval p.secondArm))
      (machine s y (passFrame p.fail p.pass::.next v::b) (.eval (.meter p.second p.right))) := by
  apply Repeat.priced live eq
  intro t active _
  apply before (beginTest active) ⟨0,.nil _⟩
  apply Choice.scalar p.test₂ active (fun i _ => Condition.locals eq i)
  intro w _
  apply check active eq p.closed
  intro _
  exact before (advance active) (advance active) (next active)

theorem fragment (u v : Expr) :
    Fragment {} {} (.seq p.firstArm (.seq p.secondArm u)) (.seq p.joined v) u v where
  statement := rfl
  runs := by
    intro d d' _ s live x y eq a b pre bound
    cases pre with
    | true => exact False.elim (Nat.not_lt_zero _ (bound rfl))
    | false =>
      apply Outline.beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
      apply Repeat.priced live eq
      intro t active _
      apply before (beginTest active) ((beginTest active).then (openTest active))
      apply Choice.scalar p.test₁ active (fun i _ => Condition.locals eq i)
      intro w _
      cases w with
      | boolean bit =>
        by_cases hit : bit = p.pass
        · subst bit
          apply before ((accept active).then (advance active)) (proceed active)
          apply before (.one ((step_live active).trans rfl)) ⟨0,.nil _⟩
          apply p.later active eq
          intro z ready
          exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,ready,ready,.success (.nextExpr (.same {}))⟩
        · have other : bit = !p.pass := by cases hv : p.pass <;> cases bit <;> simp_all
          subst bit
          exact before (reject active) ((stop active).then (reject active)) (p.closed active eq)
      | _ => exact stuck active active (by rw [step_live active]; cases p.pass <;> rfl)
end Plan

private def shortExit : Expr → Bool
  | .meter _ (.apply "revert" [] [.literal (.bytes [])])
  | .meter _ (.apply "invalid" [] []) | .apply "invalid" [] [] => true
  | _ => false

/-- The filtering step does not compare subtrees, nor does it visit
    the continuation. Only the checked pass can merge a pair. -/
def possible : Expr → Expr → Bool
  | .meter _ (.branch _ (.literal .unit) e), .meter _ (.branch _ (.literal .unit) f)
  | .meter _ (.branch _ e (.literal .unit)), .meter _ (.branch _ f (.literal .unit)) =>
    shortExit e && shortExit f
  | _,_ => false

structure Pick (a b : Expr) where
  plan : Plan
  earlier : a = plan.firstArm
  later : b = plan.secondArm

private def same (first second : List Fee) (c t : Expr) (pass : Bool) (fail exit : Expr) :
    Option (Pick (.meter first (guardArm c pass fail)) (.meter second (guardArm t pass exit))) := do
  guard (shortExit fail && shortExit exit)
  if ok : fail = exit ∧ admissible true 65536 c = true ∧ admissible true 65536 t = true then
    let close ← Repeat.closes? Repeat.recognize Repeat.priced fail
    let p : Plan := ⟨first,second,c,t,pass,fail,ok.2.1,ok.2.2,close.down⟩
    return ⟨p,rfl,by rw [← ok.1]; rfl⟩
  else none

def pick? : (a b : Expr) → Option (Pick a b)
  | .meter first (.branch c (.literal .unit) e), .meter second (.branch t (.literal .unit) f) =>
    same first second c t true e f
  | .meter first (.branch c e (.literal .unit)), .meter second (.branch t f (.literal .unit)) =>
    same first second c t false e f
  | _,_ => none

end Decompiler.High.Track.Choice.GuardPair
