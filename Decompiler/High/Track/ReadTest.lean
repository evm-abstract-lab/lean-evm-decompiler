import Decompiler.High.Track.ConditionJoin
import Decompiler.High.Track.GuardPair
import Decompiler.High.Track.RepeatField

/-!
An environment field compared with a literal can be consumed by the
first test of a conjunction or disjunction. The field is still evaluated first. Put
the exact intervening prices on the literal argument, before comparison.
The continuation is available only when the field equals the literal.
-/
namespace Decompiler.High.Track.Choice.ReadTest
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before stuck)
open private isField field_ok from Decompiler.High.Track.RepeatField
open private passFrame beginTest accept reject from Decompiler.High.Track.RepeatGuards
open private GuardPair.saved GuardPair.openTest
  GuardPair.proceed GuardPair.stop
  GuardPair.advance from Decompiler.High.Track.GuardPair

structure Plan where
  id : Nat
  field : EvmLang.High.Expr
  first : List Fee
  pass : Bool
  reverse : Bool
  value : UInt256
  second : List Fee
  right : EvmLang.High.Expr
  fail : EvmLang.High.Expr
  supported : isField field = true
  free : first.all (independent id) = true
  free₂ : second.all (independent id) = true
  scalar : admissible true id right = true
  closed : Closed id fail

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {u v e f : EvmLang.High.Expr} {w k : UInt256} {n : Nat} {R : Machine → Machine → Prop}

variable {pass : Bool}

private def operator (pass : Bool) : String := if pass then "==" else "!="

private def comparison (pass : Bool) (e f : EvmLang.High.Expr) : EvmLang.High.Expr := .apply (operator pass) [] [e,f]
private def original (pass reverse : Bool) (n : Nat) (k : UInt256) :=
  if reverse then comparison pass (.literal (.uint k)) (.var n)
  else comparison pass (.var n) (.literal (.uint k))

private def lhs (pass : Bool) (f : EvmLang.High.Expr) : Kont := .collect (.prim (operator pass) []) [] [f]
private def rhs (pass : Bool) (w : UInt256) : Kont := .collect (.prim (operator pass) []) [.uint w] []
private def bit (pass : Bool) (w k : UInt256) : Bool :=
  if pass then w == k else !(w == k)

private def observed (pass : Bool) (w k : UInt256) := Control.values [.boolean (bit pass w k)]

private theorem beginComparison (live : s.isDone = false) :
    Silent d (machine s x a (.eval (comparison pass e f))) (machine s x (lhs pass f::a) (.eval e)) := by
  let first := Control.args (.prim (operator pass) []) [] [e,f]
  refine (Silent.one (b := machine s x a first) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

private theorem nextArg (live : s.isDone = false) :
    Silent d (machine s x (lhs pass f::a) (.values [.uint w])) (machine s x (rhs pass w::a) (.eval f)) := by
  let next := Control.args (.prim (operator pass) []) [.uint w] [f]
  refine (Silent.one (b := machine s x a next) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

private theorem compare (live : s.isDone = false) :
    Silent d (machine s x (rhs pass w::a) (.eval (.literal (.uint k))))
      (machine s x a (observed pass w k)) := by
  let last := Control.args (.prim (operator pass) []) [.uint k,.uint w] []
  refine (Silent.one (b := machine s x (rhs pass w::a) (.values [.uint k])) ?_).then
    ((Silent.one (b := machine s x a last) ?_).then (.one ?_))
  all_goals rw [step_live live]; cases pass <;> rfl

private theorem variableTest (reverse : Bool) (live : s.isDone = false) :
    Silent d (machine s ((n,.uint w)::x) a (.eval (original pass reverse n k)))
      (machine s ((n,.uint w)::x) a (observed pass w k)) := by
  have read : compute ((n,.uint w)::x) (original pass reverse n k) = some (.boolean (bit pass w k)) := by
    cases pass <;> cases reverse <;>
      simp only [original,comparison,operator,ite_true,Bool.false_eq_true,ite_false,
        compute,readTerm,readTerms,List.lookup,beq_self_eq_true,bit]
    · rfl
    · rw [BEq.comm (a := w) (b := k)]; rfl
    · rfl
    · rw [BEq.comm (a := w) (b := k)]; rfl
  have simpleTest : simple (n+1) (original pass reverse n k) = true := by
    cases pass <;> cases reverse <;> simp [original,comparison,operator,simple,admissible,admissibleList,
      show unaryOutput "==" [] = true from rfl,show unaryOutput "!=" [] = true from rfl]
  have run := evaluate (d := d) ((n,.uint w)::x) a live _ simpleTest
  rw [read] at run
  exact run

private theorem install (live : s.isDone = false) :
    Silent d (machine s x (.bind [some n] (.seq e u)::a) (.values [.uint w]))
      (machine s ((n,.uint w)::x) (.next u::.pop 1::a) (.eval e)) := by
  refine (Silent.one (b := machine s ((n,.uint w)::x) (.pop 1::a) (.eval (.seq e u))) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

private def known (n : Nat) (k : UInt256) := ({} : Scope).define n (.literal (.uint k))

private theorem ext (n : Nat) (k : UInt256) :
    Extension {} (known n k) [(n,.uint k)] [] where
  table := rfl
  grows := Nat.zero_le _
  left := by
    intro i h
    simp at h
    exact h ▸ Nat.lt_succ_self n
  right := by simp
  nonempty := by simp
  agrees := by
    intro old new eq
    exact eq.define (Nat.zero_le n) rfl rfl

private theorem apart (eq : Scope.agree {} x y) : Apart n ((n,.uint w)::x) y := by
  intro i ne
  simp [List.lookup,beq_eq_false_iff_ne.mpr ne,Condition.locals eq i]

namespace Plan
variable (p : Plan)

private def rest := EvmLang.High.Expr.meter p.second p.right
private def check (l r : EvmLang.High.Expr) :=
  guardArm (GuardPair.test p.pass (comparison p.pass l r) p.rest) p.pass p.fail
def earlier := EvmLang.High.Expr.meter p.first
  (guardArm (original p.pass p.reverse p.id p.value) p.pass p.fail)
def laterGuard := EvmLang.High.Expr.meter p.second (guardArm p.right p.pass p.fail)
def later := p.check p.field (.meter p.first (.literal (.uint p.value)))
def scope := known p.id p.value

private def branch (a : List Kont) := passFrame p.fail p.pass :: a
private def wait (a : List Kont) := GuardPair.saved p.pass p.rest :: p.branch a

private theorem enter (live : s.isDone = false) :
    Silent d (machine s x a (.eval (p.check e f)))
      (machine s x (p.wait a) (.eval (comparison p.pass e f))) :=
  (beginTest live).then (GuardPair.openTest live)

private theorem finish (live : s.isDone = false) (eq : Scope.agree {} x y) :
    Pair d d' (Resume {} p.scope x y a b u v)
      (machine s ((p.id,.uint p.value)::x) (.next u::.pop 1::a) (.eval p.laterGuard))
      (machine s y (p.branch (.next v::b)) (.eval p.rest)) := by
  have same : Apart p.id ((p.id,.uint p.value)::x) y := apart eq
  apply (Prices.keep same p.free₂).run live
  intro t active _
  apply before (beginTest active) ⟨0,.nil _⟩
  apply Choice.scalar p.scalar active same.below
  intro val _
  cases val with
  | boolean bit =>
    by_cases hit : bit = p.pass
    · subst bit
      apply before ((accept active).then (GuardPair.advance active))
        ((accept active).then (GuardPair.advance active))
      exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,active,active,.success (.nextExpr (.frame (ext _ _)))⟩
    · have other : bit = !p.pass := by cases hp : p.pass <;> cases bit <;> simp_all
      subst bit
      exact before (reject active) (reject active) (p.closed active same)
  | _ => exact stuck active active (by rw [step_live active]; cases p.pass <;> rfl)

private theorem result (live : s.isDone = false) (eq : Scope.agree {} x y) :
    Pair d d' (Resume {} p.scope x y a b u v)
      (machine s ((p.id,.uint w)::x) (p.branch (.next (.seq p.laterGuard u)::.pop 1::a))
        (observed p.pass w p.value))
      (machine s y (p.wait (.next v::b)) (observed p.pass w p.value)) := by
  by_cases hit : w == p.value
  · have same := eq_of_beq hit
    subst w
    have passed : bit p.pass p.value p.value = p.pass := by cases p.pass <;> simp [bit]
    simp only [observed,passed]
    apply before ((accept live).then
      (GuardPair.advance live))
      (GuardPair.proceed (flag := p.pass) live)
    exact before (.one ((step_live live).trans rfl)) ⟨0,.nil _⟩ (p.finish live eq)
  · have miss : (w == p.value) = false := Bool.eq_false_iff.mpr hit
    have failed : bit p.pass w p.value = !p.pass := by cases p.pass <;> simp [bit,miss]
    simp only [observed,failed]
    exact before (reject (flag := p.pass) live)
      ((GuardPair.stop (flag := p.pass) live).then (reject (flag := p.pass) live))
      (p.closed live (apart eq))

theorem fragment (u v : EvmLang.High.Expr) : Fragment {} p.scope
    (.bind false [some p.id] p.field (.seq p.earlier (.seq p.laterGuard u))) (.seq p.later v) u v where
  statement := rfl
  runs := by
    intro d d' _ s live x y eq a b pre bound
    cases pre with
    | true => exact False.elim (Nat.not_lt_zero _ (bound rfl))
    | false =>
      apply Outline.beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
      apply before ⟨0,.nil _⟩ ((p.enter live).then (beginComparison live))
      apply field_ok p.supported live eq
      intro t w active _
      apply before (install active) (nextArg active)
      apply (Prices.keep (apart eq) p.free).run active
      intro z ready _
      exact before ((beginTest ready).then (variableTest p.reverse ready)) (compare ready) (p.result ready eq)
end Plan

open private Condition.keep from Decompiler.High.Track.ConditionJoin

open private GuardPair.shortExit from Decompiler.High.Track.GuardPair

structure Result (e : EvmLang.High.Expr) where
  term : EvmLang.High.Expr
  first : List Fee
  second : List Fee
  reverse : Bool
  valid : Code {} e term

private structure Test (pass : Bool) (n : Nat) (e : EvmLang.High.Expr) where
  reverse : Bool
  value : UInt256
  exact : e = original pass reverse n value

private def test? (pass : Bool) (n : Nat) : (e : EvmLang.High.Expr) → Option (Test pass n e)
  | .apply op [] [.var i,.literal (.uint k)] =>
    if ok : i = n ∧ op = operator pass then some ⟨false,k,by rw [ok.1,ok.2]; rfl⟩ else none
  | .apply op [] [.literal (.uint k),.var i] =>
    if ok : i = n ∧ op = operator pass then some ⟨true,k,by rw [ok.1,ok.2]; rfl⟩ else none
  | _ => none

private def select? (pass : Bool) (n : Nat) (field : EvmLang.High.Expr) (fs gs : List Fee)
    (c right fail exit u : EvmLang.High.Expr) :
    Option (Result (.bind false [some n] field (.seq (.meter fs (guardArm c pass fail))
      (.seq (.meter gs (guardArm right pass exit)) u)))) := do
  guard (GuardPair.shortExit fail)
  let ⟨rev,k,start⟩ ← test? pass n c
  if ok : fail = exit ∧ isField field = true ∧
      fs.all (independent n) = true ∧ gs.all (independent n) = true ∧
      admissible true n right = true then
    let close ← closed? n 32 fail
    let p : Plan := ⟨n,field,fs,pass,rev,k,gs,right,fail,ok.2.1,ok.2.2.1,
      ok.2.2.2.1,ok.2.2.2.2,close.down⟩
    let more ← Condition.keep p.scope rfl u
    return ⟨.seq p.later u,fs,gs,rev,by
      rw [start,← ok.1]
      exact .extract (p.fragment _ _) more.down⟩
  else none

/-- Either polarity can establish equality on the path to the next test.
    All intervening charges must be independent of the removed name. -/
def candidate? : (e : EvmLang.High.Expr) → Option (Result e)
  | .bind false [some n] field (.seq (.meter fs (.branch c (.literal .unit) fail))
      (.seq (.meter gs (.branch right (.literal .unit) exit)) u)) =>
    select? true n field fs gs c right fail exit u
  | .bind false [some n] field (.seq (.meter fs (.branch c fail (.literal .unit)))
      (.seq (.meter gs (.branch right exit (.literal .unit))) u)) =>
    select? false n field fs gs c right fail exit u
  | _ => none

end Decompiler.High.Track.Choice.ReadTest
