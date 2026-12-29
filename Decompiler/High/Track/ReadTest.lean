import Decompiler.High.Track.ConditionJoin
import Decompiler.High.Track.GuardPair
import Decompiler.High.Track.RepeatField

/-!
If the first comparison succeeds precisely on equality with a pure
operand, the continuation can use that equality to hide the field.
The read remains first and all intervening prices stay before the other
operand. A second test pays only on the successful path.
-/
namespace Decompiler.High.Track.Choice.ReadTest
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before stuck)
open private getter readNames from Decompiler.High.Track.RepeatField
open private passFrame beginTest accept reject from Decompiler.High.Track.RepeatGuards
open private GuardPair.saved GuardPair.openTest GuardPair.shortExit
  GuardPair.proceed GuardPair.stop GuardPair.advance from Decompiler.High.Track.GuardPair
open private Repeat.valuesArrive from Decompiler.High.Track.RepeatValues
open private Repeat.terminal Repeat.revertArgs Repeat.startApply from Decompiler.High.Track.RepeatExits
open private Simplify.Arrives.before Simplify.Arrives.chain Simplify.calculate from Decompiler.High.Simplify.Terms

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {u v e f : EvmLang.High.Expr} {w k : UInt256} {n : Nat} {R : Machine → Machine → Prop}
  {pass reverse : Bool} {q : Scope} {fees : List Fee}

/-- A guard can run directly in the current scope or under a fresh
    source-only binding. In the second case no fee may read either
    the fresh name or a name concealed by an earlier transformation. -/
def Agree (q : Scope) (name : Option Nat) (x y : Locals) : Prop :=
  match name with
  | none => q.agree x y
  | some i => ∃ m, (Scope.hide i).agree x m ∧ q.agree m y

private theorem pushed (eq : q.agree x y) :
    Agree q (some n) ((n,.uint w)::x) y := by
  refine ⟨x,?_,eq⟩
  intro i
  by_cases h : i = n
  · subst i; simp [Scope.hide,Scope.visible,Scope.tracks]
  · simp [Scope.hide,Scope.visible,Scope.tracks,List.lookup,Ne.symm h,beq_eq_false_iff_ne.mpr h]

def paid (q : Scope) (name : Option Nat) (f : Fee) : Bool :=
  q.keepFee f && name.all (fun i => (Scope.hide i).keepFee f)

theorem prices {name : Option Nat} (eq : Agree q name x y) (ok : fees.all (paid q name) = true) :
    Prices x y fees fees := by
  induction fees with
  | nil => exact .nil
  | cons f _ ih =>
    obtain ⟨first,rest⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨outer,inner⟩ := (Bool.and_eq_true _ _).mp first
    refine .step (fun s => ?_) (ih rest)
    cases name with
    | none => exact Scope.agree.fee eq s outer
    | some i =>
      obtain ⟨m,a,b⟩ := eq
      exact (a.fee s inner).trans (b.fee s outer)

private def field (q : Scope) : EvmLang.High.Expr → Bool
  | .meter fs body => fs.all (paid q none) && field q body
  | .apply name [] [] => readNames.contains name
  | _ => false
termination_by structural e => e

private theorem fieldRun {s : State} {e : EvmLang.High.Expr} (ok : field q e = true) (live : s.isDone = false) (eq : q.agree x y)
    (next : ∀ {t : State} {w : UInt256}, t.isDone = false →
      Pair d d' R (machine t x a (.values [.uint w])) (machine t y b (.values [.uint w]))) :
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e)) := by
  cases e <;> try contradiction
  case meter fs body =>
    obtain ⟨paid,rest⟩ := (Bool.and_eq_true _ _).mp ok
    apply (prices (q := q) (name := none) eq paid).run live
    intro t active _
    exact fieldRun (e := body) rest active eq next
  case apply name fields args =>
    cases fields <;> try contradiction
    cases args <;> try contradiction
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp ok)
    exact getter r live (fun active _ => next active)
termination_by structural e

def Closes (q : Scope) (n : Option Nat) (e : EvmLang.High.Expr) : Prop :=
  ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {R : Machine → Machine → Prop}, s.isDone = false → Agree q n x y →
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e))

def closes? (q : Scope) (n : Option Nat) : (e : EvmLang.High.Expr) → Option (PLift (Closes q n e))
  | .apply "invalid" [] [] => some ⟨by
    intro d d' s x y a b R live _
    apply Repeat.startApply live
    exact Repeat.terminal (t := {s with halt := .Exception .InvalidInstruction}) live (.inr rfl) rfl rfl⟩
  | .apply "revert" [] [.literal (.bytes [])] => some ⟨by
    intro d d' s x y a b R live _
    apply Repeat.startApply live
    let frame := Kont.collect (.prim "revert" []) [] []
    have go (doc env ks) : Silent doc
        (machine s env ks (.args (.prim "revert" []) [] [.literal (.bytes [])]))
        (machine s env ks (.args (.prim "revert" []) [.bytes []] [])) := by
      refine (Silent.one (b := machine s env (frame::ks) (.eval (.literal (.bytes [])))) ?_).then
        ((Silent.one (b := machine s env (frame::ks) (.values [.bytes []])) ?_).then (.one ?_))
      all_goals rw [step_live live]; rfl
    exact before (go d _ _) (go d' _ _) (Repeat.revertArgs live _)⟩
  | .meter fs body => do
    if allowed : fs.all (paid q n) then
      let rest ← closes? q n body
      return ⟨by
        intro d d' s x y a b R live eq
        exact (prices eq allowed).run live (fun active _ => rest.down active eq)⟩
    else none
  | _ => none
termination_by structural e => e

mutual
def readable (q : Scope) : EvmLang.High.Expr → Bool
  | .var i => q.retains i
  | .apply _ _ args => readableArgs q args
  | _ => true
termination_by structural e => e
def readableArgs (q : Scope) : List EvmLang.High.Expr → Bool
  | [] => true
  | a::as => readable q a && readableArgs q as
termination_by structural es => es
end

mutual
theorem readSame {e : EvmLang.High.Expr} (im : Option Scalar) (eq : q.agree x y) (ok : readable q e = true) :
    readTerm im x e = readTerm im y e := by
  cases e <;> try rfl
  case var i => exact eq.present ok
  case apply _ _ es => rw [readTerm,readTerm,readArgsSame (es := es) im eq ok]
termination_by structural e
theorem readArgsSame {es : List EvmLang.High.Expr} (im : Option Scalar)
    (eq : q.agree x y) (ok : readableArgs q es = true) :
    readTerms im x es = readTerms im y es := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp ok
    rw [readTerms,readTerms,readSame (e := e) im eq head,readArgsSame (es := es) im eq rest]
termination_by structural es
end

private def operator (pass : Bool) : String := if pass then "==" else "!="

private def comparison (pass : Bool) (e f : EvmLang.High.Expr) : EvmLang.High.Expr :=
  .apply (operator pass) [] [e,f]

private def original (pass reverse : Bool) (n : Nat) (e : EvmLang.High.Expr) :=
  if reverse then comparison pass e (.var n) else comparison pass (.var n) e

private def result (pass : Bool) (w : UInt256) (v : Option Scalar) :=
  v.bind (fun k => oneValue (operator pass) [] [.uint w,k])

/-- Numeric equality admits either numeric scalar representation.
    Use a pure word operation to represent the unsigned field uniformly
    in the proof scope. This expression is never emitted. -/
private def word (e : EvmLang.High.Expr) :=
  EvmLang.High.Expr.apply "+" [] [e,.literal (.uint 0)]

private theorem wordPure (ok : simple n e = true) : simple n (word e) = true := by
  simp [word,simple,admissible,admissibleList,show unaryOutput "+" [] = true from rfl,ok]

private theorem accepted (ok : result pass w (compute y e) = some (.boolean pass)) :
    compute y (word e) = some (.uint w) := by
  simp only [word,compute,readTerm,readTerms]
  unfold compute at ok
  cases h : readTerm none y e with
  | none => rw [h] at ok; contradiction
  | some v =>
    rw [h] at ok
    cases v <;> try (cases pass <;> contradiction)
    all_goals
      rename_i k
      have hit : (w == k) = true := by
        cases pass
        · change some (Scalar.boolean (!(w == k))) = some (.boolean false) at ok
          simpa using ok
        · change some (Scalar.boolean (w == k)) = some (.boolean true) at ok
          simpa using ok
      rw [← eq_of_beq hit]
      change some (Scalar.uint (UInt256.add w 0)) = _
      rw [MemoryPresentation.ErrorFrame.add_zero]

private theorem symmetric (w : UInt256) (v : Scalar) (pass : Bool) :
    oneValue (operator pass) [] [v,.uint w] = oneValue (operator pass) [] [.uint w,v] := by
  cases v <;> cases pass <;> try rfl
  all_goals rename_i k
  all_goals first
  | change some (Scalar.boolean (!(k == w))) = some (Scalar.boolean (!(w == k)))
    rw [BEq.comm]
  | change some (Scalar.boolean (k == w)) = some (Scalar.boolean (w == k))
    rw [BEq.comm]

private theorem originalResult (eq : q.agree x y) (ok : simple n e = true) (uses : readable q e = true) :
    compute ((n,.uint w)::x) (original pass reverse n e) = result pass w (compute y e) := by
  have same : compute ((n,.uint w)::x) e = compute y e := by
    refine (compute_congr (other := x) ?_ e ok).trans (readSame none eq uses)
    intro i h
    simp [List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h)]
  cases reverse <;> simp only [original,comparison,result,ite_true,Bool.false_eq_true,ite_false,
    compute,readTerm,readTerms,List.lookup,beq_self_eq_true,same] <;> cases readTerm none y e <;> try rfl
  exact symmetric _ _ _

private def lhs (pass : Bool) (f : EvmLang.High.Expr) : Kont := .collect (.prim (operator pass) []) [] [f]
private def rhs (pass : Bool) (w : UInt256) : Kont := .collect (.prim (operator pass) []) [.uint w] []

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

private theorem install (live : s.isDone = false) :
    Silent d (machine s x (.bind [some n] (.seq e u)::a) (.values [.uint w]))
      (machine s ((n,.uint w)::x) (.next u::.pop 1::a) (.eval e)) := by
  refine (Silent.one (b := machine s ((n,.uint w)::x) (.pop 1::a) (.eval (.seq e u))) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

private theorem runTest (live : s.isDone = false) (eq : q.agree x y)
    (full : simple (n+1) (original pass reverse n e) = true)
    (pure : simple n e = true) (uses : readable q e = true)
    (next : ∀ v, result pass w (compute y e) = some v →
      Pair d d' R (machine s ((n,.uint w)::x) a (.values [v])) (machine s y b (.values [v]))) :
    Pair d d' R (machine s ((n,.uint w)::x) a (.eval (original pass reverse n e)))
      (machine s y (rhs pass w::b) (.eval e)) := by
  have run := evaluate (d := d) ((n,.uint w)::x) a live _ full
  rw [originalResult eq pure uses] at run
  refine Repeat.valuesArrive run ?_ live next
  apply Simplify.Arrives.chain (evaluate y (rhs pass w::b) live e pure)
  · intro v read
    rw [read]
    have step : d'.step (machine s y (rhs pass w::b) (.values [v])) =
        some (machine s y b (.args (.prim (operator pass) []) [v,.uint w] []),[]) := by
      rw [step_live live]; rfl
    have valid : unaryOutput (operator pass) [] = true := by cases pass <;> rfl
    exact Simplify.Arrives.before step (Simplify.calculate live valid [.uint w,v])
  · intro miss
    rw [miss]; rfl

structure Plan (q : Scope) where
  id : Nat
  field : EvmLang.High.Expr
  first : List Fee
  pass : Bool
  reverse : Bool
  value : EvmLang.High.Expr
  second : List Fee
  right : EvmLang.High.Expr
  fail : EvmLang.High.Expr
  safe : q.limit ≤ id
  supported : ReadTest.field q field = true
  free : first.all (paid q (some id)) = true
  free₂ : second.all (paid q (some id)) = true
  full : simple (id+1) (original pass reverse id value) = true
  pure : simple id value = true
  reads : readable q value = true
  scalar : admissible true id right = true
  available : readable q right = true
  closed : Closes q (some id) fail

namespace Plan
variable (p : Plan q)

private def rest := EvmLang.High.Expr.meter p.second p.right
private def check (l r : EvmLang.High.Expr) :=
  guardArm (GuardPair.test p.pass (comparison p.pass l r) p.rest) p.pass p.fail
def earlier := EvmLang.High.Expr.meter p.first
  (guardArm (original p.pass p.reverse p.id p.value) p.pass p.fail)
def laterGuard := EvmLang.High.Expr.meter p.second (guardArm p.right p.pass p.fail)
def later := p.check p.field (.meter p.first p.value)
def scope := q.define p.id (word p.value)

private def branch (a : List Kont) := passFrame p.fail p.pass :: a
private def wait (a : List Kont) := GuardPair.saved p.pass p.rest :: p.branch a

private theorem openBranch (live : s.isDone = false) :
    d.step (machine s x a (.eval p.later)) =
      some (machine s x (p.branch a) (.eval (GuardPair.test p.pass
        (comparison p.pass p.field (.meter p.first p.value)) p.rest)),[]) := by
  rw [step_live live]
  unfold later check branch
  cases p.pass <;> rfl

private theorem finish (live : s.isDone = false) (eq : q.agree x y)
    (same : compute y (word p.value) = some (.uint w)) :
    Pair d d' (Resume q p.scope x y a b u v)
      (machine s ((p.id,.uint w)::x) (.next u::.pop 1::a) (.eval p.laterGuard))
      (machine s y (p.branch (.next v::b)) (.eval p.rest)) := by
  apply (prices (pushed eq) p.free₂).run live
  intro t active _
  apply before (beginTest active) ⟨0,.nil _⟩
  have l := evaluateWith (d := d) true ((p.id,.uint w)::x) (p.branch (.next u::.pop 1::a)) active _ p.scalar
  have r := evaluateWith (d := d') true y (p.branch (.next v::b)) active _ p.scalar
  have agree : Apart p.id ((p.id,.uint w)::x) x := by
    intro i ne
    simp [List.lookup,beq_eq_false_iff_ne.mpr ne]
  rw [read_eq _ agree.below p.right p.scalar,readSame _ eq p.available] at l
  apply Repeat.valuesArrive l r active
  intro val _
  cases val with
  | boolean bit =>
    by_cases hit : bit = p.pass
    · subst bit
      apply before ((accept active).then (GuardPair.advance active))
        ((accept active).then (GuardPair.advance active))
      exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,active,active,
        .success (.defined rfl p.safe (wordPure p.pure) same)⟩
    · have other : bit = !p.pass := by cases hp : p.pass <;> cases bit <;> simp_all
      subst bit
      exact before (reject active) (reject active) (p.closed active (pushed eq))
  | _ => exact stuck active active (by rw [step_live active]; unfold branch; cases p.pass <;> rfl)

theorem fragment (u v : EvmLang.High.Expr) : Fragment q p.scope
    (.bind false [some p.id] p.field (.seq p.earlier (.seq p.laterGuard u))) (.seq p.later v) u v where
  statement := rfl
  runs := by
    intro d d' _ s live x y eq a b pre _
    have start := p.openBranch (d := d') (x := y) (a := .next v::b) live
    have core : Pair d d' (Resume q p.scope x y a b u v)
        (machine s x (.bind [some p.id] (.seq p.earlier (.seq p.laterGuard u))::a) (.eval p.field))
        (machine s y (p.branch (.next v::b)) (.eval (GuardPair.test p.pass
          (comparison p.pass p.field (.meter p.first p.value)) p.rest))) := by
      apply before ⟨0,.nil _⟩ ((GuardPair.openTest live).then (beginComparison live))
      apply fieldRun p.supported live eq
      intro t w active
      apply before (install active) (nextArg active)
      apply (prices (pushed eq) p.free).run active
      intro z ready _
      apply before (beginTest ready) ⟨0,.nil _⟩
      apply runTest ready eq p.full p.pure p.reads
      intro val resultEq
      cases val with
      | boolean bit =>
        by_cases hit : bit = p.pass
        · subst bit
          apply before ((accept ready).then (GuardPair.advance ready)) (GuardPair.proceed ready)
          exact before (.one ((step_live ready).trans rfl)) ⟨0,.nil _⟩ (p.finish ready eq (accepted resultEq))
        · have other : bit = !p.pass := by cases hp : p.pass <;> cases bit <;> simp_all
          subst bit
          exact before (reject ready) ((GuardPair.stop ready).then (reject ready)) (p.closed ready (pushed eq))
      | _ => exact stuck ready ready (by rw [step_live ready]; cases p.pass <;> rfl)
    cases pre with
    | false =>
      apply Outline.beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
      exact before ⟨0,.nil _⟩ (.one start) core
    | true => exact Outline.beginBoth ((step_live live).trans rfl) start core
end Plan

structure Prefix (q : Scope) (n : Nat) (value a b : EvmLang.High.Expr) where
  plan : Plan q
  valid : ∀ u v, Fragment q plan.scope (.bind false [some n] value (.seq a (.seq b u)))
    (.seq plan.later v) u v

private structure Test (pass : Bool) (n : Nat) (e : EvmLang.High.Expr) where
  reverse : Bool
  value : EvmLang.High.Expr
  exact : e = original pass reverse n value

private def test? (pass : Bool) (n : Nat) : (e : EvmLang.High.Expr) → Option (Test pass n e)
  | .apply op [] [l,r] =>
    if left : l = .var n ∧ op = operator pass then some ⟨false,r,by rw [left.1,left.2]; rfl⟩
    else if right : r = .var n ∧ op = operator pass then some ⟨true,l,by rw [right.1,right.2]; rfl⟩
    else none
  | _ => none

private def select? (q : Scope) (pass : Bool) (n : Nat) (getter : EvmLang.High.Expr) (fs gs : List Fee)
    (c right fail exit : EvmLang.High.Expr) :
    Option (Prefix q n getter (.meter fs (guardArm c pass fail))
      (.meter gs (guardArm right pass exit))) := do
  guard (GuardPair.shortExit fail)
  let ⟨rev,value,start⟩ ← test? pass n c
  if ok : fail = exit ∧ q.limit ≤ n ∧ field q getter = true ∧
      fs.all (paid q (some n)) = true ∧ gs.all (paid q (some n)) = true ∧
      simple (n+1) c = true ∧ simple n value = true ∧ readable q value = true ∧
      admissible true n right = true ∧ readable q right = true then
    let close ← closes? q (some n) fail
    let ⟨same,safe,supported,first,second,full,pure,uses,scalar,available⟩ := ok
    let p : Plan q := ⟨n,getter,fs,pass,rev,value,gs,right,fail,safe,supported,first,second,
      start ▸ full,pure,uses,scalar,available,close.down⟩
    return ⟨p,by
      intro u v
      rw [start,← same]
      exact p.fragment u v⟩
  else none

def pick? (q : Scope) (n : Nat) (value : EvmLang.High.Expr) :
    (a b : EvmLang.High.Expr) → Option (Prefix q n value a b)
  | .meter fs (.branch c (.literal .unit) fail),.meter gs (.branch right (.literal .unit) exit) =>
    select? q true n value fs gs c right fail exit
  | .meter fs (.branch c fail (.literal .unit)),.meter gs (.branch right exit (.literal .unit)) =>
    select? q false n value fs gs c right fail exit
  | _,_ => none

end Decompiler.High.Track.Choice.ReadTest
