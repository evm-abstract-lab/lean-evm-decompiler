import Decompiler.High.Track.ConditionJoin
import Decompiler.High.Simplify.Hidden
import Decompiler.High.Track.RepeatCompare
import Decompiler.High.Track.RepeatField

/-!
Consume a freshly read environment word in an adjacent comparison. The
read remains first and the ordered prices on the branch move to the
other operand, so an absent local cannot bypass a failing payment.
-/
namespace Decompiler.High.Track.Choice.FieldCompare
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private isField field_ok from Decompiler.High.Track.RepeatField
open private Condition.keep from Decompiler.High.Track.ConditionJoin
open private Simplify.Arrives.before Simplify.Arrives.chain Simplify.calculate
  from Decompiler.High.Simplify.Terms
open private Repeat.valuesArrive from Decompiler.High.Track.RepeatValues
open private Repeat.Facts.comparisonForms_ok Repeat.Facts.Alternatives.original
  from Decompiler.High.Track.RepeatCompare
open private Simplify.Reduction.boolean from Decompiler.High.Simplify.Reduction

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {e f c : EvmLang.High.Expr} {n : Nat} {w : UInt256} {R : Machine → Machine → Prop}

private theorem originalResult {op alt neg both : String} {v w z : Scalar}
    (entry : Repeat.Facts.comparisonForms? op = some (alt,neg,both))
    (ok : oneValue alt [] [w,v] = some z) : oneValue op [] [v,w] = some z := by
  have sig : (pureTypes alt []).map Prod.snd = some [.boolean] := by
    unfold Repeat.Facts.comparisonForms? at entry
    split at entry <;> cases entry <;> rfl
  obtain ⟨bit,rfl⟩ := Simplify.Reduction.boolean sig ok
  exact Repeat.Facts.Alternatives.original (Repeat.Facts.comparisonForms_ok entry)
    (m := .empty) (x := []) (a := .literal v) (b := .literal w) (pass := bit) (.inl ok)

/-- Apply the comparison rule in both directions, preserving failure
    as well as every successful result. -/
private theorem swapped {op alt neg both : String}
    (entry : Repeat.Facts.comparisonForms? op = some (alt,neg,both))
    (v : Scalar) (w : UInt256) :
    oneValue op [] [v,.uint w] = oneValue alt [] [.uint w,v] := by
  have inverse : Repeat.Facts.comparisonForms? alt = some (op,both,neg) := by
    unfold Repeat.Facts.comparisonForms? at entry
    split at entry <;> cases entry <;> rfl
  exact Option.ext (fun _ => ⟨originalResult inverse,originalResult entry⟩)

private def available (n : Nat) : EvmLang.High.Expr → Bool
  | .var i => i != n
  | e => admissible true n e

private theorem same (ok : available n e = true) (eq : Apart n x y) (im : Option Scalar) :
    readTerm im x e = readTerm im y e := by
  unfold available at ok
  split at ok
  · exact eq _ (bne_iff_ne.mp ok)
  · exact read_eq im eq.below e ok

private def bound (n : Nat) : EvmLang.High.Expr → Nat
  | .var i => max n i + 1
  | _ => n + 1

private def old (reverse : Bool) (op : String) (n : Nat) (other : EvmLang.High.Expr) :=
  EvmLang.High.Expr.apply op [] (if reverse then [other,.var n] else [.var n,other])

private structure Test (n : Nat) (c : EvmLang.High.Expr) where
  name : String
  other : EvmLang.High.Expr
  reverse : Bool
  accepted : unaryOutput name [] = true
  original : admissible true (bound n other) c = true
  argument : admissible true (bound n other) other = true
  equivalent : ∀ {x y : Locals}, Apart n x y → ∀ (w : UInt256), x.lookup n = some (.uint w) →
    ∀ im, readTerm im x c =
      (readTerm im y other).bind (fun v => oneValue name [] [.uint w,v])

private def check? (n : Nat) (op : String) (other : EvmLang.High.Expr) (reverse : Bool) :
    Option (Test n (old reverse op n other)) := do
  match law : Repeat.Facts.comparisonForms? op with
  | none => none
  | some (alt,_,_) =>
    let name := if reverse then alt else op
    if ok : available n other = true ∧ unaryOutput name [] = true ∧
        admissible true (bound n other) (old reverse op n other) = true ∧
        admissible true (bound n other) other = true then
      return ⟨name,other,reverse,ok.2.1,ok.2.2.1,ok.2.2.2,by
        intro x y eq w atName im
        have rhs := same ok.1 eq im
        cases reverse <;> simp only [old,ite_true,Bool.false_eq_true,ite_false,
          readTerm,readTerms,atName,rhs] <;> cases readTerm im y other <;> try rfl
        exact swapped law _ _⟩
    else none

private def test? (n : Nat) : (c : EvmLang.High.Expr) → Option (Test n c)
  | .apply op [] [a,b] =>
    if hit : a = .var n then
      hit.symm ▸ check? n op b false
    else if hit : b = .var n then
      hit.symm ▸ check? n op a true
    else none
  | _ => none

namespace Test
variable (t : Test n c)

private def joined (field : EvmLang.High.Expr) (prices : List Fee) :=
  EvmLang.High.Expr.apply t.name [] [field,.meter prices t.other]

private def left (prices : List Fee) :=
  Kont.collect (.prim t.name []) [] [.meter prices t.other]
private def right (w : UInt256) := Kont.collect (.prim t.name []) [.uint w] []

private theorem start (field : EvmLang.High.Expr) (prices : List Fee) (live : s.isDone = false) :
    Silent d (machine s x a (.eval (t.joined field prices)))
      (machine s x (t.left prices::a) (.eval field)) := by
  let ctrl := Control.args (.prim t.name []) [] [field,.meter prices t.other]
  refine (Silent.one (b := machine s x a ctrl) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

private theorem second (prices : List Fee) (live : s.isDone = false) :
    Silent d (machine s x (t.left prices::a) (.values [.uint w]))
      (machine s x (t.right w::a) (.eval (.meter prices t.other))) := by
  let ctrl := Control.args (.prim t.name []) [.uint w] [.meter prices t.other]
  refine (Silent.one (b := machine s x a ctrl) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

/-- After paying the entire intervening list both tests have the
    identical partial result. This includes ill-typed and absent locals. -/
private theorem finish (live : s.isDone = false) (eq : Apart n x y)
    (atName : x.lookup n = some (.uint w))
    (next : ∀ v, Pair d d' R (machine s x a (.values [v])) (machine s y b (.values [v]))) :
    Pair d d' R (machine s x a (.eval c)) (machine s y (t.right w::b) (.eval t.other)) := by
  have leftRun := evaluateWith (d := d) true x a live _ t.original
  rw [t.equivalent eq w atName] at leftRun
  refine Repeat.valuesArrive leftRun ?_ live (fun v _ => next v)
  apply Simplify.Arrives.chain (evaluateWith true y (t.right w::b) live _ t.argument)
  · intro v read
    rw [read]
    have step : d'.step (machine s y (t.right w::b) (.values [v])) =
        some (machine s y b (.args (.prim t.name []) [v,.uint w] []),[]) := by
      rw [step_live live]; rfl
    exact Simplify.Arrives.before step (Simplify.calculate live t.accepted [.uint w,v])
  · intro miss
    rw [miss]; rfl

end Test

private inductive Decision where
  | branch (yes no : EvmLang.High.Expr)
  | orElse (other : EvmLang.High.Expr)
  | andThen (other : EvmLang.High.Expr)

private def Decision.run : Decision → EvmLang.High.Expr → EvmLang.High.Expr
  | .branch yes no,c => .branch c yes no
  | .orElse e,c => .orElse c e
  | .andThen e,c => .andThen c e

private def Decision.yes : Decision → EvmLang.High.Expr
  | .branch yes _ | .andThen yes => yes
  | .orElse _ => .literal (.boolean true)

private def Decision.no : Decision → EvmLang.High.Expr
  | .branch _ no | .orElse no => no
  | .andThen _ => .literal (.boolean false)

private def Decision.frame (g : Decision) := Kont.choose g.yes g.no

private theorem Decision.enter (g : Decision) (live : s.isDone = false) :
    d.step (machine s x a (.eval (g.run c))) =
      some (machine s x (g.frame::a) (.eval c),[]) := by
  rw [step_live live]
  cases g <;> rfl

private def within (tail : Option EvmLang.High.Expr) (e : EvmLang.High.Expr) :=
  match tail with
  | some u => EvmLang.High.Expr.seq e u
  | none => e

private theorem install (tail : Option EvmLang.High.Expr) (live : s.isDone = false) :
    Silent d (machine s x (.bind [some n] (within tail e)::a) (.values [.uint w]))
      (machine s ((n,.uint w)::x) (afterChoice tail (.pop 1::a)) (.eval e)) := by
  cases tail with
  | none => exact .one ((step_live live).trans rfl)
  | some u =>
    let start := machine s ((n,.uint w)::x) (.pop 1::a) (.eval (.seq e u))
    refine (Silent.one (b := start) ?_).then (.one ?_)
    all_goals rw [step_live live]; rfl

private theorem prices {q : Scope} {fs : List Fee} (eq : q.agree x y)
    (ok : fs.all q.keepFee = true) : Prices x y fs fs := by
  induction fs with
  | nil => exact .nil
  | cons _ _ ih =>
    obtain ⟨first,rest⟩ := (Bool.and_eq_true _ _).mp ok
    exact .step (fun s => eq.fee s first) (ih rest)

private theorem apart (eq : Scope.agree {} x y) : Apart n ((n,.uint w)::x) y := by
  intro i ne
  simp [List.lookup,beq_eq_false_iff_ne.mpr ne,Condition.locals eq i]

private theorem beginDecision {l m : Machine} (g : Decision) (tail : Option EvmLang.High.Expr)
    (live : s.isDone = false) (start : d.step l = some (m,[]))
    (next : Pair d d' R m (machine s y (g.frame::afterChoice tail b) (.eval c))) :
    Both d d' R l (machine s y b (.eval (within tail (g.run c)))) := by
  cases tail with
  | none => exact Outline.beginBoth start (g.enter live) next
  | some u =>
    apply Outline.beginBoth start ((step_live live).trans rfl)
    exact Outline.before ⟨0,.nil _⟩ (.one (g.enter live)) next

private def hidden (n : Nat) := Scope.hide n

private structure Plan where
  id : Nat
  field : EvmLang.High.Expr
  fees : List Fee
  condition : EvmLang.High.Expr
  test : Test id condition
  gate : Decision
  tail : Option EvmLang.High.Expr
  supported : isField field = true
  free : fees.all (hidden id).keepFee = true

namespace Plan
variable (p : Plan)

private def body := within p.tail (.meter p.fees (p.gate.run p.condition))
private def source := EvmLang.High.Expr.bind false [some p.id] p.field p.body
private def target (next : Option EvmLang.High.Expr) := within next (p.gate.run (p.test.joined p.field p.fees))
private def suffix (next : Option EvmLang.High.Expr) := EvmLang.High.Expr.tuple (p.gate.yes::p.gate.no::next.toList)

private theorem fragment (next : Option EvmLang.High.Expr) :
    Fragment {} (hidden p.id) p.source (p.target next) (p.suffix p.tail) (p.suffix next) where
  statement := rfl
  runs := by
    intro d d' _ s live x y eq a b pre bound
    cases pre with
    | true => exact False.elim (Nat.not_lt_zero _ (bound rfl))
    | false =>
      apply beginDecision p.gate next live ((step_live live).trans rfl)
      apply Outline.before ⟨0,.nil _⟩ (p.test.start p.field p.fees live)
      apply field_ok p.supported live eq
      intro t w active _
      apply Outline.before (install p.tail active) (p.test.second p.fees active)
      have ext := Extension.hide p.id (.uint w)
      apply (prices (ext.agrees x y eq) p.free).run active
      intro z ready _
      apply Outline.before (.one (p.gate.enter ready)) ⟨0,.nil _⟩
      apply p.test.finish ready (apart eq) (by simp [List.lookup])
      intro v
      exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,ready,ready,
        .success (.choose (tail := p.tail) (tail' := next) ext rfl rfl)⟩

end Plan

/-- A comparison preserves both outcomes. A sequenced successor may
    itself be rewritten under the hidden field's lexical scope. -/
structure Prefix (e : EvmLang.High.Expr) where
  id : Nat
  prices : List Fee
  reverse : Bool
  tail : Option EvmLang.High.Expr
  target : Option EvmLang.High.Expr → EvmLang.High.Expr
  valid : ∀ {v : Option EvmLang.High.Expr},
    Codes (Scope.hide id) tail.toList v.toList → Code {} e (target v)

private def select? (n : Nat) (field : EvmLang.High.Expr) (fs : List Fee)
    (c : EvmLang.High.Expr) (gate : Decision) (tail : Option EvmLang.High.Expr) :
    Option (Prefix (.bind false [some n] field (within tail (.meter fs (gate.run c))))) := do
  let t ← test? n c
  if ok : isField field = true ∧ fs.all (hidden n).keepFee = true then
    let p : Plan := ⟨n,field,fs,c,t,gate,tail,ok.1,ok.2⟩
    let yes ← Condition.keep (hidden n) rfl gate.yes
    let no ← Condition.keep (hidden n) rfl gate.no
    return ⟨n,fs,t.reverse,tail,p.target,fun rest =>
      .extract (p.fragment _) (.tuple (.cons yes.down (.cons no.down rest)))⟩
  else none

private def decision? (n : Nat) (field : EvmLang.High.Expr) (tail : Option EvmLang.High.Expr) :
    (g : EvmLang.High.Expr) → Option (Prefix (.bind false [some n] field (within tail g)))
  | .meter fs (.branch c a b) => select? n field fs c (.branch a b) tail
  | .meter fs (.orElse c b) => select? n field fs c (.orElse b) tail
  | .meter fs (.andThen c a) => select? n field fs c (.andThen a) tail
  | _ => none

/-- Preserve the decision form and both arms. A remaining use of the
    private word anywhere in the suffix, even in a charge, vetoes the edit. -/
def candidate? : (e : EvmLang.High.Expr) → Option (Prefix e)
  | .bind false [some n] field (.seq g u) => decision? n field (some u) g
  | .bind false [some n] field g => decision? n field none g
  | _ => none

/-- This filter never walks either arm or the continuation. -/
def possible : EvmLang.High.Expr → Bool
  | .bind false [some n] field body =>
    let first := match body with | .seq g _ => g | e => e
    match first with
    | .meter _ (.branch c ..) | .meter _ (.orElse c _) | .meter _ (.andThen c _) =>
      match c with
      | .apply op [] [a,b] =>
        (a == .var n || b == .var n) && (Repeat.Facts.comparisonForms? op).isSome && isField field
      | _ => false
    | _ => false
  | _ => false

end Decompiler.High.Track.Choice.FieldCompare
