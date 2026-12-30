import Decompiler.High.Track.WhileTest
import Decompiler.High.Simplify.Hidden
import Decompiler.High.Simplify.Prices

/-!
The first statement of a counter body can repeat the test that admitted
the iteration. The first read and the second read see the same bytes.
Every intervening charge remains conditional on entry to the body.
-/
namespace Decompiler.High.Track.WhileTest
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before stuck)
open private now install branch enter exitIndex exitUnit checked testFrame inlinedRead withRead
  from Decompiler.High.Track.WhileTest
open private Inline.transferred from Decompiler.High.Track.WhileInline
open private Simplify.enter Simplify.resumePrices from Decompiler.High.Simplify.Prices

namespace Guard

structure Plan where
  n : Nat
  k : Nat
  value : Expr
  test : Condition.Comparison true
  read : List Fee
  gate : List Fee
  fail : Expr
  tail : Expr

variable (p : Plan) {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {R : Machine → Machine → Prop} {v w : Scalar}

def Plan.condition (p : Plan) := (Inline.insert p.n (.var p.k) p.test.changed).1
def Plan.original (p : Plan) :=
  Expr.bind false [some p.k] (.meter p.read p.value)
    (.seq (.meter p.gate (.branch p.condition (.literal .unit) p.fail)) p.tail)

def Plan.scope (p : Plan) := (Omissions.hide {} [p.k,p.n]).scope

def Plan.updated (p : Plan) := payFirst (p.read ++ p.gate) p.tail

/-- The old charge prefixes still occur before evaluating the first
    remaining operand. The lexical scopes of both old loads stay live
    on the original machine until that operand's continuation returns. -/
def Plan.counter (p : Plan) (i t : Nat) (first fees check : List Fee) :=
  {inlinedRead i t p.n first fees check p.value p.test p.original with
    charged := some p.updated, body := p.tail, scope := p.scope}

structure Checked (p : Plan) : Prop where
  bounded : p.k < 65536
  load : admissible true p.n p.value = true
  prior : simple p.k p.test.changed = true
  later : simple 65536 p.condition = true
  taking : p.read.all (Scope.hide p.n).keepFee = true
  testing : p.gate.all p.scope.keepFee = true

private theorem keep {q : Scope} {fs : List Fee} (ag : Scope.agree q x y)
    (safe : fs.all q.keepFee = true) : Choice.Prices x y fs fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨one,rest⟩ := (Bool.and_eq_true _ _).mp safe
    exact .step (fun s => ag.fee s one) (ih rest)

private theorem reflexive (env : Locals) : Scope.agree {} env env := by
  intro i
  simp [Scope.visible,Scope.tracks]

/-- Rebinding the new private slot cannot affect another operand.
    The repeated word itself is precisely the one read at the header. -/
private theorem sameTest (ok : Checked p)
    (yes : compute ((p.n,v)::x) p.test.changed = some (.boolean true)) :
    compute ((p.k,v)::(p.n,v)::x) p.condition = some (.boolean true) := by
  let env := (p.k,v)::(p.n,v)::x
  have hit : readTerm none env (.var p.k) = some v := by simp [readTerm,env]
  have small : admissible true 65536 (.var p.k) = true := decide_eq_true ok.bounded
  obtain ⟨_,change⟩ := Inline.transferred p.n (reflexive env) small hit p.test.changed p.test.later
  rw [Plan.condition,compute,← change]
  refine (compute_congr ?_ _ ok.prior).trans yes
  intro i h
  simp only [env,List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h)]
  split <;> simp_all

private theorem accepted (ok : Checked p) (live : s.isDone = false)
    (yes : compute ((p.n,v)::x) p.test.changed = some (.boolean true)) :
    Silent d (machine s ((p.k,v)::(p.n,v)::x) (.next p.tail::a)
        (.eval (.branch p.condition (.literal .unit) p.fail)))
      (machine s ((p.k,v)::(p.n,v)::x) a (.eval p.tail)) := by
  let env := (p.k,v)::(p.n,v)::x
  let choices := Kont.choose (.literal .unit) p.fail::Kont.next p.tail::a
  have read := evaluate (d := d) env choices live p.condition ok.later
  rw [show compute env p.condition = _ from sameTest p ok yes] at read
  apply Silent.then (now live rfl)
  apply Silent.then read
  apply Silent.then (now live rfl)
  exact (now live rfl).then (now live rfl)

private theorem enterBody (ok : Checked p) (live : s.isDone = false) (ag : Scope.agree {} x y)
    (value : readTerm (image s true) y p.value = some v)
    (yes : compute ((p.n,v)::x) p.test.changed = some (.boolean true))
    (after : ∀ (t : State), t.isDone = false → Pair d d' R
      (machine t ((p.k,v)::(p.n,v)::x) (.pop 1::.pop 1::a) (.eval p.tail))
      (machine t y (feeStack p.tail b) (.eval (feeOperand p.tail)))) :
    Pair d d' R (machine s ((p.n,v)::x) (.pop 1::a) (.eval p.original))
      (machine s y b (.eval p.updated)) := by
  have agree := (Extension.hide p.n v).agrees x y ag
  have next := Simplify.enter (d' := d') live (p.read ++ p.gate) p.tail y b
  unfold appendPrices at next
  cases h : Simplify.pending (p.read ++ p.gate) (feeOperand p.tail) with
  | mk more inner =>
    simp only [h,List.append_assoc] at next
    apply before (now live rfl) next
    apply (keep agree ok.taking).prefix live
    intro u ready memory
    let ks := Kont.bind [some p.k] (.seq (.meter p.gate
      (.branch p.condition (.literal .unit) p.fail)) p.tail)::Kont.pop 1::a
    have read := evaluateWith (d := d) true ((p.n,v)::x) ks ready p.value ok.load
    have hit : readTerm (image u true) ((p.n,v)::x) p.value = some v := by
      rw [Choice.read_eq _ (y := y) ?_ p.value ok.load]
      · simpa only [image,memory] using value
      · intro i lt
        simp [List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt),Condition.locals ag i]
    rw [hit] at read
    apply before ((Silent.then read (install ready)).then (now ready rfl)) ⟨0,.nil _⟩
    have ext : Extension {} p.scope [(p.k,v),(p.n,v)] [] := Extension.hideNames (o := {}) rfl (by simp)
    apply (keep (ext.agrees x y ag) ok.testing).prefix ready
    intro z running _
    exact before (accepted p ok running yes) (Simplify.resumePrices running (afterPrices h)) (after z running)

/-- Preserve the true-branch witness until the two private loads have
    been discharged. The false result leaves without paying either of
    the extra price groups. -/
theorem Checked.run (ok : Checked p) (i t : Nat) (first fees check : List Fee)
    (fresh : i ≠ p.n) (allowed : admissible true 65536 p.value = true)
    (bill : check.all (Scope.hide p.n).keepFee = true) :
    (p.counter i t first fees check).Checked := by
  apply checked
  intro d d' s x y a b w live eq
  let loop := p.counter i t first fees check
  change Scope.agree {} ((i,w)::x) ((i,w)::y) at eq
  apply Repeat.priced live eq
  intro firstState active _
  apply before (now active rfl) ⟨0,.nil _⟩
  apply Repeat.priced active eq
  intro u ready _
  let ks := Kont.bind [some p.n] (.meter check (branch i p.test.original p.original)) ::
    loop.frame loop.original a
  have source := evaluateWith (d := d) true ((i,w)::x) ks ready p.value allowed
  rw [Choice.read_eq _ (fun j _ => Condition.locals eq j) p.value allowed] at source
  cases sampled : readTerm (image u true) ((i,w)::y) p.value with
  | none =>
    rw [sampled] at source
    obtain ⟨_,steps,running,blocked⟩ := source
    exact before steps ⟨0,.nil _⟩ (stuck running ready blocked)
  | some v =>
    rw [sampled] at source
    apply before (Silent.then source (install ready)) ⟨0,.nil _⟩
    apply (keep ((Extension.hide p.n v).agrees _ _ eq) bill).run ready
    intro z running memory
    have still : readTerm (image z true) ((i,w)::y) p.value = some v := by
      simpa only [image,memory] using sampled
    apply before (now running rfl) ⟨0,.nil _⟩
    let old := (p.n,v)::(i,w)::x
    let choose := Kont.choose (.exitLoop (.var i)) p.original :: Kont.pop 1 :: loop.frame loop.original a
    have lhs := evaluate (d := d) old choose running p.test.original p.test.earlier
    cases prior : compute old p.test.original with
    | none =>
      rw [prior] at lhs
      obtain ⟨_,steps,awake,blocked⟩ := lhs
      exact before steps ⟨0,.nil _⟩ (stuck awake running blocked)
    | some val =>
      rw [prior] at lhs
      obtain ⟨bit,rfl,passed⟩ := p.test.flips old val prior
      obtain ⟨valid,same⟩ := Inline.transferred p.n eq allowed still p.test.changed p.test.later
      have rhs := evaluateWith (d := d') true ((i,w)::y) (testFrame loop b) running _ valid
      rw [← same,show compute ((p.n,v)::(i,w)::x) p.test.changed = _ from passed] at rhs
      apply before lhs rhs
      cases bit with
      | true =>
        have hit : ([(p.n,v)]++(loop.index,w)::x).lookup loop.index = some w := by
          change ((p.n,v)::(i,w)::x).lookup i = some w
          simp [List.lookup,beq_eq_false_iff_ne.mpr fresh]
        apply before (exitIndex (body := p.original) running hit) (exitUnit loop running)
        exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,running,running,.success .stop⟩
      | false =>
        apply before (now running rfl) (enter loop running)
        apply enterBody p ok running eq still passed
        intro last active
        have both : Completion {} loop.scope [(p.k,v),(p.n,v)] [] :=
          .frame (Extension.hideNames (o := {}) (ids := [p.k,p.n]) rfl (by simp))
        exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,active,active,
          .success (.prepaid both (Nat.zero_lt_succ _))⟩

/-- A repeated read must be the very first operation in the entering
    arm. Neither operand nor any price may depend on an omitted local.
    Check the heads only. The ordinary counter pass verifies the tail. -/
def candidate? (i t : Nat) : (e : Expr) → Option (Header i t e)
  | .meter first (.bind false [some n] (.meter fees value)
       (.meter check (.branch test (.exitLoop (.var j))
         (.bind false [some k] (.meter read copy)
           (.seq (.meter gate (.branch second (.literal .unit) fail)) tail))))) => do
    guard (!gate.isEmpty && !read.isEmpty && read.length + gate.length ≤ 128)
    let c ← Condition.comparison? true test
    let p : Plan := ⟨n,k,value,c,read,gate,fail,tail⟩
    let [path] := (Inline.insert n value c.changed).2 | none
    if valid : i ≠ n ∧ j = i ∧ test = c.original ∧ copy = value ∧ second = p.condition ∧
        k < 65536 ∧ admissible true n value = true ∧ simple k c.changed = true ∧
        simple 65536 p.condition = true ∧ read.all (Scope.hide n).keepFee = true ∧
        gate.all p.scope.keepFee = true ∧ admissible true 65536 value = true ∧
        check.all (Scope.hide n).keepFee = true then
      let ⟨fresh,id,old,word,secondEq,lt,load,prior,later,taking,testing,allowed,bill⟩ := valid
      let ok : Checked p := ⟨lt,load,prior,later,taking,testing⟩
      return ⟨p.counter i t first fees check,
        ⟨first,true,check,some ⟨fees,path⟩,some ⟨read,gate,meterInOperand tail⟩⟩,
        ok.run p i t first fees check fresh allowed bill,rfl,rfl,
        by rw [id,old,word,secondEq]; rfl,rfl⟩
    else none
  | _ => none

end Guard
end Decompiler.High.Track.WhileTest
