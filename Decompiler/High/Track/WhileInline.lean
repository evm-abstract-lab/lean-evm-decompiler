import Decompiler.High.Track.ConditionTest

/-!
An operand of a while test can be read at its single use. Only pure
single-result expressions and a snapshot of the current byte image may
cross the remaining charges. The surrounding loop still checks its body
in the scope hiding the old name.
-/
namespace Decompiler.High.Track.WhileTest
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

/-- Fees on the original read and its new location. Child indices are
    in forward order, from the comparison below all three meters. -/
structure Inlined where
  fees : List Fee
  path : EvmLang.High.Path

namespace Inline

mutual
/-- Only descend through applications. Neither the comparison nor its
    operands can introduce a binder. Leave the inserted term intact. -/
def insert (n : Nat) (read : Expr) : Expr → Expr × List Path
  | .var i => if i == n then (read,[[]]) else (.var i,[])
  | .apply op fs es =>
    let result := insertArgs n read 0 es
    (.apply op fs result.1,result.2)
  | e => (e,[])
termination_by structural e => e

def insertArgs (n : Nat) (read : Expr) (i : Nat) : List Expr → List Expr × List Path
  | [] => ([],[])
  | e::es =>
    let head := insert n read e
    let tail := insertArgs n read (i+1) es
    (head.1 :: tail.1,head.2.map (i::·) ++ tail.2)
termination_by structural es => es
end

variable {n : Nat} {value : Expr} {x y : Locals} {w : Scalar} {im : Option Scalar}

mutual
private theorem transferred (n : Nat) (ag : Scope.agree {} x y)
    (allowed : admissible true 65536 value = true) (hit : readTerm im y value = some w)
    (e : Expr) (simpleTerm : simple 65536 e = true) :
    admissible true 65536 (insert n value e).1 = true ∧
    compute ((n,w)::x) e = readTerm im y (insert n value e).1 := by
  cases e <;> try contradiction
  case literal => exact ⟨rfl,rfl⟩
  case var i =>
    by_cases same : i = n
    · subst i
      simp [insert,allowed,compute,readTerm,List.lookup,hit]
    · have retained := Condition.locals ag i
      simp [insert,compute,readTerm,List.lookup,retained,admissible,beq_eq_false_iff_ne.mpr same,
        show i < 65536 from of_decide_eq_true simpleTerm]
  case apply op fs es =>
    obtain ⟨kind,args⟩ := (Bool.and_eq_true _ _).mp simpleTerm
    obtain ⟨valid,equal⟩ := transferredArgs n ag allowed hit 0 es args
    simp only [insert,admissible,kind,valid,Bool.and_true,true_and]
    unfold computeList at equal
    rw [compute,readTerm,readTerm,equal]
termination_by structural e

private theorem transferredArgs (n : Nat) (ag : Scope.agree {} x y)
    (allowed : admissible true 65536 value = true) (hit : readTerm im y value = some w)
    (i : Nat) (es : List Expr) (simpleArgs : simpleList 65536 es = true) :
    admissibleList true 65536 (insertArgs n value i es).1 = true ∧
    computeList ((n,w)::x) es = readTerms im y (insertArgs n value i es).1 := by
  cases es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es =>
    obtain ⟨first,rest⟩ := (Bool.and_eq_true _ _).mp simpleArgs
    obtain ⟨ok,eq⟩ := transferred n ag allowed hit e first
    obtain ⟨oks,eqs⟩ := transferredArgs n ag allowed hit (i+1) es rest
    simp only [insertArgs,admissibleList,ok,oks,Bool.and_true,true_and]
    unfold compute at eq
    unfold computeList at eqs
    rw [computeList,readTerms,readTerms,eq,eqs]
termination_by structural es
end

/-- Execute the original test with its lexical binding. Only a successful
    boolean result is needed on the new side. An undefined source term is
    handled by the same stuck case as the unmodified comparison. -/
theorem test {d d' : Document} {s : State} {a b : List Kont} {R : Machine → Machine → Prop}
    (c : Condition.Comparison true) (live : s.isDone = false) (ag : Scope.agree {} x y)
    (allowed : admissible true 65536 value = true)
    (hit : readTerm (image s true) y value = some w)
    (next : ∀ bit, Pair d d' R (machine s ((n,w)::x) a (.values [.boolean bit]))
      (machine s y b (.values [.boolean (Condition.sense true bit)]))) :
    Pair d d' R (machine s ((n,w)::x) a (.eval c.original))
      (machine s y b (.eval (insert n value c.changed).1)) := by
  have source := evaluate (d := d) ((n,w)::x) a live c.original c.earlier
  cases read : compute ((n,w)::x) c.original with
  | none =>
    rw [read] at source
    obtain ⟨_,path,active,blocked⟩ := source
    exact Outline.before path ⟨0,.nil _⟩ (Outline.stuck active live blocked)
  | some v =>
    rw [read] at source
    obtain ⟨bit,rfl,flip⟩ := c.flips _ v read
    obtain ⟨valid,equal⟩ := transferred n ag allowed hit c.changed c.later
    have target := evaluateWith (d := d') true y b live _ valid
    rw [← equal,flip] at target
    exact Outline.before source target (next bit)

end Inline
end Decompiler.High.Track.WhileTest
