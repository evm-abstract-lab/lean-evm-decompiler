import Decompiler.High.Track.ChoiceGuard
import Decompiler.High.Simplify.Reduction

/-!
A zero word can bypass a comparison. When the only user tests the join
against zero, represent that join by the final boolean instead. Keep the
charges on the second operand conditional and retain the outer charge.
-/
namespace Decompiler.High.Track.Condition
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Decompiler.High.Simplify.Reduction.inverse? Decompiler.High.Simplify.Reduction.opposite
  Decompiler.High.Simplify.Reduction.test_eq Decompiler.High.Simplify.Reduction.test
  Decompiler.High.Simplify.Reduction.bit Decompiler.High.Simplify.Reduction.boolean
  from Decompiler.High.Simplify.Reduction
open private Decompiler.High.Track.Repeat.valuesRetains from Decompiler.High.Track.RepeatValues

variable {inv : Bool} {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {R : Machine → Machine → Prop} {n : Nat} {u v : Expr}

def sense (inv bit : Bool) := if inv then !bit else bit

def asWord (b : Bool) : Scalar := .uint (if b then 1 else 0)
def testZero (inv : Bool) (n : Nat) : Expr :=
  .apply (if inv then "==" else "!=") [] [.var n,.literal (.uint 0)]

private def word (n : Nat) (inv : Bool) : Expr :=
  .apply "bool.word" [] [if inv then .apply "!" [] [.var n] else .var n]

def saved (n : Nat) (inv : Bool) : Scope := ({} : Scope).define n (word n inv)

theorem locals (ag : Scope.agree {} x y) (k : Nat) : x.lookup k = y.lookup k :=
  ag.present (Decompiler.High.Track.Repeat.valuesRetains k)

theorem push (ag : Scope.agree {} x y) (i : Nat) (z : Scalar) :
    Scope.agree {} ((i,z)::x) ((i,z)::y) :=
  Choice.Apart.shadow (k := i) (fun j _ => locals ag j) z

private theorem packed (n : Nat) (inv b : Bool) (env : Locals) :
    compute ((n,.boolean (sense inv b))::env) (word n inv) = some (asWord b) := by
  cases inv <;> cases b <;> simp only [word,compute,readTerm,readTerms,List.lookup,beq_self_eq_true,
    ite_true,Bool.false_eq_true,ite_false] <;> rfl

private theorem small (n : Nat) (inv : Bool) : simple (n+1) (word n inv) = true := by
  cases inv <;> simp [simple,word,admissible,admissibleList,
    show unaryOutput "bool.word" [] = true from rfl,show unaryOutput "!" [] = true from rfl]

theorem extension (n : Nat) (inv b : Bool) :
    Extension {} (saved n inv) [(n,asWord b)] [(n,.boolean (sense inv b))] := by
  refine ⟨rfl,Nat.zero_le _,?_,?_,by simp,?_⟩
  · intro i h
    change i < n+1
    simp at h
    omega
  · intro i h
    change i < n+1
    simp at h
    omega
  · intro old new ag
    have both := push ag n (.boolean (sense inv b))
    have bound := both.defineAt (Nat.zero_le n) (Nat.lt_succ_self n) (Nat.le_refl _) (small n inv) (packed n inv b new)
    let t := (n,Scalar.boolean (sense inv b))
    have shadow (i : Nat) :
        ((n,asWord b)::t::old).lookup i = ((n,asWord b)::old).lookup i := by
      simp only [List.lookup,t]
      cases i == n <;> rfl
    intro i
    specialize bound i
    rw [shadow] at bound
    exact bound

theorem condition (n : Nat) (inv : Bool) :
    Code (saved n inv) (testZero inv n) (.var n) := by
  refine .flagTest (limit := n+1) ?_ ?_
  · cases inv <;> simp [simple,admissible,admissibleList,
      show unaryOutput "!=" [] = true from rfl,show unaryOutput "==" [] = true from rfl]
  · intro x y ag
    have h := ag n
    have key : (saved n inv).subst.get? n = some (word n inv) := by
      simp [saved,Scope.define,Scope.defineAt]
    rw [key] at h
    obtain ⟨_,_,eq,present⟩ := h
    cases inv <;> simp only [word,compute,readTerm,readTerms,
      ite_true,Bool.false_eq_true,ite_false] at eq <;> cases got : y.lookup n with
    | none =>
      rw [got] at eq
      exact False.elim (present eq)
    | some value =>
      rw [got] at eq
      cases value <;> try exact False.elim (present eq)
      rename_i value
      refine ⟨value,?_,rfl⟩
      cases value <;> simp only [compute,readTerm,readTerms,eq] <;> rfl

/-- Both operand paths survive a change of polarity. Every successful
    evaluation of the source expression produces a flag. -/
structure Comparison (invert : Bool) where
  original : Expr
  changed : Expr
  earlier : simple 65536 original = true
  later : simple 65536 changed = true
  flips : ∀ env w, compute env original = some w →
    ∃ bit, w = .boolean bit ∧ compute env changed = some (.boolean (sense invert bit))

private theorem isBit {op : String} {args : List Expr} {w : Scalar} {env : Locals}
    (sig : (pureTypes op []).map Prod.snd = some [.boolean])
    (read : compute env (.apply op [] args) = some w) : ∃ b, w = .boolean b := by
  simp only [compute,readTerm] at read
  cases k : readTerms none env args with
  | none => rw [k] at read; contradiction
  | some vs =>
    rw [k] at read
    exact Decompiler.High.Simplify.Reduction.boolean sig read

def comparison? (inv : Bool) (e : Expr) : Option (Comparison inv) := do
  let .apply op [] [a,b] := e | none
  if yes : (pureTypes op []).map Prod.snd = some [.boolean] ∧
      simple 65536 (.apply op [] [a,b]) = true then
    if swap : inv then
      let ⟨alt,law⟩ ← Decompiler.High.Simplify.Reduction.inverse? op
      if ok : simple 65536 (.apply alt [] [a,b]) = true then
        return ⟨.apply op [] [a,b],.apply alt [] [a,b],yes.2,ok,by
          intro env w read
          obtain ⟨z,rfl⟩ := isBit yes.1 read
          refine ⟨z,rfl,?_⟩
          rw [← Decompiler.High.Simplify.Reduction.opposite env a b law,
            Decompiler.High.Simplify.Reduction.test_eq,read,swap]
          exact Decompiler.High.Simplify.Reduction.bit z⟩
      else none
    else
      return ⟨.apply op [] [a,b],.apply op [] [a,b],yes.2,yes.2,by
        intro env w read
        obtain ⟨z,rfl⟩ := isBit yes.1 read
        exact ⟨z,rfl,by simpa [sense,swap] using read⟩⟩
  else none

end Decompiler.High.Track.Condition
