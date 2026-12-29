import Batteries.Tactic.OpenPrivate
import Decompiler.High.Simplify.Reduction

/-!
A while test asks whether to run the body. Compare the same operands
in the same order, inverting a comparison exactly when true meant exit.
Keep an explicit negation for all other boolean expressions.
-/
namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM Simplify
open private Decompiler.High.Simplify.Reduction.inverse? Decompiler.High.Simplify.Reduction.opposite
  Decompiler.High.Simplify.Reduction.test_eq Decompiler.High.Simplify.Reduction.bit
  from Decompiler.High.Simplify.Reduction

structure Gate (leave : Bool) (e : Expr) where
  condition : Expr
  wrapped : Bool
  simple : ∀ n, Simplify.simple n e = true → Simplify.simple n condition = true
  test : ∀ env b, compute env e = some (.boolean b) →
    compute env condition = some (.boolean (if leave then !b else b))

private def negate (e : Expr) : Gate true e :=
  ⟨.apply "!" [] [e],true,by
    intro n ok
    exact (Bool.and_eq_true _ _).mpr ⟨rfl,(Bool.and_eq_true _ _).mpr ⟨ok,rfl⟩⟩,by
    intro env b read
    simp only [compute,readTerm,readTerms] at read ⊢
    rw [read]
    cases b <;> rfl⟩

def gate : (leave : Bool) → (e : Expr) → Gate leave e
  | false,e => ⟨e,false,fun _ h => h,fun _ _ h => h⟩
  | true,.apply op [] [a,b] =>
    match Decompiler.High.Simplify.Reduction.inverse? op with
    | some ⟨alt,law⟩ =>
      if valid : unaryOutput alt [] = true then
        ⟨.apply alt [] [a,b],false,by
          intro n ok
          exact (Bool.and_eq_true _ _).mpr ⟨valid,((Bool.and_eq_true _ _).mp ok).2⟩,by
          intro env c read
          rw [← Decompiler.High.Simplify.Reduction.opposite env a b law,
            Decompiler.High.Simplify.Reduction.test_eq,read]
          exact Decompiler.High.Simplify.Reduction.bit c⟩
      else negate _
    | none => negate _
  | true,e => negate e

end Decompiler.High.Outline.IndexLoop
