import Decompiler.High.Outline.OffsetChain

/-!
A folded end pointer may be the sum of two captured values. Reuse that
expression in the last length computation only if the caller establishes
its value. A lower-numbered capture survives every fresh suffix binding.
-/
namespace Decompiler.High.Outline.EndOperand
open EvmLang EvmLang.High EvmSemantics EVM Simplify

structure Binding where
  word : UInt256
  value : Expr

def Known (slot : Option Binding) (n : Nat) (env : Locals) : Prop :=
  ∀ p, slot = some p →
    (∀ k, n ≤ k → simple k p.value = true) ∧ compute env p.value = some (.uint p.word)

variable {slot : Option Binding} {n : Nat} {env : Locals}

theorem absent : Known none n env := by
  intro p eq; contradiction

theorem Known.save (h : Known slot n env) (v : Scalar) :
    Known slot (n+1) ((n,v)::env) := by
  intro p hit
  obtain ⟨pure,read⟩ := h p hit
  have agrees : ∀ k < n, ((n,v)::env).lookup k = env.lookup k := by
    intro k small
    simp [List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt small)]
  exact ⟨fun k bound => pure k (by omega), (compute_congr agrees _ (pure _ (Nat.le_refl _))).trans read⟩

def expand (slot : Option Binding) (last : Bool) (e : Expr) : Expr :=
  match slot,last,e with
  | some p,true,.apply "-" [] [.literal (.uint w),.var i] =>
    if w == p.word then .apply "-" [] [p.value,.var i] else e
  | _,_,_ => e

theorem expand_eq (known : Known slot n env) (last : Bool) {e : Expr} (ok : simple n e = true) :
    simple n (expand slot last e) = true ∧ compute env (expand slot last e) = compute env e := by
  unfold expand
  split
  · rename_i p w i
    split
    · rename_i same
      obtain ⟨pure,read⟩ := known p rfl
      have found := pure n (Nat.le_refl _)
      rw [beq_iff_eq.mp same]
      constructor
      · simp only [simple,admissible,admissibleList] at ok found ⊢
        rw [found]
        exact ok
      · unfold compute at *
        simp only [readTerm,readTerms,read]
    · exact ⟨ok,rfl⟩
  · exact ⟨ok,rfl⟩

end Decompiler.High.Outline.EndOperand
