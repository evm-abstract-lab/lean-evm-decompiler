import Decompiler.Reading.BranchFacts
import Init.Data.Fin.Bitwise

namespace Decompiler.MemoryBytes.BytePredicate

open EvmSemantics

abbrev Taken := Reading.BranchFacts.Taken

/-- Evidence refers to the actual sampled condition of this source branch.
    A vacuous range fact for a failed expression is insufficient: evaluation
    of the condition itself must have produced this word. -/
def Holds (env : SSA.Ref → UInt256) (condition : Expr) (taken : Bool) : Prop :=
  ∃ value, condition.eval env = some value ∧ Taken taken value

/-- Keep the original normalized predicate, then derive consequences of a
    zero OR. EVM OR is strict and bitwise: zero forces both complete operands
    to zero even when they are arbitrary words rather than Boolean results.
    A nonzero OR and an AND do not select either operand's truth value.

    No source instruction or exceptional branch is rewritten here. ISZERO
    normalization is the existing predicate-only convention. -/
def decompose : Expr → Bool → List (Expr × Bool)
  | .unary 0x15 condition,taken => decompose condition (!taken)
  | expression@(.binary 0x17 left right),false =>
      (expression,false) :: (decompose left false ++ decompose right false)
  | expression,taken => [(expression,taken)]

theorem lor_zero (left right : UInt256)
    (zero : (UInt256.lor left right).toNat = 0) :
    left.toNat = 0 ∧ right.toNat = 0 := by
  change (left.toNat ||| right.toNat) % UInt256.size = 0 at zero
  have small : left.toNat ||| right.toNat < UInt256.size :=
    Nat.or_lt_two_pow (n := 256) left.val.isLt right.val.isLt
  rw [Nat.mod_eq_of_lt small] at zero
  exact Nat.or_eq_zero_iff.mp zero

private theorem isZero_taken (value : UInt256) (taken : Bool)
    (known : Taken taken (UInt256.isZero value)) : Taken (!taken) value := by
  cases taken <;> by_cases zero : value.toNat = 0 <;>
    simp [Taken,Reading.BranchFacts.Taken,UInt256.isZero,zero] at *

theorem decompose_sound {env : SSA.Ref → UInt256} {condition : Expr} {taken : Bool}
    (actual : Holds env condition taken) {derived : Expr × Bool}
    (member : derived ∈ decompose condition taken) : Holds env derived.1 derived.2 := by
  fun_induction decompose condition taken with
  | case1 condition taken ih =>
      obtain ⟨value,evaluated,truth⟩ := actual
      obtain ⟨old,computed,rfl⟩ := eval_unary (f := UInt256.isZero) rfl evaluated
      exact ih ⟨old,computed,isZero_taken old taken truth⟩ member
  | case2 left right ih jh =>
      rcases List.mem_cons.mp member with same | child
      · simpa [same] using actual
      · obtain ⟨value,evaluated,truth⟩ := actual
        obtain ⟨a,b,ha,hb,rfl⟩ := eval_binary (f := UInt256.lor) rfl evaluated
        have zeros := lor_zero a b truth
        rcases List.mem_append.mp child with first | second
        · exact ih ⟨a,ha,zeros.1⟩ first
        · exact jh ⟨b,hb,zeros.2⟩ second
  | case3 =>
      have same := List.mem_singleton.mp member
      simpa [same] using actual

/-- The source branch's entire predicate remains available alongside its
    consequences. This is a refinement of that path, not replacement of a
    potentially failed expression by independently evaluated children. -/
theorem original_mem (condition : Expr) (taken : Bool) :
    condition.predicate taken ∈ decompose condition taken := by
  fun_induction decompose condition taken with
  | case1 condition taken ih => exact ih
  | case2 => simp [Expr.predicate]
  | case3 => simp_all [Expr.predicate]

end Decompiler.MemoryBytes.BytePredicate
