import Decompiler.Memory.ByteScalar
import Decompiler.Memory.ByteContext

namespace Decompiler.MemoryBytes

open EvmSemantics

private theorem boundedMask_and {env : SSA.Ref → UInt256} {facts : List Fact}
    {value mask : Expr} (valid : FactsHold env facts)
    (checked : boundedMask facts value mask = true) :
    (Expr.binary 0x16 value mask).eval env = value.eval env := by
  cases mask with
  | lit m =>
    simp only [boundedMask,Bool.and_eq_true,decide_eq_true_eq] at checked
    cases actual : value.eval env with
    | none => simp [Expr.eval,Word.binary,actual]
    | some x =>
      have known := boundsWith_sound env facts value valid actual
      have bitwise := MemoryRange.Range.and_lowMask (Nat.le_trans known.2 checked.2) checked.1
      have same : UInt256.land x m = x := by
        apply congrArg UInt256.mk
        apply Fin.ext
        change (x.toNat &&& m.toNat)%UInt256.size = x.toNat
        have small : x.toNat < UInt256.size := x.val.isLt
        rw [bitwise,Nat.mod_eq_of_lt small]
      simp [Expr.eval,Word.binary,actual,same]
  | ref | unary | binary | ternary | sampledUnary | sampledHash => simp [boundedMask] at checked

theorem maskUnder_sound (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (left right : Expr) :
    (maskUnder facts left right).eval env = (Expr.binary 0x16 left right).eval env := by
  unfold maskUnder
  split
  · rename_i checked
    exact (boundedMask_and valid checked).symm
  · split
    · rename_i checked
      rw [← boundedMask_and valid checked]
      cases a : left.eval env <;> cases b : right.eval env <;>
        simp [Expr.eval,Word.binary,a,b]
      rename_i x y
      apply congrArg UInt256.mk
      apply Fin.ext
      change (y.toNat &&& x.toNat)%UInt256.size = (x.toNat &&& y.toNat)%UInt256.size
      rw [Nat.and_comm]
    · exact Expr.eval_foldBinary env _ _ _

end Decompiler.MemoryBytes
