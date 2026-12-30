import EvmLang.Check

namespace Decompiler.High.WordAlignment
open EvmSemantics

theorem add_comm (a b : UInt256) : UInt256.add a b = UInt256.add b a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat + b.toNat) % UInt256.size = (b.toNat + a.toNat) % UInt256.size
  rw [Nat.add_comm]

theorem clearLowFive (x : UInt256) :
    UInt256.land (UInt256.lnot 31) x = UInt256.mul (UInt256.div x 32) 32 := by
  let mask := (UInt256.lnot 31).toNat
  have lower : (mask &&& x.toNat) % 2^5 = 0 := by
    rw [Nat.and_mod_two_pow,show mask % 2^5 = 0 by decide,Nat.zero_and]
  have upper : (mask &&& x.toNat) / 2^5 = x.toNat / 32 := by
    rw [Nat.and_div_two_pow,show mask / 2^5 = 2^251-1 by decide,Nat.and_comm,
      Nat.and_two_pow_sub_one_of_lt_two_pow]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^5)).mpr x.val.isLt
  have shape : mask &&& x.toNat = x.toNat / 32 * 32 := by
    have split := Nat.mod_add_div (mask &&& x.toNat) (2^5)
    rw [lower,upper,Nat.zero_add,Nat.mul_comm] at split
    exact split.symm
  apply congrArg UInt256.mk
  apply Fin.ext
  change (mask &&& x.toNat)%UInt256.size = (x.toNat / 32 * 32)%UInt256.size
  rw [shape]

end Decompiler.High.WordAlignment
