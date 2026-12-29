import Decompiler.Memory.ByteNormalizeFacts
import Decompiler.Memory.ByteWordQueryFacts

namespace Decompiler.Reading.ByteCanonical

open EvmSemantics MemoryBytes

/-- A byte mask keeping exactly the first `kept` big-endian bytes.  This
    natural definition is also meaningful at both endpoints, zero and 32. -/
def prefixMask (kept : Nat) : UInt256 :=
  UInt256.ofNat (UInt256.size - 256 ^ (32-kept))

private theorem pow_byte (n : Nat) : 256 ^ n = 2 ^ (8*n) := by
  rw [show 256 = 2^8 by decide, ← Nat.pow_mul]

private theorem mask_testBit (kept bit : Nat) (bound : kept ≤ 32) :
    (UInt256.size - 256 ^ (32-kept)).testBit bit =
      (decide (bit < 256) && !decide (bit < 8*(32-kept))) := by
  rw [pow_byte]
  have positive : 0 < 2^(8*(32-kept)) := Nat.two_pow_pos _
  have below : 2^(8*(32-kept)) ≤ 2^256 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have smaller : 2^(8*(32-kept))-1 < 2^256 := by omega
  have split : 2^(8*(32-kept))-1+1 = 2^(8*(32-kept)) := by omega
  have h := Nat.testBit_two_pow_sub_succ smaller bit
  rw [split,Nat.testBit_two_pow_sub_one] at h
  exact h

private theorem prefixMask_nat (kept : Nat) (_bound : kept ≤ 32) :
    (prefixMask kept).toNat = UInt256.size - 256^(32-kept) := by
  have positive : 0 < 256^(32-kept) := Nat.pow_pos (by decide)
  have modulus : 0 < UInt256.size := by decide
  change (UInt256.size - 256^(32-kept)) % UInt256.size = _
  apply Nat.mod_eq_of_lt
  omega

private theorem mask_byte (word : UInt256) (kept index : Nat)
    (keptBound : kept ≤ 32) (indexBound : index < 32) :
    ((UInt256.land word (prefixMask kept)).toNat / 256^(31-index)) % 256 =
      if index < kept then (word.toNat / 256^(31-index)) % 256 else 0 := by
  have small : word.toNat &&& (prefixMask kept).toNat < UInt256.size :=
    Nat.lt_of_le_of_lt Nat.and_le_left word.val.isLt
  change (((word.toNat &&& (prefixMask kept).toNat) % UInt256.size) /
    256^(31-index)) % 256 = _
  rw [Nat.mod_eq_of_lt small,prefixMask_nat kept keptBound]
  simp only [pow_byte (31-index)]
  change ((word.toNat &&& (UInt256.size - 256^(32-kept))) / 2^(8*(31-index))) % 2^8 =
    if index < kept then (word.toNat / 2^(8*(31-index))) % 2^8 else 0
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_and,
    mask_testBit kept _ keptBound]
  by_cases before : index < kept
  · rw [ite_eq_left before]
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
    by_cases inside : bit < 8
    · have high : bit + 8*(31-index) < 256 := by omega
      have keptBit : ¬bit + 8*(31-index) < 8*(32-kept) := by omega
      simp [inside,high,keptBit]
    · simp [inside]
  · rw [ite_eq_right before]
    by_cases inside : bit < 8
    · have dropped : bit + 8*(31-index) < 8*(32-kept) := by omega
      simp [inside,dropped]
    · simp [inside]

/-- AND with a high-byte mask keeps the prefix and zeroes the suffix.  No
    cleanliness assumption is made about the input word or its padding. -/
theorem prefixMask_byte (word : UInt256) (kept index : Nat)
    (keptBound : kept ≤ 32) (indexBound : index < 32) :
    (IR.be32 (UInt256.land word (prefixMask kept)))[index]?.getD 0 =
      if index < kept then (IR.be32 word)[index]?.getD 0 else 0 := by
  rw [Proof.Memory.be32_byte _ _ indexBound,mask_byte word kept index keptBound indexBound]
  split
  · rw [Proof.Memory.be32_byte _ _ indexBound]
  · rfl

/-- The masked word is exactly a prefix slice followed by zero bytes.
    This includes a wholly cleared word and an unchanged full word. -/
theorem prefixMask_sequence (word : UInt256) (kept : Nat) (bound : kept ≤ 32) :
    (Sequence.ofBytes (IR.be32 (UInt256.land word (prefixMask kept)))).Equivalent
      (((Sequence.ofBytes (IR.be32 word)).slice 0 kept).concat
        (Sequence.zero (32-kept))) := by
  constructor
  · simp only [Sequence.ofBytes,Proof.Memory.be32_size,Sequence.concat,Sequence.slice,
      Sequence.zero]
    omega
  · intro index
    by_cases inside : index < 32
    · rw [Sequence.ofBytes_at,prefixMask_byte word kept index bound inside]
      by_cases before : index < kept
      · rw [ite_eq_left before,Sequence.concat_left before,Sequence.slice_at before]
        simp only [Nat.zero_add,Sequence.ofBytes_at]
      · rw [ite_eq_right before,Sequence.concat_right (by change kept ≤ index; omega)
          (by change index < kept+(32-kept); omega)]
        exact (Sequence.zero_at _ _).symm
    · have sizeRight : kept+(32-kept)=32 := by omega
      simp [Sequence.at,Sequence.ofBytes,Proof.Memory.be32_size,Sequence.concat,
        Sequence.slice,Sequence.zero,sizeRight,inside]

/-- The common EVM tail-clearing expression.  Keeping this executable word
    expression in the bridge ensures the rewrite is about EXP/SUB/NOT, not
    merely about an independently invented mathematical mask. -/
def tailMask (kept : UInt256) : UInt256 :=
  UInt256.lnot (UInt256.sub (UInt256.expFast 256 (UInt256.sub 32 kept)) 1)

theorem sub32_nat (kept : UInt256) (bound : kept.toNat ≤ 32) :
    (UInt256.sub 32 kept).toNat = 32-kept.toNat := by
  change (UInt256.size-kept.toNat+32)%UInt256.size = 32-kept.toNat
  have modulus : 32 < UInt256.size := by decide
  have form : UInt256.size-kept.toNat+32 = UInt256.size+(32-kept.toNat) := by omega
  rw [form,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

/-- The executable EVM mask has the same byte interpretation, including
    `kept=0`, where EXP wraps to zero and SUB wraps to the all-ones word. -/
theorem tailMask_eq (kept : UInt256) (bound : kept.toNat ≤ 32) :
    tailMask kept = prefixMask kept.toNat := by
  unfold tailMask
  rw [UInt256.expFast_eq_exp]
  apply congrArg UInt256.mk
  apply Fin.ext
  change (UInt256.size-1-
      ((UInt256.size-1+(256^((UInt256.sub 32 kept).toNat)%UInt256.size)%UInt256.size)%UInt256.size))%
      UInt256.size = (UInt256.size-256^(32-kept.toNat))%UInt256.size
  rw [sub32_nat kept bound]
  by_cases zero : kept.toNat = 0
  · simp only [zero,Nat.sub_zero]
    change (UInt256.size-1-((UInt256.size-1+(UInt256.size%UInt256.size)%UInt256.size)%UInt256.size))%
      UInt256.size = (UInt256.size-UInt256.size)%UInt256.size
    have modulus : 0 < UInt256.size := by decide
    simp only [Nat.mod_self,Nat.zero_mod,Nat.add_zero,Nat.sub_self]
    rw [Nat.mod_eq_of_lt (by omega : UInt256.size-1 < UInt256.size)]
    simp
  · have exponent : 8*(32-kept.toNat) < 256 := by omega
    have power : 256^(32-kept.toNat) < UInt256.size := by
      rw [pow_byte]
      exact Nat.pow_lt_pow_right (by decide) exponent
    have positive : 0 < 256^(32-kept.toNat) := Nat.pow_pos (by decide)
    rw [Nat.mod_eq_of_lt power,Nat.mod_eq_of_lt power]
    have modulus : 0 < UInt256.size := by decide
    have form : UInt256.size-1+256^(32-kept.toNat) =
        UInt256.size+(256^(32-kept.toNat)-1) := by omega
    rw [form,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 256^(32-kept.toNat)-1 < UInt256.size)]
    congr 1
    omega

/-- The actual tail-mask expression is a byte-prefix operation, independent
    of the storage encoding that supplied the word. -/
theorem tailMask_sequence (word kept : UInt256) (bound : kept.toNat ≤ 32) :
    (Sequence.ofBytes (IR.be32 (UInt256.land word (tailMask kept)))).Equivalent
      (((Sequence.ofBytes (IR.be32 word)).slice 0 kept.toNat).concat
        (Sequence.zero (32-kept.toNat))) := by
  rw [tailMask_eq kept bound]
  exact prefixMask_sequence word kept.toNat bound

end Decompiler.Reading.ByteCanonical
