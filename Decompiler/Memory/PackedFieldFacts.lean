import Decompiler.Memory.PackedHash

namespace Decompiler.MemoryPresentation.PackedHash

open EvmSemantics SSA

private theorem shifted_nat (v : UInt256) (w : Nat) (lo : 0 < w) (hi : w ≤ 32) :
    (UInt256.shiftLeft v (UInt256.ofNat (shiftCount w))).toNat = (v.toNat <<< shiftCount w) % 2^256 := by
  have k : shiftCount w < 256 := by unfold shiftCount; omega
  have fit : shiftCount w < UInt256.size := Nat.lt_trans k (by decide)
  have asNat : (UInt256.ofNat (shiftCount w)).toNat = shiftCount w := Nat.mod_eq_of_lt fit
  simp only [UInt256.shiftLeft,asNat,ite_eq_right (Nat.not_le.mpr k)]
  change _ % _ % _ = _
  rw [Nat.mod_mod]; rfl

private theorem mask_bits (v : UInt256) (w : Nat) (lo : 0 < w) (hi : w ≤ 32) (env : Ref → UInt256)
    (ref : Ref) (value : env ref = v) (mask : Option Bool) :
    ((Operand.shifted ref w mask).eval env).toNat = (v.toNat <<< shiftCount w) % 2^256 := by
  subst v
  let k := shiftCount w
  have gap : k+8*w = 256 := by dsimp [k,shiftCount]; omega
  have same (a : Nat) : (((2^(8*w)-1) <<< k) % 2^256 &&& ((a <<< k) % 2^256)) % 2^256 = (a <<< k) % 2^256 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
    by_cases top : i < 256
    · by_cases bot : k ≤ i
      · have inWidth : i-k < 8*w := by omega
        simp [top,bot,inWidth]
      · simp [top,bot]
    · simp [top]
  cases mask with
  | none => exact shifted_nat _ _ lo hi
  | some side =>
    cases side with
    | true =>
      change (((fieldMask w).toNat &&& (UInt256.shiftLeft (env ref) _).toNat) % UInt256.size) = _
      rw [shifted_nat _ _ lo hi]
      exact same _
    | false =>
      change (((UInt256.shiftLeft (env ref) _).toNat &&& (fieldMask w).toNat) % UInt256.size) = _
      rw [shifted_nat _ _ lo hi,Nat.and_comm]
      exact same _

/-- Taking the first w bytes of the left-aligned source word selects exactly
    the low w big-endian bytes of the original integer. At width 20 this is
    the packed encoding of address(x), including truncation of high bits. -/
theorem shifted_prefix (env : Ref → UInt256) (ref : Ref) (w : Nat) (mask : Option Bool)
    (lo : 0 < w) (hi : w ≤ 32) {i : Nat} (inside : i < w) :
    (IR.be32 ((Operand.shifted ref w mask).eval env))[i]?.getD 0 =
      (IR.be32 (env ref))[32-w+i]?.getD 0 := by
  rw [Proof.Memory.be32_byte _ _ (by omega),Proof.Memory.be32_byte _ _ (by omega),
    mask_bits _ w lo hi env ref rfl mask]
  apply congrArg UInt8.ofNat
  change (((env ref).toNat <<< shiftCount w) % 2^256 / (2^8)^(31-i)) % 2^8 =
    ((env ref).toNat / (2^8)^(31-(32-w+i))) % 2^8
  simp only [← Nat.pow_mul]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_shiftLeft]
  by_cases inByte : j < 8
  · have top : j+8*(31-i) < 256 := by omega
    have bot : shiftCount w ≤ j+8*(31-i) := by unfold shiftCount; omega
    have idx : j+8*(31-i)-shiftCount w = j+8*(31-(32-w+i)) := by unfold shiftCount; omega
    simp [inByte,top,bot,idx]
  · simp [inByte]

theorem shifted_suffix (env : Ref → UInt256) (ref : Ref) (w : Nat) (mask : Option Bool)
    (lo : 0 < w) (hi : w ≤ 32) {i : Nat} (past : w ≤ i) (inside : i < 32) :
    (IR.be32 ((Operand.shifted ref w mask).eval env))[i]?.getD 0 = 0 := by
  rw [Proof.Memory.be32_byte _ _ inside,mask_bits _ w lo hi env ref rfl mask]
  change UInt8.ofNat ((((env ref).toNat <<< shiftCount w) % 2^256 / (2^8)^(31-i)) % 2^8) = UInt8.ofNat 0
  apply congrArg UInt8.ofNat
  rw [← Nat.pow_mul]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_shiftLeft,Nat.zero_testBit]
  by_cases inByte : j < 8
  · have low : ¬ shiftCount w ≤ j+8*(31-i) := by unfold shiftCount; omega
    simp [inByte,low]
  · simp [inByte]

end Decompiler.MemoryPresentation.PackedHash
