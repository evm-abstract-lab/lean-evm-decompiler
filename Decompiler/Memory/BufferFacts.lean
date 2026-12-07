import EvmSemantics.Data.UInt256

namespace Decompiler.MemoryBuffer
open EvmSemantics

/-- These arithmetic facts explain the checked tail-word recovery. They are
    deliberately not advertised as a concrete simulation theorem for the
    entire recognizer or for the printed text. -/
theorem tail_mask (len : UInt256) :
    (UInt256.land len 31).toNat = len.toNat % 32 := by
  change (len.toNat &&& 31) % UInt256.size = len.toNat % 32
  have h := Nat.and_two_pow_sub_one_eq_mod len.toNat 5
  change len.toNat &&& 31 = len.toNat % 32 at h
  rw [h]
  apply Nat.mod_eq_of_lt
  have := Nat.mod_lt len.toNat (by decide : 0 < 32)
  unfold UInt256.size
  omega

theorem nonempty_tail {len : Nat} (partial_ : len % 32 ≠ 0) : 0 < len := by omega

theorem last_index {len index : Nat}
    (aligned : index % 32 = 0) (inside : index < len)
    (exits : len ≤ index+32) (partial_ : len % 32 ≠ 0) :
    index = len-len%32 := by omega

/-- Very large lengths may make the loop run forever after wrapping its
    counter. Reaching the tail excludes that case: an exiting increment of
    an index strictly below len cannot itself wrap. No artificial bound on
    the input length or available gas is assumed. -/
theorem exiting_increment_no_wrap (index len : UInt256)
    (inside : index.toNat < len.toNat)
    (exits : len.toNat ≤ (UInt256.add index 32).toNat) :
    index.toNat+32 < UInt256.size := by
  change len.toNat ≤ (index.toNat+32)%UInt256.size at exits
  have hi := index.val.isLt
  have hl := len.val.isLt
  change index.toNat < UInt256.size at hi
  change len.toNat < UInt256.size at hl
  unfold UInt256.size at *
  omega

/-- Destination addresses may wrap. The tail address is still the address
    of the last copied word, because both expressions use EVM word arithmetic. -/
theorem tail_address (dst len : UInt256) :
    UInt256.sub (UInt256.add dst len) (UInt256.ofNat (len.toNat%32)) =
      UInt256.add dst (UInt256.ofNat (len.toNat-len.toNat%32)) := by
  change UInt256.mk _ = UInt256.mk _
  congr 1
  apply Fin.ext
  change (UInt256.size - (len.toNat%32)%UInt256.size +
      (dst.toNat+len.toNat)%UInt256.size)%UInt256.size =
    (dst.toNat + (len.toNat-len.toNat%32)%UInt256.size)%UInt256.size
  have hd := dst.val.isLt
  have hl := len.val.isLt
  change dst.toNat < UInt256.size at hd
  change len.toNat < UInt256.size at hl
  unfold UInt256.size at *
  omega

end Decompiler.MemoryBuffer
