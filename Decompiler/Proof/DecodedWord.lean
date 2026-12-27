import Decompiler.Proof.Bytes

namespace Decompiler.Proof.Memory
open EvmSemantics

/-! A 32-byte read is lossless when decoded to UInt256 and encoded again.
The inverse direction matters here: the existing decode_be32 theorem alone
would only justify reading a word already known to come from a store. -/

private def decodeLE (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte tail => byte.toNat + 256*tail) 0

private theorem decodeLE_lt (bytes : List UInt8) :
    decodeLE bytes < 256^bytes.length := by
  induction bytes with
  | nil => simp [decodeLE]
  | cons byte tail ih =>
    have bound := byte.toNat_lt
    simp only [decodeLE,List.foldr_cons,List.length_cons,Nat.pow_succ] at *
    omega

private theorem decodeLE_injective {left right : List UInt8}
    (length : left.length = right.length) (same : decodeLE left = decodeLE right) :
    left = right := by
  induction left generalizing right with
  | nil => simpa using length.symm
  | cons byte tail ih =>
    cases right with
    | nil => simp at length
    | cons other rest =>
      have lb := byte.toNat_lt
      have rb := other.toNat_lt
      simp only [decodeLE,List.foldr_cons] at same
      have head : byte.toNat = other.toNat := by omega
      have next : decodeLE tail = decodeLE rest := by
        change tail.foldr (fun byte tail => byte.toNat + 256*tail) 0 =
          rest.foldr (fun byte tail => byte.toNat + 256*tail) 0
        omega
      have heads := UInt8.toNat.inj head
      have tails := ih (by simpa using length) next
      simp [heads,tails]

private theorem decodeLE_reverse (bytes : ByteArray) :
    decodeLE bytes.data.toList.reverse = Data.Bytes.bytesToBigEndianNat bytes := by
  simp [decodeLE,Data.Bytes.bytesToBigEndianNat,Proof.Memory.list_eq,
    List.foldr_reverse,Nat.add_comm,Nat.mul_comm]

private theorem decode32_injective {left right : ByteArray}
    (leftSize : left.size = 32) (rightSize : right.size = 32)
    (same : UInt256.ofNat (Data.Bytes.bytesToBigEndianNat left) =
      UInt256.ofNat (Data.Bytes.bytesToBigEndianNat right)) : left = right := by
  have leftBound : Data.Bytes.bytesToBigEndianNat left < UInt256.size := by
    rw [← decodeLE_reverse]
    have := decodeLE_lt left.data.toList.reverse
    simpa [leftSize,UInt256.size] using this
  have rightBound : Data.Bytes.bytesToBigEndianNat right < UInt256.size := by
    rw [← decodeLE_reverse]
    have := decodeLE_lt right.data.toList.reverse
    simpa [rightSize,UInt256.size] using this
  have decoded := congrArg UInt256.toNat same
  change Data.Bytes.bytesToBigEndianNat left % UInt256.size =
    Data.Bytes.bytesToBigEndianNat right % UInt256.size at decoded
  rw [Nat.mod_eq_of_lt leftBound,Nat.mod_eq_of_lt rightBound] at decoded
  have reversed := decodeLE_injective
    (left := left.data.toList.reverse) (right := right.data.toList.reverse)
    (by simp [leftSize,rightSize]) (by simpa [decodeLE_reverse] using decoded)
  have lists := List.reverse_inj.mp reversed
  have arrays := Array.toList_inj.mp lists
  exact ByteArray.ext arrays

/-- Encoding the actual MLOAD result reconstructs all 32 padded memory bytes,
    including reads crossing or entirely beyond the current allocation. -/
theorem be32_readWord (memory : ByteArray) (offset : Nat) :
    IR.be32 (MachineState.readWord memory offset) =
      MachineState.readPadded memory offset 32 := by
  apply decode32_injective (Proof.Memory.be32_size _) (Proof.Memory.read_size ..)
  exact Proof.Memory.decode_be32 _

end Decompiler.Proof.Memory
