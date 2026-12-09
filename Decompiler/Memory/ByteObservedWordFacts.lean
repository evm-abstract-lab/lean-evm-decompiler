import Decompiler.Memory.ByteObservedWord
import Decompiler.Memory.ByteFacts

namespace Decompiler.MemoryBytes.ByteObservedWord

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

theorem word_resolves {env : Environment} {memory : ByteArray} {observed : Expr}
    {offset : Nat}
    (sample : observed.eval env.words = some (MachineState.readWord memory offset)) :
    (Value.word observed).Resolves env memory offset 32 := by
  refine ⟨Sequence.ofBytes (IR.be32 (MachineState.readWord memory offset)),?_,?_,?_⟩
  · simp [Value.eval,sample]
  · simp [Sequence.ofBytes]
  · intro i inside
    have hi : i < 32 := by simpa [Sequence.ofBytes] using inside
    rw [Sequence.ofBytes_at,be32_readWord,Proof.Memory.read_byte _ _ _ _ hi]

/-- Reading only adds knowledge. Every retained old segment still describes
    the same concrete memory; overlapping windows need no erasure or alias
    premise. The environment is the one after binding the actual sample. -/
theorem remember_sound {env : Environment} {memory : ByteArray} {heap : Heap}
    (known : heap.Holds env memory) {point observed : Expr} {address : UInt256}
    (position : point.eval env.words = some address)
    (sample : observed.eval env.words = some (MachineState.readWord memory address.toNat)) :
    (remember heap point observed).Holds env memory := by
  intro segment member
  have selected := List.mem_of_mem_take member
  rcases List.mem_cons.mp selected with fresh | old
  · subst segment
    exact ⟨address,32,position,rfl,word_resolves sample⟩
  · exact known segment old

/-- The fixed reference machine charges expansion before MLOAD and changes
    only the active-word mark and gas. MLOAD itself leaves byte storage
    unchanged; all out-of-allocation bytes were already interpreted as zero.
    Thus the actual successful operation satisfies the observation rule. -/
theorem remember_mload_sound {env : Environment} {machine : MachineState}
    {heap : Heap} (known : heap.Holds env machine.memory)
    {point observed : Expr} {address : UInt256}
    (position : point.eval env.words = some address)
    (sample : observed.eval env.words = some (machine.mload address).1) :
    (remember heap point observed).Holds env (machine.mload address).2.memory := by
  exact remember_sound known position sample

/-- Materializing previously implicit zero bytes cannot invalidate an
    observation. This also covers backends that physically grow memory when
    charging expansion, unlike the fixed reference machine's lazy storage. -/
theorem zeroPadding_byte (memory : ByteArray) (count point : Nat) :
    (memory ++ ByteArray.mk (Array.replicate count 0))[point]?.getD 0 =
      memory[point]?.getD 0 := by
  by_cases old : point < memory.size
  · have covered : point < (memory ++ ByteArray.mk (Array.replicate count 0)).size := by
      rw [ByteArray.size_append]
      change point < memory.size + (Array.replicate count (0 : UInt8)).size
      rw [Array.size_replicate]
      omega
    rw [getElem?_pos (memory ++ ByteArray.mk (Array.replicate count 0)) point covered,
      getElem?_pos memory point old]
    simp [ByteArray.getElem_append_left old]
  · rw [getElem?_neg memory point old]
    by_cases covered : point < (memory ++ ByteArray.mk (Array.replicate count 0)).size
    · rw [getElem?_pos (memory ++ ByteArray.mk (Array.replicate count 0)) point covered,
        ByteArray.getElem_append_right (by omega)]
      simp [ByteArray.getElem_eq_getElem_data]
    · rw [getElem?_neg (memory ++ ByteArray.mk (Array.replicate count 0)) point covered]

theorem remember_zeroPadding_sound {env : Environment} {memory : ByteArray}
    {heap : Heap} (known : heap.Holds env memory) {point observed : Expr}
    {address : UInt256} (position : point.eval env.words = some address)
    (sample : observed.eval env.words = some (MachineState.readWord memory address.toNat))
    (count : Nat) :
    (remember heap point observed).Holds env
      (memory ++ ByteArray.mk (Array.replicate count 0)) := by
  intro segment included
  obtain ⟨start,size,hp,hn,sequence,evaluated,extent,contents⟩ :=
    remember_sound known position sample segment included
  refine ⟨start,size,hp,hn,sequence,evaluated,extent,?_⟩
  intro i inside
  rw [zeroPadding_byte]
  exact contents i inside

end Decompiler.MemoryBytes.ByteObservedWord
