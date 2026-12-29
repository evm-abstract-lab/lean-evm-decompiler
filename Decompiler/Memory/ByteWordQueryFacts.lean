import Decompiler.Memory.ByteFacts
import Decompiler.Memory.ByteScatterFacts
import Decompiler.Memory.BufferFacts

namespace Decompiler.MemoryBytes

open EvmSemantics

namespace WordRunQuery

/-- A partial final word exists exactly one rounded word before the end.
    The nonzero remainder is essential: an aligned length points past the
    last copied word when used in `(destination+length)-(length&31)`. -/
theorem partial_offset (length : Nat) (partial_ : length%32 ≠ 0) :
    length-length%32 = 32*((length+31)/32-1) := by omega

theorem partial_count_positive (length : Nat) (partial_ : length%32 ≠ 0) :
    0 < (length+31)/32 := by omega

/-- This equality uses the real UInt256 ADD/SUB and bit mask. Destination
    arithmetic is allowed to wrap; only the byte index within the captured
    source is interpreted as a natural number. -/
theorem tail_address_last (destination length : UInt256)
    (partial_ : length.toNat%32 ≠ 0) :
    (UInt256.sub (UInt256.add destination length) (UInt256.land length 31)).toNat =
      (destination.toNat+32*((length.toNat+31)/32-1))%UInt256.size := by
  have remainderBound : length.toNat%32 < UInt256.size := by
    have small := Nat.mod_lt length.toNat (by decide : 0 < 32)
    have large : 32 < UInt256.size := by decide
    omega
  have mask : UInt256.land length 31 = UInt256.ofNat (length.toNat%32) := by
    change UInt256.mk _ = UInt256.mk _
    congr 1
    apply Fin.ext
    change (UInt256.land length 31).toNat = (length.toNat%32)%UInt256.size
    rw [MemoryBuffer.tail_mask,Nat.mod_eq_of_lt remainderBound]
  rw [mask,MemoryBuffer.tail_address]
  have offsetBound : length.toNat-length.toNat%32 < UInt256.size := by
    have limit := length.val.isLt
    change length.toNat < UInt256.size at limit
    omega
  change (destination.toNat+(length.toNat-length.toNat%32)%UInt256.size)%UInt256.size = _
  rw [Nat.mod_eq_of_lt offsetBound,partial_offset length.toNat partial_]

/-- EVM stack order may put the literal mask or length on the other side of
    these commutative operations; the query checker accepts both orders. -/
theorem tail_address_last_swapped (destination length : UInt256)
    (partial_ : length.toNat%32 ≠ 0) :
    (UInt256.sub (UInt256.add length destination) (UInt256.land 31 length)).toNat =
      (destination.toNat+32*((length.toNat+31)/32-1))%UInt256.size := by
  have addition : UInt256.add length destination = UInt256.add destination length := by
    change UInt256.mk _ = UInt256.mk _
    congr 1
    apply Fin.ext
    change (length.toNat+destination.toNat)%UInt256.size =
      (destination.toNat+length.toNat)%UInt256.size
    rw [Nat.add_comm]
  have masking : UInt256.land 31 length = UInt256.land length 31 := by
    change UInt256.mk _ = UInt256.mk _
    congr 1
    apply Fin.ext
    change (31 &&& length.toNat)%UInt256.size = (length.toNat &&& 31)%UInt256.size
    rw [Nat.and_comm]
  rw [addition,masking]
  exact tail_address_last destination length partial_

/-- A complete queried word can be taken directly from its captured source
    even when its start wraps or the last natural byte exceeds 2^256-1.
    At most one address period makes the word's source index unambiguous. -/
theorem image_word_slice (previous data : Sequence) (start count index : Nat)
    (size : data.size = 32*count) (singlePeriod : 32*count ≤ UInt256.size)
    (inside : index < count) :
    ((previous.imageWrite start true data).slice ((start+32*index)%UInt256.size) 32).Equivalent
      (data.slice (32*index) 32) := by
  refine ⟨rfl,?_⟩
  intro byte
  by_cases inWord : byte < 32
  · rw [Sequence.slice_at inWord,Sequence.slice_at inWord,
      Sequence.imageWrite_words previous data start count _ size singlePeriod]
    exact generatedWordsAlong_scatter_at previous.at (fun k b => data.at (32*k+b))
      UInt256.size start count index byte (by decide) (by decide) singlePeriod inside inWord
  · simp only [Sequence.slice,Sequence.at,inWord,ite_false]

/-- The constant-query candidate computes a modular displacement, not a
    natural subtraction that would reject a correctly wrapped destination. -/
theorem modular_offset_address (modulus start query : Nat)
    (positive : 0 < modulus) (startBound : start < modulus) (queryBound : query < modulus) :
    (start+(query+modulus-start)%modulus)%modulus = query := by
  by_cases after : start ≤ query
  · have form : query+modulus-start = query-start+modulus := by omega
    have small : query-start < modulus := by omega
    rw [form,Nat.add_mod_right,Nat.mod_eq_of_lt small]
    have cancellation : start+(query-start) = query := by omega
    rw [cancellation,Nat.mod_eq_of_lt queryBound]
  · have small : query+modulus-start < modulus := by omega
    rw [Nat.mod_eq_of_lt small]
    have cancellation : start+(query+modulus-start) = query+modulus := by omega
    rw [cancellation,Nat.add_mod_right,Nat.mod_eq_of_lt queryBound]

theorem image_modular_word_slice (previous data : Sequence) (start query width : Nat)
    (startBound : start < UInt256.size) (queryBound : query < UInt256.size)
    (size : data.size = width) (whole : width%32 = 0) (singlePeriod : width ≤ UInt256.size)
    (aligned : ((query+UInt256.size-start)%UInt256.size)%32 = 0)
    (inside : (query+UInt256.size-start)%UInt256.size+32 ≤ width) :
    ((previous.imageWrite start true data).slice query 32).Equivalent
      (data.slice ((query+UInt256.size-start)%UInt256.size) 32) := by
  let offset := (query+UInt256.size-start)%UInt256.size
  have offsetWords : 32*(offset/32) = offset := by dsimp [offset]; omega
  have sizeWords : data.size = 32*(width/32) := by omega
  have period : 32*(width/32) ≤ UInt256.size := by omega
  have indexBound : offset/32 < width/32 := by dsimp [offset]; omega
  have location : (start+32*(offset/32))%UInt256.size = query := by
    rw [offsetWords]
    exact modular_offset_address UInt256.size start query (by decide) startBound queryBound
  have result := image_word_slice previous data start (width/32) (offset/32)
    sizeWords period indexBound
  rw [location,offsetWords] at result
  exact result

/-- Byte-result bridge for the partial-tail query used by the frontend.
    It requires the exact rounded source length and the partial-word fact;
    it does not assert source availability, CFG matching, or gas behavior. -/
theorem image_partial_tail (previous data : Sequence) (destination length : UInt256)
    (partial_ : length.toNat%32 ≠ 0)
    (size : data.size = 32*((length.toNat+31)/32))
    (singlePeriod : 32*((length.toNat+31)/32) ≤ UInt256.size) :
    ((previous.imageWrite destination.toNat true data).slice
      (UInt256.sub (UInt256.add destination length) (UInt256.land length 31)).toNat 32).Equivalent
      (data.slice (32*((length.toNat+31)/32-1)) 32) := by
  rw [tail_address_last destination length partial_]
  apply image_word_slice previous data destination.toNat ((length.toNat+31)/32)
    (((length.toNat+31)/32)-1) size singlePeriod
  have positive := partial_count_positive length.toNat partial_
  omega

/-- The renderer's returned offset is still an EVM word subtraction. The
    nonempty, bounded run makes it coincide with the natural last-word index. -/
theorem last_offset_word (count : Nat) (positive : 0 < count)
    (fits : 32*count < UInt256.size) :
    (UInt256.sub (UInt256.ofNat (32*count)) 32).toNat = 32*(count-1) := by
  change (UInt256.size-32+(32*count)%UInt256.size)%UInt256.size = _
  rw [Nat.mod_eq_of_lt fits]
  have offset : UInt256.size-32+32*count = UInt256.size+32*(count-1) := by
    have large : 32 ≤ UInt256.size := by decide
    omega
  rw [offset,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

end WordRunQuery
end Decompiler.MemoryBytes
