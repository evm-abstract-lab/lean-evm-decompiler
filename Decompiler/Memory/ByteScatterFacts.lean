import Decompiler.Memory.ByteValue
import Decompiler.Memory.ByteCopyFacts

namespace Decompiler.MemoryBytes

/-- With at most one full period, each emitted word has a unique start. This
    covers the admitted loop summaries, whose source span fits the word space.
    Bytes of a word may still lie above the modulus when its start is unaligned. -/
theorem wordScatterIndex_at_word (modulus start count k byte : Nat)
    (positive : 0 < modulus) (aligned : modulus % 32 = 0)
    (singlePeriod : 32*count ≤ modulus) (inside : k < count) (inWord : byte < 32) :
    wordScatterIndex modulus start (32*count) (((start+32*k)%modulus)+byte) =
      some (32*k+byte) := by
  let first := start % modulus
  have firstBound : first < modulus := Nat.mod_lt start positive
  have indexBound : 32*k < modulus := by omega
  have periodBound : count ≤ modulus/32 := by omega
  have atBound : (first+32*k)%modulus < modulus := Nat.mod_lt _ positive
  have sameStart : (start+32*k)%modulus = (first+32*k)%modulus := by
    simp [first]
  have phase : ((first+32*k)%modulus)%32 = first%32 := by
    by_cases wraps : modulus ≤ first+32*k
    · have after : first+32*k-modulus < modulus := by omega
      rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt after]
      omega
    · rw [Nat.mod_eq_of_lt (show first+32*k < modulus from by omega)]
      omega
  have inverse : (((first+32*k)%modulus)+modulus-first)%modulus = 32*k := by
    by_cases wraps : modulus ≤ first+32*k
    · have after : first+32*k-modulus < modulus := by omega
      rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt after]
      have cancel : first+32*k-modulus+modulus-first = 32*k := by omega
      rw [cancel,Nat.mod_eq_of_lt indexBound]
    · rw [Nat.mod_eq_of_lt (show first+32*k < modulus from by omega)]
      have cancel : first+32*k+modulus-first = 32*k+modulus := by omega
      rw [cancel,Nat.add_mod_right,Nat.mod_eq_of_lt indexBound]
  have offsetBound : first%32 ≤ (first+32*k)%modulus+byte := by omega
  have wordStart : first%32+32*((((first+32*k)%modulus)+byte-first%32)/32) =
      (first+32*k)%modulus := by omega
  have lastRound : (count-1-k)/(modulus/32) = 0 :=
    Nat.div_eq_of_lt (by omega)
  have firstEq : start%modulus = first := rfl
  rw [sameStart]
  simp [wordScatterIndex,guard,positive,aligned,firstEq,offsetBound,wordStart,atBound,
    inverse,inside,lastRound]

/-- Conversely, every selected byte belongs to an actual emitted word. The
    arithmetic includes the high natural bytes of an unaligned final word. -/
theorem wordScatterIndex_some (modulus start count address index : Nat)
    (positive : 0 < modulus) (aligned : modulus % 32 = 0)
    (singlePeriod : 32*count ≤ modulus)
    (hit : wordScatterIndex modulus start (32*count) address = some index) :
    ∃ k byte, k < count ∧ byte < 32 ∧
      address = (start+32*k)%modulus+byte ∧ index = 32*k+byte := by
  let first := start%modulus
  let phase := first%32
  let wordStart := phase+32*((address-phase)/32)
  let delta := (wordStart+modulus-first)%modulus
  let k := delta/32
  have firstEq : start%modulus = first := rfl
  have phaseEq : first%32 = phase := rfl
  have wordStartEq : phase+32*((address-phase)/32) = wordStart := rfl
  have deltaEq : (wordStart+modulus-first)%modulus = delta := rfl
  have kEq : delta/32 = k := rfl
  have firstBound : first < modulus := Nat.mod_lt start positive
  have periodBound : count ≤ modulus/32 := by omega
  by_cases low : phase ≤ address
  · by_cases high : wordStart < modulus
    · by_cases inside : k < count
      · have wordPhase : wordStart%32 = first%32 := by dsimp [wordStart,phase]; omega
        have inverse : delta%32 = 0 ∧ (first+delta)%modulus = wordStart := by
          by_cases after : first ≤ wordStart
          · have expression : wordStart+modulus-first = (wordStart-first)+modulus := by omega
            have difference : wordStart-first < modulus := by omega
            have simplified : delta = wordStart-first := by
              dsimp [delta]
              rw [expression,Nat.add_mod_right,Nat.mod_eq_of_lt difference]
            rw [simplified]
            constructor
            · omega
            · have cancellation : first+(wordStart-first) = wordStart := by omega
              rw [cancellation,Nat.mod_eq_of_lt high]
          · have difference : wordStart+modulus-first < modulus := by omega
            have simplified : delta = wordStart+modulus-first := Nat.mod_eq_of_lt difference
            rw [simplified]
            constructor
            · omega
            · have cancellation : first+(wordStart+modulus-first) = wordStart+modulus := by omega
              rw [cancellation,Nat.add_mod_right,Nat.mod_eq_of_lt high]
        have delta_eq : 32*k = delta := by dsimp [k]; omega
        have source : (start+32*k)%modulus = wordStart := by
          rw [delta_eq]
          simpa [first] using inverse.2
        have byteBound : address-wordStart < 32 := by dsimp [wordStart]; omega
        have begins : wordStart ≤ address := by dsimp [wordStart]; omega
        have lastRound : (count-1-k)/(modulus/32) = 0 := Nat.div_eq_of_lt (by omega)
        have result : index = 32*k+(address-wordStart) := by
          simpa [wordScatterIndex,guard,positive,aligned,firstEq,phaseEq,wordStartEq,
            deltaEq,kEq,low,high,inside,lastRound] using hit.symm
        refine ⟨k,address-wordStart,inside,byteBound,?_,result⟩
        rw [source]
        omega
      · simp [wordScatterIndex,guard,positive,aligned,firstEq,phaseEq,wordStartEq,
          deltaEq,kEq,low,high,inside,failure] at hit
    · simp [wordScatterIndex,guard,positive,aligned,firstEq,phaseEq,wordStartEq,low,high,failure] at hit
  · simp [wordScatterIndex,guard,positive,aligned,firstEq,phaseEq,low,failure] at hit

theorem wordScatterIndex_word_unique (modulus start count k j a b : Nat)
    (positive : 0 < modulus) (aligned : modulus % 32 = 0)
    (singlePeriod : 32*count ≤ modulus) (hk : k < count) (hj : j < count)
    (ha : a < 32) (hb : b < 32)
    (same : (start+32*k)%modulus+a = (start+32*j)%modulus+b) : k = j ∧ a = b := by
  have left := wordScatterIndex_at_word modulus start count k a positive aligned singlePeriod hk ha
  have right := wordScatterIndex_at_word modulus start count j b positive aligned singlePeriod hj hb
  rw [same] at left
  have equal := Option.some.inj (left.symm.trans right)
  omega

theorem generatedWordsAlong_outside (memory : MemoryByteLoops.ByteMemory)
    (destination : Nat → Nat) (wordAt : Nat → Nat → UInt8) (count address : Nat)
    (outside : ∀ k, k < count → address < destination k ∨ destination k+32 ≤ address) :
    MemoryByteLoops.generatedWordsAlong memory destination wordAt count address = memory address := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have miss : ¬(destination n ≤ address ∧ address < destination n+32) := by
      have last := outside n (by omega)
      omega
    simp only [MemoryByteLoops.generatedWordsAlong,MemoryByteLoops.putWord,ite_eq_right miss]
    exact ih (fun k earlier => outside k (by omega))

/-- A byte of an admitted run is written exactly once, even if the run crosses
    the address modulus. Distinct word starts remain distinct natural windows. -/
theorem generatedWordsAlong_scatter_at (memory : MemoryByteLoops.ByteMemory)
    (wordAt : Nat → Nat → UInt8) (modulus start count k byte : Nat)
    (positive : 0 < modulus) (aligned : modulus % 32 = 0)
    (singlePeriod : 32*count ≤ modulus) (inside : k < count) (inWord : byte < 32) :
    MemoryByteLoops.generatedWordsAlong memory (fun i => (start+32*i)%modulus) wordAt count
      ((start+32*k)%modulus+byte) = wordAt k byte := by
  induction count with
  | zero => omega
  | succ n ih =>
    by_cases last : k = n
    · subst k
      have hit : (start+32*n)%modulus ≤ (start+32*n)%modulus+byte ∧
          (start+32*n)%modulus+byte < (start+32*n)%modulus+32 := by omega
      simp only [MemoryByteLoops.generatedWordsAlong,MemoryByteLoops.putWord,ite_eq_left hit]
      congr 1
      omega
    · have prior : k < n := by omega
      have miss : ¬((start+32*n)%modulus ≤ (start+32*k)%modulus+byte ∧
          (start+32*k)%modulus+byte < (start+32*n)%modulus+32) := by
        intro overlap
        let other := (start+32*k)%modulus+byte-(start+32*n)%modulus
        have otherBound : other < 32 := by dsimp [other]; omega
        have same : (start+32*k)%modulus+byte = (start+32*n)%modulus+other := by
          dsimp [other]; omega
        have collision := wordScatterIndex_word_unique modulus start (n+1) k n byte other
          positive aligned singlePeriod inside (by omega) inWord otherBound same
        exact last collision.1
      simp only [MemoryByteLoops.generatedWordsAlong,MemoryByteLoops.putWord,ite_eq_right miss]
      exact ih (by omega) prior

/-- The pure image selector is the sequential last-write semantics of the
    admitted word run. This bridge includes modular starts and the natural
    high bytes beyond 2^256; it does not assume circular byte-addressed RAM. -/
theorem Sequence.imageWrite_words (previous data : Sequence) (start count address : Nat)
    (size : data.size = 32*count) (singlePeriod : 32*count ≤ EvmSemantics.UInt256.size) :
    (previous.imageWrite start true data).at address =
      MemoryByteLoops.generatedWordsAlong previous.at
        (fun k => (start+32*k)%EvmSemantics.UInt256.size)
        (fun k byte => data.at (32*k+byte)) count address := by
  have positive : 0 < EvmSemantics.UInt256.size := by decide
  have aligned : EvmSemantics.UInt256.size%32 = 0 := by decide
  cases found : wordScatterIndex EvmSemantics.UInt256.size start (32*count) address with
  | some index =>
    obtain ⟨k,byte,hk,hbyte,location,indexValue⟩ :=
      wordScatterIndex_some _ _ _ _ _ positive aligned singlePeriod found
    have startBound : (start+32*k)%EvmSemantics.UInt256.size < EvmSemantics.UInt256.size :=
      Nat.mod_lt _ positive
    have inExtent : address < max previous.size (EvmSemantics.UInt256.size+31) := by omega
    have selected : (previous.imageWrite start true data).at address = data.at index := by
      simp [Sequence.imageWrite,Sequence.at,inExtent,size,found]
    rw [selected,location,indexValue]
    symm
    exact generatedWordsAlong_scatter_at previous.at (fun k byte => data.at (32*k+byte))
      _ _ _ _ _ positive aligned singlePeriod hk hbyte
  | none =>
    have unchanged : (previous.imageWrite start true data).at address = previous.at address := by
      by_cases inExtent : address < max previous.size (EvmSemantics.UInt256.size+31)
      · simp [Sequence.imageWrite,Sequence.at,inExtent,size,found]
      · have oldOutside : ¬address < previous.size := by omega
        simp [Sequence.imageWrite,Sequence.at,inExtent,size,oldOutside]
    rw [unchanged]
    symm
    apply generatedWordsAlong_outside
    intro k inside
    by_cases before : address < (start+32*k)%EvmSemantics.UInt256.size
    · exact Or.inl before
    · right
      by_cases outside : (start+32*k)%EvmSemantics.UInt256.size+32 ≤ address
      · exact outside
      · have inWord : address-(start+32*k)%EvmSemantics.UInt256.size < 32 := by omega
        have location : (start+32*k)%EvmSemantics.UInt256.size+
            (address-(start+32*k)%EvmSemantics.UInt256.size) = address := by omega
        have hit := wordScatterIndex_at_word EvmSemantics.UInt256.size start count k
          (address-(start+32*k)%EvmSemantics.UInt256.size) positive aligned singlePeriod inside inWord
        rw [location,found] at hit
        contradiction

theorem generatedWordsAlong_congr (memory : MemoryByteLoops.ByteMemory)
    (destination : Nat → Nat) (left right : Nat → Nat → UInt8) (count : Nat)
    (agree : ∀ k byte, k < count → byte < 32 → left k byte = right k byte) :
    MemoryByteLoops.generatedWordsAlong memory destination left count =
      MemoryByteLoops.generatedWordsAlong memory destination right count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have prior := ih (fun k byte inside inWord => agree k byte (by omega) inWord)
    funext address
    simp only [MemoryByteLoops.generatedWordsAlong,MemoryByteLoops.putWord]
    split
    · rename_i hit
      exact agree n (address-destination n) (by omega) (by omega)
    · exact congrFun prior address

/-- Composition with the temporal-copy theorem gives a complete byte-level
    bridge for a non-wrapping source and an admissible wrapping destination.
    Later destination writes may overwrite earlier source bytes or metadata;
    only writes into a source word not yet read are forbidden. -/
theorem Sequence.imageWrite_copyWords (previous : Sequence)
    (source destination count address : Nat)
    (sourceFits : source+32*count ≤ EvmSemantics.UInt256.size)
    (destinationFits : destination < EvmSemantics.UInt256.size)
    (separate : destination ≤ source ∨ source+32*count ≤ destination) :
    (previous.imageWrite destination true (previous.slice source (32*count))).at address =
      MemoryByteLoops.copyWordsAlong previous.at (fun k => source+32*k)
        (fun k => (destination+32*k)%EvmSemantics.UInt256.size) count address := by
  rw [Sequence.imageWrite_words previous _ destination count address rfl (by omega)]
  rw [MemoryByteLoops.copyWordsAlong_wrapped_snapshot previous.at source destination count
    EvmSemantics.UInt256.size sourceFits destinationFits separate]
  apply congrFun
  apply generatedWordsAlong_congr
  intro k byte inside inWord
  have byteInside : 32*k+byte < 32*count := by omega
  simp only [Sequence.slice,Sequence.at,byteInside,ite_true,Nat.add_assoc]

end Decompiler.MemoryBytes
