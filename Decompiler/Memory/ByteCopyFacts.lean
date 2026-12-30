import Decompiler.Memory.ByteLoops

namespace Decompiler.MemoryByteLoops

/-- The source and destination address functions include any modular pointer
    arithmetic. Each word access itself still addresses 32 consecutive natural
    byte positions, just as an EVM MLOAD/MSTORE does. -/
def copyWordsAlong (memory : ByteMemory) (source destination : Nat → Nat) : Nat → ByteMemory
  | 0 => memory
  | n+1 =>
    let before := copyWordsAlong memory source destination n
    putWord before (destination n) (fun byte => before (source n+byte))

/-- Frozen source words, written at the same addresses and in the same order.
    Repeated or overlapping destination writes retain their last-write-wins
    semantics; no global destination-disjointness assumption is required. -/
def generatedWordsAlong (memory : ByteMemory) (destination : Nat → Nat)
    (wordAt : Nat → Nat → UInt8) : Nat → ByteMemory
  | 0 => memory
  | n+1 => putWord (generatedWordsAlong memory destination wordAt n) (destination n) (wordAt n)

theorem copyWordsAlong_outside (memory : ByteMemory) (source destination : Nat → Nat)
    (count p : Nat) (outside : ∀ j, j < count → p < destination j ∨ destination j+32 ≤ p) :
    copyWordsAlong memory source destination count p = memory p := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have miss : ¬(destination n ≤ p ∧ p < destination n+32) := by
      have last := outside n (by omega)
      omega
    simp only [copyWordsAlong,putWord,ite_eq_right miss]
    apply ih
    intro j earlier
    exact outside j (by omega)

/-- The exact temporal condition for using a source snapshot: each earlier
    write misses every later read. This permits backward overlap and certain
    wrapping destinations while rejecting ordinary forward-overlap clobbers. -/
theorem copyWordsAlong_snapshot (memory : ByteMemory) (source destination : Nat → Nat)
    (count : Nat)
    (noClobber : ∀ j k, j < k → k < count →
      destination j+32 ≤ source k ∨ source k+32 ≤ destination j) :
    copyWordsAlong memory source destination count =
      generatedWordsAlong memory destination (fun k byte => memory (source k+byte)) count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have previous := ih (fun j k before inside => noClobber j k before (by omega))
    funext p
    dsimp only [copyWordsAlong,generatedWordsAlong,putWord]
    split
    · rename_i hit
      have byte : p-destination n < 32 := by omega
      apply copyWordsAlong_outside
      intro j earlier
      have separate := noClobber j n earlier (by omega)
      omega
    · exact congrFun previous p

/-- A simple generic sufficient condition for snapshot-safe forward copies.
    The source does not wrap. The destination starts either at/below the source
    or after its entire source span. If it later wraps, its low-address writes
    occur strictly behind the yet-unread source cursor. Word bases need not be
    aligned: an individual MSTORE may extend above the word modulus. -/
theorem forwardWrapped_noClobber (source destination count modulus j k : Nat)
    (sourceFits : source+32*count ≤ modulus)
    (destinationFits : destination < modulus)
    (separate : destination ≤ source ∨ source+32*count ≤ destination)
    (earlier : j < k) (inside : k < count) :
    (destination+32*j)%modulus+32 ≤ source+32*k ∨
      source+32*k+32 ≤ (destination+32*j)%modulus := by
  by_cases wrapped : modulus ≤ destination+32*j
  · have oneWrap : destination+32*j-modulus < modulus := by omega
    rw [Nat.mod_eq_sub_mod wrapped, Nat.mod_eq_of_lt oneWrap]
    left
    omega
  · have fits : destination+32*j < modulus := by omega
    rw [Nat.mod_eq_of_lt fits]
    rcases separate with backwards | after
    · left; omega
    · right; omega

theorem copyWordsAlong_wrapped_snapshot (memory : ByteMemory)
    (source destination count modulus : Nat)
    (sourceFits : source+32*count ≤ modulus)
    (destinationFits : destination < modulus)
    (separate : destination ≤ source ∨ source+32*count ≤ destination) :
    copyWordsAlong memory (fun k => source+32*k)
        (fun k => (destination+32*k)%modulus) count =
      generatedWordsAlong memory (fun k => (destination+32*k)%modulus)
        (fun k byte => memory (source+32*k+byte)) count := by
  apply copyWordsAlong_snapshot
  intro j k earlier inside
  exact forwardWrapped_noClobber source destination count modulus j k
    sourceFits destinationFits separate earlier inside

end Decompiler.MemoryByteLoops
