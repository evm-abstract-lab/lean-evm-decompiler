import Decompiler.Memory.ByteFacts
import Decompiler.Memory.ByteQueryFacts

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- Extensional byte equality implies equality of concrete materializations.
    The statement does not identify unobserved `get` values beyond the length. -/
theorem Sequence.Equivalent.toBytes_eq {left right : Sequence}
    (same : left.Equivalent right) : left.toBytes = right.toBytes := by
  apply Proof.Memory.bytes_ext (by simpa using same.1)
  intro i _
  simpa only [Sequence.toBytes_at] using same.2 i

/-! A local model for the displayed `payload = empty; payload = payload ++ chunk`
    loop. The index and length are natural numbers, while storage keys below
    explicitly use word arithmetic. This is a byte-result model: it does not
    model EVM gas, failures, instruction traces, or prove the renderer/recognizer. -/
namespace Builder

/-- The accumulator after exactly `count` completed iterations. Each successor
    appends the next immutable chunk, preserving the order visible in the loop. -/
def appendChunks (chunk : Nat → Sequence) : Nat → Sequence
  | 0 => Sequence.zero 0
  | count+1 => (appendChunks chunk count).concat (chunk count)

/-- Storage is a single immutable snapshot. The caller must establish that
    every displayed SLOAD in the summarized loop observes this snapshot.
    `UInt256.ofNat` makes key wrap explicit, including a run starting at max. -/
def storage (snapshot : UInt256 → UInt256) (firstKey : UInt256) (count : Nat) : Sequence :=
  appendChunks (fun i => Sequence.ofBytes
    (IR.be32 (snapshot (UInt256.ofNat (firstKey.toNat+i))))) count

/-- Each iteration takes an exact 32-byte padded slice of the frozen source.
    No iteration reads mutable memory or resamples an effectful producer. -/
def copy (source : Sequence) (count : Nat) : Sequence :=
  appendChunks (fun i => source.slice (32*i) 32) count

@[simp] theorem appendChunks_zero (chunk : Nat → Sequence) :
    appendChunks chunk 0 = Sequence.zero 0 := rfl

@[simp] theorem appendChunks_succ (chunk : Nat → Sequence) (count : Nat) :
    appendChunks chunk (count+1) = (appendChunks chunk count).concat (chunk count) := rfl

/-- Only completed iterations matter. This lets an execution supply its actual
    chunks without assuming anything about reads after the loop has exited. -/
theorem appendChunks_congr (left right : Nat → Sequence) (count : Nat)
    (same : ∀ i, i < count → left i = right i) :
    appendChunks left count = appendChunks right count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [appendChunks_succ,appendChunks_succ,
      ih (fun i inside => same i (by omega)),same count (by omega)]

/-- Length is a loop invariant, derived from each actual chunk length. -/
theorem appendChunks_size (chunk : Nat → Sequence) (width count : Nat)
    (sized : ∀ i, (chunk i).size = width) :
    (appendChunks chunk count).size = width*count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change (appendChunks chunk count).size+(chunk count).size = width*(count+1)
    rw [ih,sized count,Nat.mul_add,Nat.mul_one]

/-- Every already-appended chunk remains at its original byte positions. This
    holds after every iteration, not just at the final loop exit. -/
theorem appendChunks_at_chunk (chunk : Nat → Sequence) (width count : Nat)
    (sized : ∀ i, (chunk i).size = width) {index byte : Nat}
    (inside : index < count) (byteInside : byte < width) :
    (appendChunks chunk count).at (width*index+byte) = (chunk index).at byte := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [appendChunks_succ]
    by_cases earlier : index < count
    · rw [Sequence.concat_left (by
        rw [appendChunks_size chunk width count sized]
        have upto : width*index+width ≤ width*count :=
          calc width*index+width = width*(index+1) := by simp [Nat.mul_add]
               _ ≤ width*count := Nat.mul_le_mul_left width earlier
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left byteInside _) upto)]
      exact ih earlier
    · have last : index = count := by omega
      subst index
      have size := appendChunks_size chunk width count sized
      rw [Sequence.concat_right (by omega) (by rw [size,sized count]; omega)]
      rw [size,Nat.add_sub_cancel_left]

@[simp] theorem storage_size (snapshot : UInt256 → UInt256) (firstKey : UInt256)
    (count : Nat) : (storage snapshot firstKey count).size = 32*count := by
  apply appendChunks_size
  intro i
  exact Proof.Memory.be32_size _

@[simp] theorem copy_size (source : Sequence) (count : Nat) :
    (copy source count).size = 32*count := by
  apply appendChunks_size
  intro i
  rfl

theorem storage_at_word (snapshot : UInt256 → UInt256) (firstKey : UInt256)
    {count index byte : Nat} (inside : index < count) (byteInside : byte < 32) :
    (storage snapshot firstKey count).at (32*index+byte) =
      (IR.be32 (snapshot (UInt256.ofNat (firstKey.toNat+index))))[byte]?.getD 0 := by
  rw [storage,appendChunks_at_chunk _ 32 count
    (fun _ => Proof.Memory.be32_size _) inside byteInside,Sequence.ofBytes_at]

/-- Local induction invariant for a storage-producing loop: after any number
    of iterations the accumulator equals the existing storageWords denotation.
    The theorem permits arbitrary word-key wrap; it assumes no natural key bound. -/
theorem storage_sound (snapshot : UInt256 → UInt256) (firstKey : UInt256)
    (count : Nat) :
    (storage snapshot firstKey count).Equivalent
      (Sequence.storageWords snapshot firstKey count) := by
  refine ⟨storage_size _ _ _,?_⟩
  intro i
  by_cases inside : i < 32*count
  · have index : i/32 < count := by omega
    have byte : i%32 < 32 := Nat.mod_lt _ (by decide)
    have split : 32*(i/32)+i%32 = i := by omega
    rw [← split,storage_at_word snapshot firstKey index byte,
      Sequence.storageWords_at_word snapshot firstKey index byte]
  · have outside : ¬i < (storage snapshot firstKey count).size := by
      simpa using inside
    simp only [Sequence.at,outside,ite_false,Sequence.storageWords,inside]

/-- A bridge from the actual sequence of SLOAD results to the immutable model.
    The caller supplies the per-iteration snapshot agreement; unchanged storage
    is one sufficient way to establish it. We do not infer this premise merely
    from the text `evm.sload`, a static capture name, or successful rendering. -/
theorem storage_from_reads (reads : Nat → UInt256) (snapshot : UInt256 → UInt256)
    (firstKey : UInt256) (count : Nat)
    (same : ∀ i, i < count → reads i = snapshot (UInt256.ofNat (firstKey.toNat+i))) :
    (appendChunks (fun i => Sequence.ofBytes (IR.be32 (reads i))) count).Equivalent
      (Sequence.storageWords snapshot firstKey count) := by
  have frozen : appendChunks (fun i => Sequence.ofBytes (IR.be32 (reads i))) count =
      storage snapshot firstKey count := by
    apply appendChunks_congr
    intro i inside
    rw [same i inside]
  rw [frozen]
  exact storage_sound snapshot firstKey count

/-- Local induction invariant for a copying loop. Padding is exact even if
    the source is shorter than the requested prefix. It does not assert that
    bytes outside a physical source region are zero in the EVM memory. -/
theorem copy_sound (source : Sequence) (count : Nat) :
    (copy source count).Equivalent (source.slice 0 (32*count)) := by
  refine ⟨copy_size _ _,?_⟩
  intro i
  by_cases inside : i < 32*count
  · have index : i/32 < count := by omega
    have byte : i%32 < 32 := Nat.mod_lt _ (by decide)
    have split : 32*(i/32)+i%32 = i := by omega
    rw [Sequence.slice_at inside,Nat.zero_add,← split]
    rw [copy,appendChunks_at_chunk _ 32 count (fun _ => rfl) index byte,
      Sequence.slice_at byte]
  · have outside : ¬i < (copy source count).size := by simpa using inside
    simp only [Sequence.at,outside,ite_false,Sequence.slice,inside]

/-- A complete whole-word source is reproduced without truncation or padding.
    This is the length condition used when the renderer chooses length/32. -/
theorem copy_complete (source : Sequence) (count : Nat)
    (complete : source.size = 32*count) :
    (copy source count).Equivalent source := by
  have known := copy_sound source count
  rw [← complete] at known
  exact known.trans (Sequence.slice_whole source)

theorem copy_byLength (source : Sequence) (wholeWords : source.size%32 = 0) :
    (copy source (source.size/32)).Equivalent source := by
  apply copy_complete
  omega

/-- Connect the actual syntactic guard used by the reading projection to
    the copy identity. Source evaluation still occurs at the old capture;
    this theorem only eliminates reconstructing the same immutable bytes. -/
theorem copy_checked {env : Environment} {value : Value} {source : Sequence}
    (checked : ByteQuery.wordSized value = true)
    (evaluated : value.eval env = some source) :
    (copy source (source.size/32)).Equivalent source :=
  copy_byLength source (ByteQuery.wordSized_sound value checked evaluated)

/-- Materialized byte equality, suitable for concrete consumer regressions. -/
theorem storage_bytes (snapshot : UInt256 → UInt256) (firstKey : UInt256)
    (count : Nat) :
    (storage snapshot firstKey count).toBytes =
      (Sequence.storageWords snapshot firstKey count).toBytes :=
  (storage_sound snapshot firstKey count).toBytes_eq

theorem copy_bytes (source : Sequence) (count : Nat) :
    (copy source count).toBytes = (source.slice 0 (32*count)).toBytes :=
  (copy_sound source count).toBytes_eq

/-- The existing concrete EVM padded-read helper and the displayed accumulator
    produce the same bytes when given the same immutable source snapshot. -/
theorem copy_readPadded (source : ByteArray) (count : Nat) :
    (copy (Sequence.ofBytes source) count).toBytes =
      MachineState.readPadded source 0 (32*count) := by
  apply Proof.Memory.bytes_ext (by simp)
  intro i inside
  have small : i < 32*count := by simpa using inside
  rw [Sequence.toBytes_at,(copy_sound (Sequence.ofBytes source) count).2 i,
    Sequence.slice_at small,Nat.zero_add,Sequence.ofBytes_at]
  simpa using (Proof.Memory.read_byte source 0 (32*count) i small).symm

/-- A boundary fact for the same recursive accumulator: its second word after
    max_uint256 is read from key zero, not from a natural key above the modulus. -/
theorem storage_wrap (snapshot : UInt256 → UInt256) {count byte : Nat}
    (second : 1 < count) (inside : byte < 32) :
    (storage snapshot (UInt256.ofNat (UInt256.size-1)) count).at (32+byte) =
      (IR.be32 (snapshot 0))[byte]?.getD 0 := by
  rw [(storage_sound snapshot (UInt256.ofNat (UInt256.size-1)) count).2 (32+byte)]
  exact Sequence.storageWords_wrap snapshot second inside

end Builder
end Decompiler.MemoryBytes
