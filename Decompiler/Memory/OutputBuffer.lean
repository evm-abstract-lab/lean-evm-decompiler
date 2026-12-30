import Decompiler.Memory.DynamicABI

namespace Decompiler.MemoryObjects.OutputBuffer

open EvmSemantics SSA MemoryPresentation MemoryBytes

/-- Each word is the value actually deposited on this loop iteration.
    A forward copy may read bytes written by a preceding iteration. -/
structure Write where
  at_ : Nat
  word : UInt256

abbrev Write.contains (w : Write) (i : Nat) := w.at_ ≤ i ∧ i < w.at_+32

def Write.apply (w : Write) (m : ByteArray) := MachineState.writeBytes m (IR.be32 w.word) w.at_

def newest (index : Nat) : List Write → Option UInt8
  | [] => none
  | w::ws => if w.contains index then some ((IR.be32 w.word)[index-w.at_]?.getD 0) else newest index ws

def replay (initial : ByteArray) : List Write → ByteArray
  | [] => initial
  | w::ws => w.apply (replay initial ws)

theorem newest_source (initial : ByteArray) (ws : List Write) (i : Nat) :
    (replay initial ws)[i]?.getD 0 = (newest i ws).getD (initial[i]?.getD 0) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [replay,Write.apply,MachineState.writeBytes_getElem?_getD,Proof.Memory.be32_size,newest,Write.contains]
    by_cases hit : w.at_ ≤ i ∧ i < w.at_+32 <;> simp [hit,ih]

structure Span where
  lo : Nat
  hi : Nat

def Span.record (s : Span) (w : Write) : Span :=
  if w.at_ ≤ s.hi && s.lo ≤ w.at_+32 then ⟨min s.lo w.at_,max s.hi (w.at_+32)⟩ else ⟨w.at_,w.at_+32⟩

def Span.Covers (s : Span) (ws : List Write) := ∀ i, s.lo ≤ i → i < s.hi → (newest i ws).isSome = true

theorem Span.record_covers (s : Span) (ws : List Write) (h : s.Covers ws) (w : Write) :
    (s.record w).Covers (w::ws) := by
  intro i low high
  by_cases hit : w.contains i
  · rw [newest,ite_eq_left hit]; rfl
  · simp only [newest,ite_eq_right hit]
    unfold Write.contains at hit
    by_cases join : w.at_ ≤ s.hi ∧ s.lo ≤ w.at_+32
    · simp [Span.record,join.1,join.2] at low high
      exact h i (by omega) (by omega)
    · have gap : (decide (w.at_ ≤ s.hi) && decide (s.lo ≤ w.at_+32)) = false := by
        apply Bool.eq_false_iff.mpr
        intro t
        exact join (by simpa only [Bool.and_eq_true,decide_eq_true_eq] using t)
      simp only [Span.record,gap,Bool.false_eq_true,ite_false] at low high
      exact False.elim (hit ⟨low,high⟩)

structure Value where
  writes : List Write
  span : Span
  complete : span.Covers writes

def empty : Value := ⟨[],⟨0,0⟩,by intro i _ h; exact False.elim (Nat.not_lt_zero i h)⟩
def Value.record (b : Value) (w : Write) : Value :=
  ⟨w::b.writes,b.span.record w,b.span.record_covers _ b.complete w⟩

def Value.window (b : Value) (p n : Nat) (old : Nat → UInt8) : Sequence :=
  ⟨n,fun i => (newest (p+i) b.writes).getD (old i)⟩

private theorem window_source (b : Value) (m : ByteArray) (p n : Nat) (old : Nat → UInt8)
    (ok : ∀ i < n, (newest (p+i) b.writes).isSome = true ∨ old i = m[p+i]?.getD 0) :
    (b.window p n old).toBytes = MachineState.readPadded (replay m b.writes) p n := by
  apply Proof.Memory.bytes_ext (by simp [Value.window])
  intro i hi
  have inside : i < n := by simpa [Value.window] using hi
  rw [Sequence.toBytes_at,Proof.Memory.read_byte _ _ _ _ inside,newest_source]
  change (if i < n then _ else 0) = _
  rw [ite_eq_left inside]
  change (newest (p+i) b.writes).getD (old i) = _
  cases h : newest (p+i) b.writes with
  | some _ => rfl
  | none => exact (ok i inside).resolve_left (by simp [h])

def Value.cursor (b : Value) (slot : Nat) (initial : UInt256) :=
  UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (b.window slot 32 (fun i => (IR.be32 initial)[i]?.getD 0)).toBytes)

theorem Value.cursor_source (b : Value) (m : ByteArray) (slot : Nat) :
    b.cursor slot (MachineState.readWord m slot) = MachineState.readWord (replay m b.writes) slot := by
  unfold cursor
  rw [window_source b m _ _ _ (by
    intro i hi; right; rw [ByteObservedWord.be32_readWord]; exact Proof.Memory.read_byte _ _ _ _ hi)]
  rfl

def Value.contains (b : Value) (p n : Nat) := n == 0 || (b.span.lo ≤ p && p+n ≤ b.span.hi)

def Value.read (b : Value) (p n : Nat) (fallback : Unit → Sequence) : Sequence :=
  if b.contains p n then b.window p n (fun _ => 0) else fallback ()

theorem Value.covered_bytes (b : Value) (m : ByteArray) (p n : Nat) (h : b.contains p n = true) :
    (b.window p n (fun _ => 0)).toBytes = MachineState.readPadded (replay m b.writes) p n := by
  apply window_source
  intro i hi
  simp only [contains,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Or.inl (b.complete (p+i) (by omega) (by omega))

theorem Value.read_source (b : Value) (m : ByteArray) (p n : Nat) (fallback : Unit → Sequence)
    (rest : fallback () = (Sequence.ofBytes (replay m b.writes)).slice p n) :
    (b.read p n fallback).toBytes = MachineState.readPadded (replay m b.writes) p n := by
  unfold read
  split
  · exact b.covered_bytes m p n ‹_›
  · rw [rest]; exact PackedHash.slice_matches (PackedHash.ofBytes_matches _) _ _

end Decompiler.MemoryObjects.OutputBuffer
