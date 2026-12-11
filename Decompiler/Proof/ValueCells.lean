import Decompiler.IR.ValueTransfer
import Decompiler.Proof.Registers
import Decompiler.Proof.Readback

namespace Decompiler.Proof.ValueCells
open EvmSemantics EVM IR Flow

def Holds (cs : Cells UInt256 AccountAddress) (bytes : ByteArray) : Prop :=
  ∀ c ∈ cs, MachineState.readPadded bytes c.offset 32 = be32 c.value.raw

theorem empty (b : ByteArray) : Holds [] b := by simp [Holds]

theorem found {cs : Cells UInt256 AccountAddress} {bytes : ByteArray} (valid : Holds cs bytes)
    {p w} (h : Cells.find cs p = some w) : MachineState.readPadded bytes p 32 = be32 w.raw := by
  unfold Cells.find at h
  obtain ⟨cell,member,eq⟩ := Option.map_eq_some_iff.mp h
  have hit := List.find?_some member
  have address : cell.offset = p := beq_iff_eq.mp hit
  simpa only [address,eq] using valid cell (List.mem_of_find?_eq_some member)

theorem full_word (v : UInt256) : MachineState.readPadded (be32 v) 0 32 = be32 v := by
  apply Proof.Memory.bytes_ext (by simp)
  intro i hi
  rw [Proof.Memory.read_size] at hi
  simpa only [Nat.zero_add] using Proof.Memory.read_byte (be32 v) 0 32 i hi

theorem store {cs : Cells UInt256 AccountAddress} (m : MemoryRegisters)
    (valid : Holds cs m.bytes) (p v : BoundWord) (pc : Nat) :
    Holds (Cells.store cs p v (some (UInt256.ofNat pc))) (m.store p.raw.toNat v.raw pc).bytes := by
  rw [MemoryRegisters.store_bytes]
  cases p <;> try exact empty _
  case lit n =>
    simp only [Word.raw]
    rintro ⟨k,w,site⟩ mem
    obtain eq | keep := List.mem_cons.mp (List.mem_of_mem_take mem)
    · cases eq
      dsimp only
      rw [Proof.Memory.inside_slice _ _ _ _ _ (by omega) (by simp),Nat.sub_self,full_word]
      rfl
    · obtain ⟨member,separate⟩ := List.mem_filter.mp keep
      change (decide (k+32 ≤ n.toNat) || decide (n.toNat+32 ≤ k)) = true at separate
      simp only [Bool.or_eq_true,decide_eq_true_eq] at separate
      dsimp only
      rw [Proof.Memory.outside_slice _ _ _ _ _ (by rw [Proof.Memory.be32_size]; omega)]
      exact valid ⟨k,w,site⟩ member

/-- A returned fragment may be shorter than the output capacity. Every word
    proved outside the window still has its original bytes, even for an
    unknown offset and zero capacity. -/
theorem outside_return {cs : Cells UInt256 AccountAddress} (m : MemoryRegisters) (valid : Holds cs m.bytes)
    (window : Window) (dst : Nat) (f : Fragment) (site : Nat)
    (location : ∀ p, window.offset = some p → p = dst)
    (capacity : ∀ n, window.size = some n → f.size ≤ n) :
    Holds (cs.outside window) (m.define dst f site).bytes := by
  rintro ⟨k,w,writer⟩ member
  obtain ⟨old,away⟩ := List.mem_filter.mp member
  rw [MemoryRegisters.define_bytes,Proof.Memory.outside_slice]
  · exact valid ⟨k,w,writer⟩ old
  · rw [Proof.Memory.fragment_size]
    obtain ⟨p,n⟩ := window
    cases p <;> cases n <;> simp_all [Window.disjoint] <;> omega

@[simp] theorem widen_raw (labels : Targets) (w : BoundWord) :
    (w.widen labels id).raw = w.raw := by
  cases w <;> try rfl
  rename_i v
  change (if labels.accepts v.toNat || v.toNat ≤ 128 then Word.lit v else Word.param v).raw = v
  split <;> rfl

theorem edge_stack (f : Bindings) (labels : Targets) (src dst : Nat) :
    (f.edge labels src dst id).stack.map Word.raw = f.stack.map Word.raw := by
  unfold Frame.edge
  split
  · rfl
  · simp [List.map_map,Function.comp_def]

theorem edge_cells {b : ByteArray} (f : Bindings) (labels : Targets) (src dst : Nat)
    (ok : Holds f.cells b) : Holds (f.edge labels src dst id).cells b := by
  unfold Frame.edge
  split
  · exact ok
  · rintro ⟨p,w,writer⟩ mem
    obtain ⟨⟨k,v,site⟩,inside,eq⟩ := List.mem_map.mp mem
    cases eq
    simpa using ok _ (List.mem_filter.mp inside).1

private theorem sequence {cs : Cells UInt256 AccountAddress} {b : ByteArray} (valid : Holds cs b)
    (p n : Nat) {xs : List BoundWord}
    (h : (List.range' p n 32).mapM (m := Option) (Cells.find cs) = some xs) :
    pack xs = MachineState.readPadded b p (32*n) := by
  induction n generalizing p xs with
  | zero => simp [List.range',List.mapM_nil] at h; subst xs; simp [pack]
  | succ n ih =>
    rw [List.range'_succ,List.mapM_cons] at h
    cases head : Cells.find cs p <;> cases tail : (List.range' (p+32) n 32).mapM (m := Option) (Cells.find cs) <;> simp [head,tail] at h
    subst xs
    rw [pack,show 32*(n+1) = 32+32*n by omega,Proof.Memory.split_slice,found valid head,ih _ tail]

theorem words {cs : Cells UInt256 AccountAddress} {b : ByteArray} (valid : Holds cs b)
    {p n : BoundWord} {xs} (h : Cells.words cs p n = some xs) :
    pack xs = MachineState.readPadded b p.raw.toNat n.raw.toNat := by
  cases p <;> try contradiction
  cases n <;> try contradiction
  rename_i p n
  simp only [Cells.words,Word.number,bind,Option.bind] at h
  by_cases size : n.toNat ≤ 256 && n.toNat % 32 == 0
  · have rem := (Bool.and_eq_true_iff.mp size).2
    simp only [beq_iff_eq] at rem
    simp [size,guard] at h
    have eq := sequence valid p.toNat (n.toNat/32) h
    simpa only [Word.raw,show 32*(n.toNat/32) = n.toNat by omega] using eq
  · simp [size,guard] at h

end Decompiler.Proof.ValueCells
