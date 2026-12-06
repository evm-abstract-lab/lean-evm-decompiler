import Decompiler.IR.MemoryRegisters

namespace Decompiler.IR
open EvmSemantics

@[simp] theorem MemoryRegisters.remember_heap (s : MemoryRegisters) (p : Nat) (v : Resolution s.heap p) (hint : MemoryHint) :
    (s.remember p v hint).heap = s.heap := by
  unfold remember
  dsimp only
  split <;> rfl

theorem MemoryRegisters.define_bytes (s : MemoryRegisters) (p : Nat) (f : Fragment) (site : Nat) :
    (s.define p f site).bytes = MachineState.writeBytes s.bytes f.bytes p := by
  unfold define
  split
  · rename_i empty; simp [MachineState.writeBytes,Proof.Memory.fragment_size,empty]
  · exact Proof.Memory.define_eq ..

theorem MemoryRegisters.store_bytes (s : MemoryRegisters) (p : Nat) (v : UInt256) (site : Nat) :
    (s.store p v site).bytes = MachineState.writeBytes s.bytes (be32 v) p := by
  unfold store
  split
  · rename_i hit
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Memory.extent_eq] at hit
    have same := Proof.Memory.find_slice hit.2
    apply Proof.Memory.bytes_ext
    · simp [MachineState.writeBytes_size,Proof.Memory.be32_size,MemoryRegisters.bytes,Nat.max_eq_left hit.1]
    · intro i _
      rw [MachineState.writeBytes_getElem?_getD]
      split
      · rename_i within
        rw [Proof.Memory.be32_size] at within
        have h := Proof.Memory.read_byte s.bytes p 32 (i-p) (by omega)
        change MachineState.readPadded s.bytes p 32 = be32 v at same
        rw [same, show p+(i-p)=i by omega] at h
        exact h.symm
      · rfl
  · exact s.define_bytes ..

end Decompiler.IR
