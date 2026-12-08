import Decompiler.Memory.ByteImage
import Decompiler.Memory.ByteFacts

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- The complete image observes bytes, not allocation extent. Allocation,
    gas, and exceptional checkpoints remain in the executable HIR. -/
def ByteImage.Image.Holds (image : ByteImage.Image) (env : Environment)
    (memory : ByteArray) : Prop :=
  ∃ sequence, image.value.eval env = some sequence ∧
    ∀ address, sequence.at address = memory[address]?.getD 0

theorem ByteImage.empty_holds (env : Environment) :
    empty.Holds env ByteArray.empty := by
  refine ⟨Sequence.zero 0,rfl,?_⟩
  intro address
  simp [Sequence.zero_at]

theorem Sequence.imageWrite_contiguous (previous data : Sequence) (start address : Nat) :
    (previous.imageWrite start false data).at address =
      if start ≤ address ∧ address-start < data.size then data.at (address-start)
      else previous.at address := by
  by_cases hits : start ≤ address ∧ address-start < data.size
  · have inside : address < max previous.size (start+data.size) := by omega
    simp [Sequence.imageWrite,Sequence.at,inside,hits.1,hits.2]
  · by_cases inside : address < max previous.size (start+data.size)
    · simp only [Sequence.imageWrite,Sequence.at,inside,Bool.false_eq_true,↓reduceIte]
      have miss : ¬(start ≤ address ∧ address-start < data.size) := hits
      simp [miss]
    · have beyond : ¬address < previous.size := by omega
      simp [Sequence.imageWrite,Sequence.at,inside,hits,beyond]

/-- Updating immutable byte contents has the exact padded bytes of a concrete
    MSTORE/COPY write, including overlapping windows and natural offsets above
    the UInt256 address modulus. No disjointness assumption is needed. -/
theorem Sequence.imageWrite_writeBytes (previous data : Sequence) (memory bytes : ByteArray)
    (old : ∀ address, previous.at address = memory[address]?.getD 0)
    (size : data.size = bytes.size)
    (contents : ∀ index, data.at index = bytes[index]?.getD 0) (start address : Nat) :
    (previous.imageWrite start false data).at address =
      (MachineState.writeBytes memory bytes start)[address]?.getD 0 := by
  rw [Sequence.imageWrite_contiguous]
  rw [MachineState.writeBytes_getElem?_getD]
  by_cases hits : start ≤ address ∧ address-start < data.size
  · rw [if_pos hits,contents,if_pos (by omega)]
  · rw [if_neg hits,old,if_neg (by omega)]

theorem ByteImage.imageWrite_holds {image : Image} {env : Environment} {memory bytes : ByteArray}
    (holds : image.Holds env memory) {start : Expr} {p : UInt256}
    (hp : start.eval env.words = some p) {value : Value} {data : Sequence}
    (evaluated : value.eval env = some data) (size : data.size = bytes.size)
    (contents : ∀ index, data.at index = bytes[index]?.getD 0) :
    (Image.mk (.imageWrite image.value start false value)).Holds env
      (MachineState.writeBytes memory bytes p.toNat) := by
  obtain ⟨previous,oldEval,known⟩ := holds
  refine ⟨previous.imageWrite p.toNat false data,?_,?_⟩
  · simp [Value.eval,oldEval,hp,evaluated,guard]
  · exact Sequence.imageWrite_writeBytes previous data memory bytes known size contents p.toNat

/-- A query of the actual total-image value is an exact byte consumer. The
    frontend must establish the complete-image invariant and snapshot scope;
    merely possessing a Value does not discharge either obligation. -/
theorem ByteImage.imageSlice_sound {image : Image} {env : Environment} {memory : ByteArray}
    (holds : image.Holds env memory) {start size : Expr} {p n : UInt256}
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n) :
    (Value.imageSlice image.value start size).Resolves env memory p.toNat n.toNat := by
  obtain ⟨sequence,evaluated,known⟩ := holds
  refine ⟨sequence.slice p.toNat n.toNat,?_,rfl,?_⟩
  · simp [Value.eval,hp,hn,evaluated]
  · intro index inside
    change index < n.toNat at inside
    rw [Sequence.slice_at inside,known]

end Decompiler.MemoryBytes
