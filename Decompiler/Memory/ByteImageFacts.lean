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
  · rw [ite_eq_left hits,contents,ite_eq_left (by omega)]
  · rw [ite_eq_right hits,old,ite_eq_right (by omega)]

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

/-- The call-output value has its actual clipped length. The snapshot is the
    complete return buffer from this dynamic call; source binding and its
    lifetime remain explicit frontend obligations. Unlike RETURNDATACOPY,
    this operation cannot fail merely because the return buffer is short. -/
theorem Value.returnedPrefix_eval {env : Environment} {site : Nat}
    {capacity : Expr} {n : UInt256} (computed : capacity.eval env.words = some n) :
    (Value.returnedPrefix site capacity).eval env =
      some ((Sequence.ofBytes (env.sources .returndata site)).slice 0
        (min (env.sources .returndata site).size n.toNat)) := by
  simp [Value.eval,computed]

theorem Sequence.prefix_extract (bytes : ByteArray) (capacity : Nat) :
    ((Sequence.ofBytes bytes).slice 0 (min bytes.size capacity)).Equivalent
      (Sequence.ofBytes (bytes.extract 0 (min bytes.size capacity))) := by
  refine ⟨by simp [Sequence.slice,Sequence.ofBytes,ByteArray.size_extract],?_⟩
  intro index
  by_cases inside : index < min bytes.size capacity
  · rw [Sequence.slice_at inside,Sequence.ofBytes_at,Sequence.ofBytes_at]
    have extracted : index < (bytes.extract 0 (min bytes.size capacity)).size := by
      simpa [ByteArray.size_extract] using inside
    have original : index < bytes.size := by omega
    rw [getElem?_pos (bytes.extract 0 (min bytes.size capacity)) index extracted,
      Option.getD_some,ByteArray.getElem_extract]
    simp [original]
  · simp [Sequence.slice,Sequence.at,inside,Sequence.ofBytes]

/-- The complete image transfer agrees byte-for-byte with the actual EVM
    return writer, for every capacity, short result, overlap and natural
    address. The empty-copy branch also preserves the old allocation extent
    in the EVM; this content relation deliberately observes padded bytes. -/
theorem Sequence.imageWrite_writeReturn (previous : Sequence) (memory out : ByteArray)
    (old : ∀ address, previous.at address = memory[address]?.getD 0)
    (start capacity address : Nat) :
    (previous.imageWrite start false
      ((Sequence.ofBytes out).slice 0 (min out.size capacity))).at address =
      (EVM.State.writeReturn memory out start capacity)[address]?.getD 0 := by
  have clipped := Sequence.prefix_extract out capacity
  dsimp only [EVM.State.writeReturn]
  split
  · rename_i empty
    rw [Sequence.imageWrite_contiguous]
    have size : min out.size capacity = 0 := by simpa [ByteArray.size_extract] using empty
    simp [Sequence.slice,size,old]
  · exact Sequence.imageWrite_writeBytes previous _ memory
      (out.extract 0 (min out.size capacity)) old clipped.1
      (by simpa only [Sequence.ofBytes_at] using clipped.2) start address

/-- Production call-image transfer, conditioned on the actual post-call
    snapshot. The result does not depend on the success flag: RETURN and
    REVERT expose their bytes, while an exceptional child/immediate failure
    supplies the empty buffer. An exception in the caller has no outgoing
    checkpoint and therefore does not satisfy this continuation contract. -/
theorem ByteImage.returned_holds {image next : Image} {env : Environment}
    {memory out : ByteArray} (holds : image.Holds env memory) {site : Nat}
    {start capacity : Expr} {p n : UInt256}
    (hp : start.eval env.words = some p) (hn : capacity.eval env.words = some n)
    (snapshot : env.sources .returndata site = out)
    (selected : returned image site start capacity = some next) :
    next.Holds env (EVM.State.writeReturn memory out p.toNat n.toNat) := by
  obtain ⟨previous,oldEval,known⟩ := holds
  unfold returned at selected
  split at selected
  · rename_i zero
    have zeroCapacity : capacity = numeral 0 := by simpa only [beq_iff_eq] using zero
    have zeroWord : n = UInt256.ofNat 0 := by simpa [zeroCapacity,numeral,Expr.eval] using hn.symm
    have zeroNat : n.toNat = 0 := by rw [zeroWord]; rfl
    obtain rfl := Option.some.inj selected
    refine ⟨previous,oldEval,?_⟩
    simpa [zeroNat,EVM.State.writeReturn] using known
  · change (if (Value.imageWrite image.value start false (.returnedPrefix site capacity)).nodes ≤ 120
        then some ⟨.imageWrite image.value start false (.returnedPrefix site capacity)⟩ else none) =
        some next at selected
    split at selected
    · obtain rfl := Option.some.inj selected
      refine ⟨previous.imageWrite p.toNat false
        ((Sequence.ofBytes out).slice 0 (min out.size n.toNat)),?_,?_⟩
      · simp [Value.eval,oldEval,hp,hn,snapshot,guard]
      · exact Sequence.imageWrite_writeReturn previous memory out known p.toNat n.toNat
    · contradiction

end Decompiler.MemoryBytes
