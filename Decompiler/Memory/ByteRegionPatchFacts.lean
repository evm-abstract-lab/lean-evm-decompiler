import Decompiler.Memory.ByteRegionPatch
import Decompiler.Memory.ByteImageFacts

namespace Decompiler.MemoryBytes.ByteRegionPatch

open EvmSemantics

/-- Only the known local window is observed. Therefore arbitrary prefix,
    suffix, partial and complete overlap all use the actual new bytes without
    assuming that the rest of the memory image had a zero background. -/
theorem local_update {previous data : Sequence} {memory bytes : ByteArray}
    {base point : Nat} (known : previous.InMemory memory base)
    (written : data.toBytes = bytes) :
    (((Sequence.zero 0).imageWrite base false previous).imageWrite point false data).slice
      base previous.size |>.InMemory (MachineState.writeBytes memory bytes point) base := by
  intro i inside
  change i < previous.size at inside
  rw [Sequence.slice_at inside,Sequence.imageWrite_contiguous]
  rw [MachineState.writeBytes_getElem?_getD]
  have dataSize : bytes.size = data.size := by rw [← written,Sequence.toBytes_size]
  by_cases hit : point ≤ base+i ∧ base+i-point < data.size
  · rw [ite_eq_left hit,ite_eq_left (by omega),← written,Sequence.toBytes_at]
  · rw [ite_eq_right hit,ite_eq_right (by omega),Sequence.imageWrite_contiguous,ite_eq_left (by omega)]
    have relative : base+i-base = i := by omega
    rw [relative]
    exact known i inside

/-- The primitive is proved against the actual Value evaluator and concrete
    machine byte write. A successful old region and a truthful new capture
    are the only content premises. This includes writes whose natural byte
    end exceeds the UInt256 address modulus; linear memory is not circular. -/
theorem segment_sound {env : Environment} {previous : Segment} {memory bytes : ByteArray}
    (known : previous.Holds env memory) {point : Expr} {destination : UInt256}
    {data : Value} {sequence : Sequence}
    (hp : point.eval env.words = some destination)
    (computed : data.eval env = some sequence) (written : sequence.toBytes = bytes) :
    (segment previous point data).Holds env
      (MachineState.writeBytes memory bytes destination.toNat) := by
  obtain ⟨base,size,hb,hs,old,evaluated,width,contents⟩ := known
  refine ⟨base,size,hb,hs,
    (((Sequence.zero 0).imageWrite base.toNat false old).imageWrite destination.toNat false sequence).slice
      base.toNat size.toNat,?_,rfl,?_⟩
  · simp [segment,value,Value.eval,hb,hs,hp,evaluated,computed,guard]
  · rw [← width]
    exact local_update contents written

theorem update_sound {env : Environment} {previous result : Segment} {memory bytes : ByteArray}
    (known : previous.Holds env memory) {point : Expr} {destination : UInt256}
    {data : Value} {sequence : Sequence}
    (hp : point.eval env.words = some destination)
    (computed : data.eval env = some sequence) (written : sequence.toBytes = bytes)
    (accepted : update previous point data = some result) :
    result.Holds env (MachineState.writeBytes memory bytes destination.toNat) := by
  by_cases small : (segment previous point data).value.nodes ≤ 128
  · have same : segment previous point data = result := by simpa [update,small] using accepted
    rw [← same]
    exact segment_sound known hp computed written
  · simp [update,small] at accepted

theorem regions_sound {env : Environment} {previous : List Segment} {memory bytes : ByteArray}
    (known : ∀ region ∈ previous, region.Holds env memory)
    {point : Expr} {destination : UInt256} {data : Value} {sequence : Sequence}
    (hp : point.eval env.words = some destination)
    (computed : data.eval env = some sequence) (written : sequence.toBytes = bytes) :
    ∀ region ∈ regions previous point data,
      region.Holds env (MachineState.writeBytes memory bytes destination.toNat) := by
  intro result member
  obtain ⟨region,member,accepted⟩ := List.mem_filterMap.mp member
  exact update_sound (known region member) hp computed written accepted

/-- Clipping changes only the written prefix. This proof includes the EVM's
    special zero-copy branch, which preserves actual allocation extent rather
    than calling the generic writer with an empty payload. -/
theorem local_returned {previous : Sequence} {memory out : ByteArray}
    {base point capacity : Nat} (known : previous.InMemory memory base) :
    (((Sequence.zero 0).imageWrite base false previous).imageWrite point false
      ((Sequence.ofBytes out).slice 0 (min out.size capacity))).slice base previous.size
      |>.InMemory (EVM.State.writeReturn memory out point capacity) base := by
  have clipped := Sequence.prefix_extract out capacity
  dsimp only [EVM.State.writeReturn]
  split
  · rename_i empty
    have size : min out.size capacity = 0 := by simpa [ByteArray.size_extract] using empty
    intro i inside
    change i < previous.size at inside
    rw [Sequence.slice_at inside,Sequence.imageWrite_contiguous]
    have miss : ¬(point ≤ base+i ∧ base+i-point <
        ((Sequence.ofBytes out).slice 0 (min out.size capacity)).size) := by
      simp only [Sequence.slice,size,Nat.not_lt_zero,and_false,not_false_eq_true]
    rw [ite_eq_right miss,Sequence.imageWrite_contiguous,ite_eq_left (by omega)]
    have relative : base+i-base = i := by omega
    rw [relative]
    exact known i inside
  · apply local_update known
    apply Proof.Memory.bytes_ext (by simpa [Sequence.toBytes_size,Sequence.ofBytes] using clipped.1)
    intro i _
    rw [Sequence.toBytes_at]
    exact (clipped.2 i).trans (Sequence.ofBytes_at _ i)

theorem segment_returned_sound {env : Environment} {previous : Segment} {memory out : ByteArray}
    (known : previous.Holds env memory) {site : Nat} {point capacity : Expr}
    {destination maximum : UInt256}
    (hp : point.eval env.words = some destination) (hn : capacity.eval env.words = some maximum)
    (snapshot : env.sources .returndata site = out) :
    (segment previous point (.returnedPrefix site capacity)).Holds env
      (EVM.State.writeReturn memory out destination.toNat maximum.toNat) := by
  obtain ⟨base,size,hb,hs,old,evaluated,width,contents⟩ := known
  refine ⟨base,size,hb,hs,
    (((Sequence.zero 0).imageWrite base.toNat false old).imageWrite destination.toNat false
      ((Sequence.ofBytes out).slice 0 (min out.size maximum.toNat))).slice base.toNat size.toNat,
    ?_,rfl,?_⟩
  · simp [segment,value,Value.eval,hb,hs,hp,hn,snapshot,evaluated,guard]
  · rw [← width]
    exact local_returned contents

theorem returned_sound {env : Environment} {previous result : Segment} {memory out : ByteArray}
    (known : previous.Holds env memory) {site : Nat} {point capacity : Expr}
    {destination maximum : UInt256}
    (hp : point.eval env.words = some destination) (hn : capacity.eval env.words = some maximum)
    (snapshot : env.sources .returndata site = out)
    (accepted : returned previous site point capacity = some result) :
    result.Holds env (EVM.State.writeReturn memory out destination.toNat maximum.toNat) := by
  by_cases small : (segment previous point (.returnedPrefix site capacity)).value.nodes ≤ 128
  · have same : segment previous point (.returnedPrefix site capacity) = result := by
      simpa [returned,update,small] using accepted
    rw [← same]
    exact segment_returned_sound known hp hn snapshot
  · simp [returned,update,small] at accepted

end Decompiler.MemoryBytes.ByteRegionPatch
