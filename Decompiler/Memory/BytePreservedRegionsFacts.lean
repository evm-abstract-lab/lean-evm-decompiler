import Decompiler.Memory.BytePreservedRegions
import Decompiler.Memory.ByteRegionPatchFacts

namespace Decompiler.MemoryBytes.BytePreservedRegions

open EvmSemantics

theorem update_sound {env : Environment} {memory bytes : ByteArray}
    {afterWrite : Heap} {previous result : Segment} (known : previous.Holds env memory)
    {point : Expr} {address : UInt256} {data : Value} {sequence : Sequence}
    (hp : point.eval env.words = some address) (computed : data.eval env = some sequence)
    (written : sequence.toBytes = bytes)
    (accepted : update afterWrite previous point data = some result) :
    result.Holds env (MachineState.writeBytes memory bytes address.toNat) := by
  by_cases eligible : candidate afterWrite previous
  · exact ByteRegionPatch.update_sound known hp computed written
      (by simpa [update,eligible] using accepted)
  · simp [update,eligible] at accepted

theorem write_sound {env : Environment} {memory bytes : ByteArray}
    {before afterWrite : Heap} (old : before.Holds env memory)
    {point : Expr} {address : UInt256} {data : Value} {sequence : Sequence}
    (hp : point.eval env.words = some address) (computed : data.eval env = some sequence)
    (written : sequence.toBytes = bytes)
    (after : afterWrite.Holds env (MachineState.writeBytes memory bytes address.toNat)) :
    (write before afterWrite point data).Holds env
      (MachineState.writeBytes memory bytes address.toNat) := by
  intro result member
  have kept := List.mem_of_mem_take member
  simp only [List.mem_append] at kept
  rcases kept with (exactStore | parent) | tail
  · exact after result (List.mem_of_mem_take exactStore)
  · obtain ⟨previous,member,accepted⟩ := List.mem_filterMap.mp parent
    exact update_sound (old previous member) hp computed written accepted
  · exact after result (List.mem_of_mem_drop tail)

/-- The extra sampled words describe the same concrete post-store memory as
    the ordinary heap. The evidence covers any overlap and zero-padded old
    bytes; the captured data must denote precisely the bytes actually written. -/
theorem writeObserved_sound {env : Environment} {memory bytes : ByteArray}
    {reads : List Nat} {before afterWrite : Heap} (old : before.Holds env memory)
    {point : Expr} {address : UInt256} {data : Value} {sequence : Sequence}
    (hp : point.eval env.words = some address) (computed : data.eval env = some sequence)
    (written : sequence.toBytes = bytes)
    (after : afterWrite.Holds env (MachineState.writeBytes memory bytes address.toNat)) :
    (writeObserved reads before afterWrite point data).Holds env
      (MachineState.writeBytes memory bytes address.toNat) := by
  intro result member
  rcases writeObserved_mem member with original | ⟨previous,member,accepted⟩
  · exact write_sound old hp computed written after result original
  · exact ByteRegionPatch.update_sound (old previous member) hp computed written accepted

theorem updateReturned_sound {env : Environment} {memory out : ByteArray}
    {afterWrite : Heap} {previous result : Segment} (known : previous.Holds env memory)
    {site : Nat} {point capacity : Expr} {address width : UInt256}
    (hp : point.eval env.words = some address) (hn : capacity.eval env.words = some width)
    (snapshot : env.sources .returndata site = out)
    (accepted : updateReturned afterWrite previous site point capacity = some result) :
    result.Holds env (EVM.State.writeReturn memory out address.toNat width.toNat) := by
  by_cases eligible : candidate afterWrite previous
  · exact ByteRegionPatch.returned_sound known hp hn snapshot
      (by simpa [updateReturned,eligible] using accepted)
  · simp [updateReturned,eligible] at accepted

theorem returned_sound {env : Environment} {memory out : ByteArray}
    {before afterWrite : Heap} (old : before.Holds env memory)
    {site : Nat} {point capacity : Expr} {address width : UInt256}
    (hp : point.eval env.words = some address) (hn : capacity.eval env.words = some width)
    (snapshot : env.sources .returndata site = out)
    (after : afterWrite.Holds env (EVM.State.writeReturn memory out address.toNat width.toNat)) :
    (returned before afterWrite site point capacity).Holds env
      (EVM.State.writeReturn memory out address.toNat width.toNat) := by
  intro result member
  have kept := List.mem_of_mem_take member
  simp only [List.mem_append] at kept
  rcases kept with (exactStore | parent) | tail
  · exact after result (List.mem_of_mem_take exactStore)
  · obtain ⟨previous,member,accepted⟩ := List.mem_filterMap.mp parent
    exact updateReturned_sound (old previous member) hp hn snapshot accepted
  · exact after result (List.mem_of_mem_drop tail)

end Decompiler.MemoryBytes.BytePreservedRegions
