import Decompiler.Memory.ByteLoopRegions
import Decompiler.Memory.ByteHeapContextFacts
import Decompiler.Memory.ByteIndexedRegionFacts
import Decompiler.Memory.ByteRegionPatchFacts
import Decompiler.Memory.ByteRegionPhiFacts

namespace Decompiler.MemoryBytes.ByteLoopRegions

open EvmSemantics

theorem candidate_checked {frame : ByteFrame.Frame} {header : Nat}
    {alternatives : List Alternative} {slot : Slot}
    (member : slot ∈ candidates frame header alternatives) :
    accepts frame alternatives slot = true := by
  cases alternatives with
  | nil => simp [candidates] at member
  | cons first rest =>
    by_cases missing : frame.writes.isNone
    · simp [candidates,missing] at member
    · simp only [candidates,missing] at member
      exact (List.mem_filter.mp (List.mem_of_mem_take member)).2

theorem candidate_stable {frame : ByteFrame.Frame} {header : Nat}
    {alternatives : List Alternative} {slot : Slot}
    (member : slot ∈ candidates frame header alternatives) :
    ByteFrame.stableExpr frame.rebinds slot.start = true ∧
      ByteFrame.stableExpr frame.rebinds slot.size = true := by
  have checked := candidate_checked member
  simp only [accepts,Bool.and_eq_true] at checked
  exact ⟨checked.1.1.1.1,checked.1.1.1.2⟩

theorem candidate_covered {frame : ByteFrame.Frame} {header : Nat}
    {alternatives : List Alternative} {slot : Slot}
    (member : slot ∈ candidates frame header alternatives) {facts : List Fact} {heap : Heap}
    (alternative : (facts,heap) ∈ alternatives) :
    (heap.resolveUnder facts slot.start slot.size).isSome = true := by
  have checked := candidate_checked member
  simp only [accepts,Bool.and_eq_true,List.all_eq_true] at checked
  exact checked.2 (facts,heap) alternative

theorem source_sound {env : Environment} {memory : ByteArray} {facts : List Fact}
    {heap : Heap} {slot : Slot} {result : Incoming}
    (factsValid : FactsHold env.words facts) (known : heap.Holds env memory)
    {address width : UInt256}
    (hp : slot.start.eval env.words = some address) (hn : slot.size.eval env.words = some width)
    (accepted : source slot facts heap = some result) : result.source.Holds env memory := by
  cases resolved : heap.resolveUnder facts slot.start slot.size with
  | none => simp [source,resolved] at accepted
  | some value =>
    have shape : result = ⟨slot,⟨slot.start,slot.size,ByteIndexedRegion.consumer value slot.size⟩⟩ := by
      simpa [source,resolved] using accepted.symm
    rw [shape]
    exact ⟨address,width,hp,hn,ByteIndexedRegion.consumer_sound
      (Heap.resolveUnder_sound factsValid known 48 hp hn resolved) hn⟩

theorem source_target {facts : List Fact} {heap : Heap} {slot : Slot} {result : Incoming}
    (accepted : source slot facts heap = some result) : result.target = slot := by
  cases resolved : heap.resolveUnder facts slot.start slot.size with
  | none => simp [source,resolved] at accepted
  | some value =>
    have shape : result = ⟨slot,⟨slot.start,slot.size,ByteIndexedRegion.consumer value slot.size⟩⟩ := by
      simpa [source,resolved] using accepted.symm
    rw [shape]

theorem incoming_cons {facts : List Fact} {heap : Heap} {slot : Slot} {rest : List Slot}
    {result : List Incoming} (accepted : incoming (slot :: rest) facts heap = some result) :
    ∃ first later, source slot facts heap = some first ∧ incoming rest facts heap = some later ∧
      result = first :: later := by
  cases hs : source slot facts heap with
  | none => simp [incoming,hs] at accepted
  | some first =>
    cases hr : incoming rest facts heap with
    | none => simp [incoming,hs,hr] at accepted
    | some later =>
      exact ⟨first,later,rfl,rfl,by simpa [incoming,hs,hr] using accepted.symm⟩

theorem incoming_sources {facts : List Fact} {heap : Heap} {slots : List Slot}
    {result : List Incoming} (accepted : incoming slots facts heap = some result) :
    ∀ item ∈ result, ∃ slot ∈ slots, source slot facts heap = some item := by
  induction slots generalizing result with
  | nil => simp [incoming] at accepted; simp [accepted]
  | cons slot rest ih =>
    obtain ⟨first,later,hs,hr,rfl⟩ := incoming_cons accepted
    intro item member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨slot,List.mem_cons_self,hs⟩
    · obtain ⟨other,member,checked⟩ := ih hr item member
      exact ⟨other,List.mem_cons_of_mem slot member,checked⟩

theorem incoming_sound {env : Environment} {memory : ByteArray} {facts : List Fact}
    {heap : Heap} {slots : List Slot} {result : List Incoming}
    (factsValid : FactsHold env.words facts) (known : heap.Holds env memory)
    (total : ∀ slot ∈ slots, ByteQuery.scalarTotal slot.start = true ∧
      ByteQuery.scalarTotal slot.size = true)
    (accepted : incoming slots facts heap = some result) :
    ∀ item ∈ result, item.source.Holds env memory := by
  intro item member
  obtain ⟨slot,member,checked⟩ := incoming_sources accepted item member
  obtain ⟨address,hp⟩ := ByteQuery.scalarTotal_sound env.words slot.start (total slot member).1
  obtain ⟨width,hn⟩ := ByteQuery.scalarTotal_sound env.words slot.size (total slot member).2
  exact source_sound factsValid known hp hn checked

/-- This theorem covers the production incoming resolver followed by the
    actual simultaneous binder, with independently supplied heap/path facts.
    A missing complete predecessor region yields no conclusion. -/
theorem edge_sound {before after bound : Environment} {memory : ByteArray} {facts : List Fact}
    {heap : Heap} {slots : List Slot} {result : List Incoming}
    (factsValid : FactsHold before.words facts) (known : heap.Holds before memory)
    (total : ∀ slot ∈ slots, ByteQuery.scalarTotal slot.start = true ∧
      ByteQuery.scalarTotal slot.size = true)
    (resolved : incoming slots facts heap = some result)
    (accepted : ByteRegionPhi.transfer before after result = some bound) :
    ∀ item ∈ result, item.target.segment.Holds bound memory :=
  ByteRegionPhi.transfer_sound (incoming_sound factsValid known total resolved) accepted

theorem indexedOne_sound {env : Environment} {facts : List Fact}
    (factsValid : FactsHold env.words facts) {memory bytes : ByteArray}
    {current result : Current} (known : current.segment.Holds env memory)
    {point : Expr} {address : UInt256} {data : Value} {sequence : Sequence}
    (hp : point.eval env.words = some address)
    (computed : data.eval env = some sequence) (written : sequence.toBytes = bytes)
    (accepted : indexedOne facts current point data = some result) :
    result.segment.Holds env (MachineState.writeBytes memory bytes address.toNat) := by
  cases updated : ByteIndexedRegion.update facts current.segment point data with
  | none => simp [indexedOne,updated] at accepted
  | some next =>
    have parts : (next.start = current.slot.start ∧ next.size = current.slot.size) ∧
        result = {current with value := next.value} := by
      simpa [indexedOne,updated] using accepted.symm
    rw [parts.2]
    have contents := ByteIndexedRegion.update_sound factsValid known hp computed written updated
    have same : ({current with value := next.value} : Current).segment = next := by
      cases next
      simp only [Current.segment] at parts ⊢
      simp only [← parts.1.1,← parts.1.2]
    rw [same]
    exact contents

theorem writeOne_sound {env : Environment} {facts : List Fact}
    (factsValid : FactsHold env.words facts) {memory bytes : ByteArray}
    {current result : Current} (known : current.segment.Holds env memory)
    {point size : Expr} {address width : UInt256} {data : Value} {sequence : Sequence}
    (hp : point.eval env.words = some address) (hn : size.eval env.words = some width)
    (computed : data.eval env = some sequence) (written : sequence.toBytes = bytes)
    (extent : bytes.size = width.toNat)
    (accepted : writeOne facts current point size data = some result) :
    result.segment.Holds env (MachineState.writeBytes memory bytes address.toNat) := by
  by_cases separate : disjointWith facts current.slot.start current.slot.size point size
  · have same : result = current := by simpa [writeOne,separate] using accepted.symm
    rw [same]
    exact Segment.disjointUnder_write factsValid known hp hn extent separate
  · cases indexed : indexedOne facts current point data with
    | some next =>
      have same : result = next := by simpa [writeOne,separate,indexed] using accepted.symm
      rw [same]
      exact indexedOne_sound factsValid known hp computed written indexed
    | none =>
      by_cases small : (ByteRegionPatch.segment current.segment point data).value.nodes ≤ 128
      · have same : result = {current with value :=
            (ByteRegionPatch.segment current.segment point data).value} := by
          simpa [writeOne,separate,indexed,ByteRegionPatch.update,small] using accepted.symm
        rw [same]
        exact ByteRegionPatch.segment_sound known hp computed written
      · simp [writeOne,separate,indexed,ByteRegionPatch.update,small] at accepted

theorem write_sound {env : Environment} {facts : List Fact}
    (factsValid : FactsHold env.words facts) {memory bytes : ByteArray}
    {current : List Current} (known : ∀ item ∈ current, item.segment.Holds env memory)
    {point size : Expr} {address width : UInt256} {data : Value} {sequence : Sequence}
    (hp : point.eval env.words = some address) (hn : size.eval env.words = some width)
    (computed : data.eval env = some sequence) (written : sequence.toBytes = bytes)
    (extent : bytes.size = width.toNat) :
    ∀ item ∈ write facts current point size data,
      item.segment.Holds env (MachineState.writeBytes memory bytes address.toNat) := by
  intro result member
  obtain ⟨item,member,accepted⟩ := List.mem_filterMap.mp member
  exact writeOne_sound factsValid (known item member) hp hn computed written extent accepted

theorem returnedOne_sound {env : Environment} {memory out : ByteArray}
    {current result : Current} (known : current.segment.Holds env memory)
    {site : Nat} {point capacity : Expr} {address width : UInt256}
    (hp : point.eval env.words = some address) (hn : capacity.eval env.words = some width)
    (snapshot : env.sources .returndata site = out)
    (accepted : returnedOne current site point capacity = some result) :
    result.segment.Holds env (EVM.State.writeReturn memory out address.toNat width.toNat) := by
  by_cases small : (ByteRegionPatch.segment current.segment point (.returnedPrefix site capacity)).value.nodes ≤ 128
  · have same : result = {current with value :=
        (ByteRegionPatch.segment current.segment point (.returnedPrefix site capacity)).value} := by
      simpa [returnedOne,ByteRegionPatch.returned,ByteRegionPatch.update,small] using accepted.symm
    rw [same]
    exact ByteRegionPatch.segment_returned_sound known hp hn snapshot
  · simp [returnedOne,ByteRegionPatch.returned,ByteRegionPatch.update,small] at accepted

theorem returned_sound {env : Environment} {memory out : ByteArray}
    {current : List Current} (known : ∀ item ∈ current, item.segment.Holds env memory)
    {site : Nat} {point capacity : Expr} {address width : UInt256}
    (hp : point.eval env.words = some address) (hn : capacity.eval env.words = some width)
    (snapshot : env.sources .returndata site = out) :
    ∀ item ∈ returned current site point capacity,
      item.segment.Holds env (EVM.State.writeReturn memory out address.toNat width.toNat) := by
  intro result member
  obtain ⟨item,member,accepted⟩ := List.mem_filterMap.mp member
  exact returnedOne_sound (known item member) hp hn snapshot accepted

end Decompiler.MemoryBytes.ByteLoopRegions
