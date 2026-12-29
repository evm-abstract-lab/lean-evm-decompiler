import Decompiler.Memory.ByteFacts

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- An exact byte region survives an unrelated concrete write. Zero-length
    intervals are covered explicitly, including writes beyond current memory. -/
theorem Value.disjoint_write {env : Environment} {memory data : ByteArray}
    {offset size destination : Nat} {value : Value}
    (known : value.Resolves env memory offset size)
    (apart : size = 0 ∨ data.size = 0 ∨ offset+size ≤ destination ∨
      destination+data.size ≤ offset) :
    value.Resolves env (MachineState.writeBytes memory data destination) offset size := by
  obtain ⟨sequence,computed,length,contents⟩ := known
  refine ⟨sequence,computed,length,?_⟩
  intro i inside
  have absent : ¬(destination ≤ offset+i ∧ offset+i < destination+data.size) := by
    rcases apart with empty | empty | left | right <;> omega
  rw [MachineState.writeBytes_getElem?_getD,ite_eq_right absent]
  exact contents i inside

theorem Segment.disjoint_write {env : Environment} {memory data : ByteArray}
    {segment : Segment} {p n : Expr} {destination size : UInt256}
    (known : segment.Holds env memory)
    (hp : p.eval env.words = some destination) (hn : n.eval env.words = some size)
    (dataSize : data.size = size.toNat)
    (checked : disjoint segment.start segment.size p n = true) :
    segment.Holds env (MachineState.writeBytes memory data destination.toNat) := by
  obtain ⟨start,width,hs,hw,contents⟩ := known
  refine ⟨start,width,hs,hw,?_⟩
  apply Value.disjoint_write contents
  simpa only [dataSize] using disjoint_sound checked hs hw hp hn

/-- A retained fragment is checked independently of the algorithm proposing
    its endpoints. It still has its old content and is disjoint from the write. -/
theorem Segment.survivor_valid {env : Environment} {memory : ByteArray}
    {segment result : Segment} {p n : Expr} {off count : Nat}
    (known : segment.Holds env memory)
    (hit : segment.survivor p n off count = some result) :
    result.Holds env memory ∧ disjoint result.start result.size p n = true := by
  by_cases coverage : count > 0 ∧ off+count ≤ (bounds segment.size).lo
  · cases ha : advance segment.start off with
    | none => simp [Segment.survivor,guard,coverage,ha] at hit
    | some next =>
      by_cases separated : disjoint next (numeral count) p n = true
      · have shape : result = ⟨next,numeral count,.slice segment.value (numeral off) (numeral count)⟩ := by
          simpa [Segment.survivor,guard,coverage,ha,separated] using hit.symm
        rw [shape]
        refine ⟨?_,separated⟩
        obtain ⟨start,width,hs,hw,sequence,heval,hsize,contents⟩ := known
        obtain ⟨nextValue,nextEval,nextNat⟩ := advance_sound ha hs
        have bound := bounds_sound env.words segment.size hw
        change (bounds segment.size).lo ≤ width.toNat ∧ width.toNat ≤ (bounds segment.size).hi at bound
        have covered : off+count ≤ width.toNat := by omega
        have wordBound : width.toNat < UInt256.size := width.val.isLt
        have offSmall : off < UInt256.size := by omega
        have countSmall : count < UInt256.size := by omega
        have offNat : (UInt256.ofNat off).toNat = off := Nat.mod_eq_of_lt offSmall
        have countNat : (UInt256.ofNat count).toNat = count := Nat.mod_eq_of_lt countSmall
        refine ⟨nextValue,UInt256.ofNat count,nextEval,rfl,sequence.slice off count,?_,?_,?_⟩
        · simp [Value.eval,numeral,Expr.eval,heval,offNat,countNat]
        · change count = (UInt256.ofNat count).toNat
          exact countNat.symm
        · rw [nextNat]
          exact Sequence.inMemory_slice contents (by omega)
      · simp [Segment.survivor,guard,coverage,ha,separated,failure] at hit
  · simp [Segment.survivor,guard,coverage,failure] at hit

theorem Segment.erase_sound {env : Environment} {memory data : ByteArray}
    {segment result : Segment} {p n : Expr} {destination size : UInt256}
    (known : segment.Holds env memory)
    (hp : p.eval env.words = some destination) (hn : n.eval env.words = some size)
    (dataSize : data.size = size.toNat) (member : result ∈ segment.erase p n) :
    result.Holds env (MachineState.writeBytes memory data destination.toNat) := by
  by_cases apart : disjoint segment.start segment.size p n = true
  · have same : result = segment := by simpa [Segment.erase,apart] using member
    rw [same]
    exact Segment.disjoint_write known hp hn dataSize apart
  · simp only [Segment.erase,ite_eq_right apart,List.mem_filterMap] at member
    obtain ⟨⟨off,count⟩,_,hit⟩ := member
    obtain ⟨fragment,separate⟩ := Segment.survivor_valid known hit
    exact Segment.disjoint_write fragment hp hn dataSize separate

/-- Erasing a may-write region leaves only facts that hold after every write
    of that width, regardless of the new byte content. -/
theorem Heap.erase_sound {env : Environment} {memory data : ByteArray} {heap : Heap}
    {p n : Expr} {destination size : UInt256}
    (valid : heap.Holds env memory)
    (hp : p.eval env.words = some destination) (hn : n.eval env.words = some size)
    (dataSize : data.size = size.toNat) :
    (heap.erase p n).Holds env (MachineState.writeBytes memory data destination.toNat) := by
  intro result member
  by_cases zero : n = numeral 0
  · have sizeZero : size.toNat = 0 := by
      have same : size = UInt256.ofNat 0 := by simpa [zero,numeral,Expr.eval] using hn.symm
      rw [same]
      rfl
    simp only [Heap.erase,beq_iff_eq,ite_eq_left zero] at member
    obtain ⟨start,width,hs,hw,contents⟩ := valid result member
    refine ⟨start,width,hs,hw,?_⟩
    exact Value.disjoint_write contents (Or.inr (Or.inl (dataSize.trans sizeZero)))
  · simp only [Heap.erase,beq_iff_eq,ite_eq_right zero] at member
    obtain ⟨old,oldMember,piece⟩ := List.mem_flatMap.mp (List.mem_of_mem_take member)
    exact Segment.erase_sound (valid old oldMember) hp hn dataSize piece

/-- A new segment is truthful when its denotation is exactly the bytes written
    at this checkpoint. Existing saved values must keep their interpretation;
    freshness of their bindings remains a frontend obligation. -/
theorem Heap.write_sound {env : Environment} {memory data : ByteArray} {heap : Heap}
    {p n : Expr} {destination size : UInt256} {value : Value} {sequence : Sequence}
    (valid : heap.Holds env memory)
    (hp : p.eval env.words = some destination) (hn : n.eval env.words = some size)
    (computed : value.eval env = some sequence) (written : sequence.toBytes = data)
    (dataSize : data.size = size.toNat) :
    (heap.write p n value).Holds env (MachineState.writeBytes memory data destination.toNat) := by
  by_cases zero : n = numeral 0
  · simpa only [Heap.write,Heap.erase,beq_iff_eq,ite_eq_left zero] using
      (Heap.erase_sound valid hp hn dataSize)
  · intro result member
    simp only [Heap.write,beq_iff_eq,ite_eq_right zero] at member
    have member := List.mem_of_mem_take member
    rcases List.mem_cons.mp member with same | old
    · subst result
      refine ⟨destination,size,hp,hn,sequence,computed,?_,?_⟩
      · rw [← Sequence.toBytes_size sequence,written,dataSize]
      · intro i inside
        have len : i < data.size := by simpa only [← written,Sequence.toBytes_size] using inside
        rw [MachineState.writeBytes_getElem?_getD,ite_eq_left (by omega)]
        have offset : destination.toNat+i-destination.toNat = i := by omega
        rw [offset,← written,Sequence.toBytes_at]
    · exact Heap.erase_sound valid hp hn dataSize result old

end Decompiler.MemoryBytes
