import Decompiler.Memory.ByteIndexedRegion
import Decompiler.Memory.ByteQueryFacts
import Decompiler.Memory.ByteImageFacts
import Decompiler.Memory.ByteContext

namespace Decompiler.MemoryBytes.ByteIndexedRegion

open EvmSemantics

theorem wordBytes_eval (env : SSA.Ref → UInt256) {count : Expr} {n : UInt256}
    (actual : count.eval env = some n) :
    (wordBytes count).eval env = some (UInt256.mul n 32) := by
  rw [wordBytes,Expr.eval_foldBinary]
  simp [Expr.eval,Word.binary,numeral,actual]
  rfl

theorem relative_eval (env : SSA.Ref → UInt256) (base point : Expr) :
    (relative base point).eval env = (Expr.binary 3 point base).eval env := by
  let candidate := Reading.WordLayout.normalize
    (.binary 3 (Reading.WordLayout.normalize point) (Reading.WordLayout.normalize base))
  have normalized : candidate.eval env = (Expr.binary 3 point base).eval env := by
    dsimp only [candidate]
    rw [Reading.WordLayout.normalize_eval]
    simp only [Expr.eval,Reading.WordLayout.normalize_eval]
  change (match candidate with
    | .binary op left right => (Expr.reduceBinary op left right).val
    | other => other).eval env = _
  cases shape : candidate <;> rw [shape] at normalized
  case binary op left right =>
    exact ((Expr.reduceBinary op left right).property env).trans normalized
  all_goals exact normalized

theorem inside_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {index count : Expr} {i n : UInt256}
    (accepted : inside facts index count = true)
    (hi : index.eval env = some i) (hn : count.eval env = some n) :
    i.toNat < n.toNat := by
  simp only [inside,Bool.or_eq_true,decide_eq_true_eq] at accepted
  rcases accepted with apart | related
  · have bi := boundsWith_sound env facts index valid hi
    have bn := boundsWith_sound env facts count valid hn
    change _ ≤ i.toNat ∧ i.toNat ≤ _ at bi
    change _ ≤ n.toNat ∧ n.toNat ≤ _ at bn
    omega
  · have compare : (Expr.binary 0x10 index count).eval env = some (UInt256.lt i n) := by
      simp [Expr.eval,Word.binary,hi,hn]
    have known := boundsWith_sound env facts (.binary 0x10 index count) valid compare
    change _ ≤ (UInt256.lt i n).toNat ∧ _ at known
    by_cases within : i.toNat < n.toNat
    · exact within
    · simp only [UInt256.lt,if_neg within] at known
      change _ ≤ 0 ∧ _ at known
      omega

/-- This validates the actual executable check, including its count proposal,
    both ADD operand orders, direct index zero, and the correlated path fact.
    The result is a natural byte address and a wholly contained word window;
    modular word identities alone would not establish either conclusion. -/
theorem checked_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {segment : Segment} {point count index : Expr}
    {base width address : UInt256}
    (accepted : checked facts segment point count index = true)
    (hb : segment.start.eval env = some base) (hw : segment.size.eval env = some width)
    (hp : point.eval env = some address) :
    ∃ offset, (wordBytes index).eval env = some offset ∧
      address.toNat = base.toNat + offset.toNat ∧ offset.toNat + 32 ≤ width.toNat := by
  simp only [checked,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,or_assoc]
    at accepted
  obtain ⟨countTotal,indexTotal,widthShape,addressShape,nowrap,within⟩ := accepted
  obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env count countTotal
  obtain ⟨i,hi⟩ := ByteQuery.scalarTotal_sound env index indexTotal
  have inBounds := inside_sound valid within hi hn
  have countBounds := boundsWith_sound env facts count valid hn
  have baseBounds := boundsWith_sound env facts segment.start valid hb
  change _ ≤ n.toNat ∧ n.toNat ≤ _ at countBounds
  change _ ≤ base.toNat ∧ base.toNat ≤ _ at baseBounds
  have mulFits : n.toNat * 32 < UInt256.size := by omega
  have indexFits : i.toNat * 32 < UInt256.size := by omega
  have additionFits : base.toNat + i.toNat * 32 < UInt256.size := by omega
  have countNat : (UInt256.mul n 32).toNat = n.toNat * 32 := by
    change (n.toNat * 32) % UInt256.size = _
    exact Nat.mod_eq_of_lt mulFits
  have indexNat : (UInt256.mul i 32).toNat = i.toNat * 32 := by
    change (i.toNat * 32) % UInt256.size = _
    exact Nat.mod_eq_of_lt indexFits
  have widthEq : width = UInt256.mul n 32 := by
    rcases widthShape with direct | reverse
    · rw [direct] at hw
      exact Option.some.inj (hw.symm.trans (wordBytes_eval env hn))
    · rw [reverse,Expr.eval_foldBinary] at hw
      have reversed : width = UInt256.mul (UInt256.ofNat 32) n := by
        simpa [Expr.eval,Word.binary,numeral,hn] using hw.symm
      rw [reversed]
      apply congrArg UInt256.mk
      apply Fin.ext
      change (32*n.toNat)%UInt256.size = (n.toNat*32)%UInt256.size
      rw [Nat.mul_comm]
  refine ⟨UInt256.mul i 32,wordBytes_eval env hi,?_,?_⟩
  · rcases addressShape with direct | reverse | ⟨zero,same⟩ | relativeShape
    · rw [direct,Expr.eval_foldBinary] at hp
      have addressEq : address = UInt256.add base (UInt256.mul i 32) := by
        simpa [Expr.eval,Word.binary,hb,wordBytes_eval env hi] using hp.symm
      rw [addressEq]
      change (base.toNat+(UInt256.mul i 32).toNat)%UInt256.size = _
      rw [indexNat,Nat.mod_eq_of_lt additionFits]
    · rw [reverse,Expr.eval_foldBinary] at hp
      have addressEq : address = UInt256.add (UInt256.mul i 32) base := by
        simpa [Expr.eval,Word.binary,hb,wordBytes_eval env hi] using hp.symm
      rw [addressEq]
      change ((UInt256.mul i 32).toNat+base.toNat)%UInt256.size = _
      rw [indexNat,Nat.add_comm (i.toNat*32),Nat.mod_eq_of_lt additionFits]
    · have indexZero : i = UInt256.ofNat 0 := by simpa [zero,numeral,Expr.eval] using hi.symm
      have addressEq : address = base := Option.some.inj (hp.symm.trans (same ▸ hb))
      have zeroNat : i.toNat = 0 := by rw [indexZero]; rfl
      rw [addressEq,indexNat,zeroNat]
      omega
    · have difference : UInt256.sub address base = UInt256.mul i 32 := by
        have same := relative_eval env segment.start point
        rw [relativeShape,wordBytes_eval env hi] at same
        simpa [Expr.eval,Word.binary,hp,hb] using same.symm
      have addressEq : address = UInt256.add base (UInt256.mul i 32) := by
        have restored := congrArg (fun value => UInt256.add value base) difference
        rw [Reading.WordLayout.sub_add_cancel,Reading.WordLayout.add_comm] at restored
        exact restored
      rw [addressEq]
      change (base.toNat+(UInt256.mul i 32).toNat)%UInt256.size = _
      rw [indexNat,Nat.mod_eq_of_lt additionFits]
  · rw [indexNat,widthEq,countNat]
    omega

theorem access_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {segment : Segment} {point index : Expr}
    {base width address : UInt256} (accepted : access facts segment point = some index)
    (hb : segment.start.eval env = some base) (hw : segment.size.eval env = some width)
    (hp : point.eval env = some address) :
    ∃ offset, (wordBytes index).eval env = some offset ∧
      address.toNat = base.toNat + offset.toNat ∧ offset.toNat + 32 ≤ width.toNat := by
  cases hc : countOf segment.size with
  | none => simp [access,hc] at accepted
  | some count =>
    cases hi : indexOf segment.start point with
    | none => simp [access,hc,hi] at accepted
    | some candidate =>
      by_cases h : checked facts segment point count candidate = true
      · have same : candidate = index := by simpa [access,hc,hi,h,guard] using accepted
        subst candidate
        exact checked_sound valid h hb hw hp
      · simp [access,hc,hi,h,guard,failure] at accepted

theorem querySegment_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {segment : Segment} {memory : ByteArray}
    (known : segment.Holds env memory) {point : Expr} {address : UInt256} {result : Value}
    (hp : point.eval env.words = some address)
    (accepted : querySegment facts segment point = some result) :
    result.Resolves env memory address.toNat 32 := by
  obtain ⟨base,width,hb,hw,old,evaluated,size,contents⟩ := known
  cases ha : access facts segment point with
  | none => simp [querySegment,ha] at accepted
  | some index =>
    have resultEq : result = .imageSlice segment.value (wordBytes index) (numeral 32) := by
      simpa [querySegment,ha] using accepted.symm
    subst result
    obtain ⟨offset,ho,addressEq,covered⟩ := access_sound valid ha hb hw hp
    refine ⟨old.slice offset.toNat 32,?_,rfl,?_⟩
    · simp [Value.eval,evaluated,ho,numeral,Expr.eval]
      rfl
    · rw [addressEq]
      apply Sequence.inMemory_slice contents
      omega

theorem query_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {heap : Heap} {memory : ByteArray}
    (known : heap.Holds env memory) {point size : Expr} {address width : UInt256} {result : Value}
    (hp : point.eval env.words = some address) (hn : size.eval env.words = some width)
    (accepted : query facts heap point size = some result) :
    result.Resolves env memory address.toNat width.toNat := by
  by_cases sizeEq : size = numeral 32
  · have widthEq : width = UInt256.ofNat 32 := by simpa [sizeEq,numeral,Expr.eval] using hn.symm
    subst width
    simp only [query,sizeEq,beq_self_eq_true,guard,bind,pure] at accepted
    obtain ⟨earlier,segment,later,shape,hit,_⟩ := List.findSome?_eq_some_iff.mp accepted
    have member : segment ∈ heap.segments := by rw [shape]; simp
    exact querySegment_sound valid (known segment member) hp hit
  · simp [query,sizeEq,guard,failure] at accepted

theorem consumer_sound {env : Environment} {memory : ByteArray} {value : Value}
    {size : Expr} {width : UInt256} {offset : Nat}
    (known : value.Resolves env memory offset width.toNat)
    (actual : size.eval env.words = some width) :
    (consumer value size).Resolves env memory offset width.toNat := by
  cases value with
  | imageWrite previous start words data =>
    obtain ⟨sequence,evaluated,length,contents⟩ := known
    refine ⟨sequence.slice 0 width.toNat,?_,rfl,?_⟩
    · change (Value.imageSlice (.imageWrite previous start words data) (numeral 0) size).eval env = _
      rw [Value.eval]
      simp only [numeral,Expr.eval,actual]
      rw [evaluated]
      rfl
    · simpa only [Nat.add_zero] using
        (Sequence.inMemory_slice (p := 0) (n := width.toNat) contents (by omega))
  | _ => exact known

/-- The local region update needs only the preceding bytes of this region,
    not a complete zero-initialized heap image. It preserves the old region's
    extent because the checked element write lies entirely inside it. -/
theorem Sequence.inMemory_update {old data : Sequence} {memory bytes : ByteArray}
    {base offset : Nat} (known : old.InMemory memory base)
    (written : data.toBytes = bytes) (covered : offset + data.size ≤ old.size) :
    (old.imageWrite offset false data).InMemory
      (MachineState.writeBytes memory bytes (base+offset)) base := by
  intro i inside
  change i < max old.size (offset+data.size) at inside
  rw [Nat.max_eq_left covered] at inside
  have dataSize : bytes.size = data.size := by rw [← written,Sequence.toBytes_size]
  rw [Sequence.imageWrite_contiguous,MachineState.writeBytes_getElem?_getD]
  by_cases hit : offset ≤ i ∧ i-offset < data.size
  · rw [if_pos hit,if_pos (by omega)]
    have relative : base+i-(base+offset) = i-offset := by omega
    rw [relative,← written,Sequence.toBytes_at]
  · rw [if_neg hit,if_neg (by omega)]
    exact known i inside

theorem update_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {segment result : Segment} {memory bytes : ByteArray}
    (known : segment.Holds env memory) {point : Expr} {address : UInt256}
    {value : Value} {data : Sequence} (hp : point.eval env.words = some address)
    (computed : value.eval env = some data) (written : data.toBytes = bytes)
    (accepted : update facts segment point value = some result) :
    result.Holds env (MachineState.writeBytes memory bytes address.toNat) := by
  by_cases width : ByteQuery.width value = some (numeral 32)
  · cases ha : access facts segment point with
    | none => simp [update,width,ha,guard] at accepted
    | some index =>
      by_cases small : (Value.imageWrite segment.value (wordBytes index) false value).nodes ≤ 128
      · have resultEq : result =
          ⟨segment.start,segment.size,.imageWrite segment.value (wordBytes index) false value⟩ := by
          simpa [update,width,ha,small,guard] using accepted.symm
        subst result
        obtain ⟨base,length,hb,hl,old,evaluated,size,contents⟩ := known
        obtain ⟨offset,ho,addressEq,covered⟩ := access_sound valid ha hb hl hp
        have dataSize : data.size = 32 :=
          ByteQuery.width_sound width computed (n := UInt256.ofNat 32) rfl
        refine ⟨base,length,hb,hl,old.imageWrite offset.toNat false data,?_,?_,?_⟩
        · simp [Value.eval,evaluated,ho,computed,guard]
        · change max old.size (offset.toNat+data.size) = length.toNat
          rw [Nat.max_eq_left (by omega),size]
        · rw [addressEq]
          exact Sequence.inMemory_update contents written (by omega)
      · simp [update,width,ha,small,guard,failure] at accepted
  · simp [update,width,guard,failure] at accepted

/-- Augmentation consumes the caller's independently checked ordinary write.
    Every additional parent region is proved against the same concrete bytes,
    including aliases of other views; no object-disjointness axiom is used. -/
theorem write_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {before afterWrite : Heap} {memory bytes : ByteArray}
    (old : before.Holds env memory) {point size : Expr} {address : UInt256}
    {value : Value} {data : Sequence} (hp : point.eval env.words = some address)
    (computed : value.eval env = some data) (written : data.toBytes = bytes)
    (after : afterWrite.Holds env (MachineState.writeBytes memory bytes address.toNat)) :
    (write facts before afterWrite point size value).Holds env
      (MachineState.writeBytes memory bytes address.toNat) := by
  by_cases width : size = numeral 32
  · intro segment member
    simp only [write,beq_iff_eq,if_pos width] at member
    rcases List.mem_append.mp (List.mem_of_mem_take member) with front | retained
    · rcases List.mem_append.mp front with newest | updated
      · exact after segment (List.mem_of_mem_take newest)
      · obtain ⟨previous,member,accepted⟩ := List.mem_filterMap.mp updated
        exact update_sound valid (old previous member) hp computed written accepted
    · exact after segment (List.mem_of_mem_drop retained)
  · simpa only [write,beq_iff_eq,if_neg width] using after

/-- An indexed read immediately following the same indexed write returns the
    exact new element. This is the byte-level array.get(array.set(...)) law;
    it remains a finite symbolic sequence regardless of the array length. -/
theorem Sequence.update_same (old data : Sequence) (index : Nat) (width : data.size = 32) :
    ((old.imageWrite (32*index) false data).slice (32*index) 32).Equivalent data := by
  refine ⟨by simpa only [Sequence.slice] using width.symm,?_⟩
  intro i
  by_cases inside : i < 32
  · rw [Sequence.slice_at inside,Sequence.imageWrite_contiguous,if_pos (by omega)]
    congr 1
    omega
  · simp [Sequence.at,Sequence.slice,width,inside]

/-- Distinct word indices select disjoint natural windows. An update does not
    change any other element of the region; this law needs no equality of
    independent pointer bounds and no source-language array type. -/
theorem Sequence.update_other (old data : Sequence) (index other : Nat)
    (width : data.size = 32) (different : index ≠ other) :
    ((old.imageWrite (32*index) false data).slice (32*other) 32).Equivalent
      (old.slice (32*other) 32) := by
  refine ⟨rfl,?_⟩
  intro i
  by_cases inside : i < 32
  · rw [Sequence.slice_at inside,Sequence.slice_at inside,Sequence.imageWrite_contiguous]
    rw [if_neg (by omega)]
  · simp [Sequence.at,Sequence.slice,inside]

end Decompiler.MemoryBytes.ByteIndexedRegion
