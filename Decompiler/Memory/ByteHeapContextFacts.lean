import Decompiler.Memory.ByteHeapContext
import Decompiler.Memory.ByteNormalizeFacts
import Decompiler.Memory.ByteTransfer
import Decompiler.Memory.ByteModularSeparationFacts
import Decompiler.Memory.ByteOrderFacts

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- Refined intervals and relative addresses share the same concrete natural
    separation contract. The modular branch needs its separate gap/extent
    proof; a shared base alone never licenses natural-window separation. -/
theorem disjointWith_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {p n q m : Expr} {pv nv qv mv : UInt256}
    (checked : disjointWith facts p n q m = true)
    (hp : p.eval env = some pv) (hn : n.eval env = some nv)
    (hq : q.eval env = some qv) (hm : m.eval env = some mv) :
    nv.toNat = 0 ∨ mv.toNat = 0 ∨ pv.toNat+nv.toNat ≤ qv.toNat ∨
      qv.toNat+mv.toNat ≤ pv.toNat := by
  simp only [disjointWith,Bool.or_eq_true] at checked
  rcases checked with (((old | interval) | relative) | modular) | order
  · exact disjoint_sound old hp hn hq hm
  · have a := boundsWith_sound env facts p valid hp
    have b := boundsWith_sound env facts q valid hq
    have an := boundsWith_sound env facts n valid hn
    have bn := boundsWith_sound env facts m valid hm
    have apart := MemoryRange.Range.disjoint_sound interval a b
    change (boundsWith facts n).lo ≤ nv.toNat ∧ nv.toNat ≤ (boundsWith facts n).hi at an
    change (boundsWith facts m).lo ≤ mv.toNat ∧ mv.toNat ≤ (boundsWith facts m).hi at bn
    rcases apart with empty | empty | left | right <;> omega
  · exact Or.inr (Or.inr (ByteNormalize.disjointUnder_sound valid relative hp hn hq hm))
  · exact Or.inr (Or.inr (ByteModularSeparation.disjoint_sound valid modular hp hn hq hm))
  · exact Or.inr (Or.inr (ByteOrder.disjoint_sound valid order hp hn hq hm))

theorem slicedUnder_resolves {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {memory : ByteArray} {offset off : Nat}
    {value : Value} {size total : Expr} {n m : UInt256}
    (sizeValue : size.eval env.words = some n) (totalValue : total.eval env.words = some m)
    (checked : ByteNormalize.withinUnder facts off size total = true)
    (known : value.Resolves env memory offset m.toNat) :
    (sliced value off size total).Resolves env memory (offset+off) n.toNat := by
  have covered := ByteNormalize.withinUnder_sound valid checked sizeValue totalValue
  unfold sliced
  split
  · rename_i same
    have parts : off = 0 ∧ size = total := by simpa using same
    obtain ⟨rfl,rfl⟩ := parts
    have equal : n = m := Option.some.inj (sizeValue.symm.trans totalValue)
    simpa [equal] using known
  · obtain ⟨sequence,computed,length,contents⟩ := known
    have maxSize : m.toNat < UInt256.size := m.val.isLt
    have offSmall : off < UInt256.size := by omega
    have offNat : (UInt256.ofNat off).toNat = off := Nat.mod_eq_of_lt offSmall
    refine ⟨sequence.slice off n.toNat,?_,rfl,?_⟩
    · simp [Value.eval,numeral,Expr.eval,computed,sizeValue,offNat]
    · apply Sequence.inMemory_slice contents
      omega

theorem Segment.disjointUnder_write {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {memory data : ByteArray}
    {segment : Segment} {p n : Expr} {destination size : UInt256}
    (known : segment.Holds env memory)
    (hp : p.eval env.words = some destination) (hn : n.eval env.words = some size)
    (dataSize : data.size = size.toNat)
    (checked : disjointWith facts segment.start segment.size p n = true) :
    segment.Holds env (MachineState.writeBytes memory data destination.toNat) := by
  obtain ⟨start,width,hs,hw,contents⟩ := known
  refine ⟨start,width,hs,hw,?_⟩
  apply Value.disjoint_write contents
  simpa only [dataSize] using disjointWith_sound valid checked hs hw hp hn

theorem Segment.survivorUnder_valid {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {memory : ByteArray}
    {segment result : Segment} {p n : Expr} {off count : Nat}
    (known : segment.Holds env memory)
    (hit : segment.survivorUnder facts p n off count = some result) :
    result.Holds env memory ∧ disjointWith facts result.start result.size p n = true := by
  by_cases coverage : count > 0 ∧ off+count ≤ (boundsWith facts segment.size).lo
  · cases ha : ByteNormalize.advanceUnder facts segment.start off with
    | none => simp [Segment.survivorUnder,guard,coverage,ha] at hit
    | some next =>
      by_cases separated : disjointWith facts next (numeral count) p n = true
      · have shape : result = ⟨next,numeral count,.slice segment.value (numeral off) (numeral count)⟩ := by
          simpa [Segment.survivorUnder,guard,coverage,ha,separated] using hit.symm
        rw [shape]
        refine ⟨?_,separated⟩
        obtain ⟨start,width,hs,hw,sequence,heval,hsize,contents⟩ := known
        obtain ⟨nextValue,nextEval,nextNat⟩ := ByteNormalize.advanceUnder_sound valid ha hs
        have bound := boundsWith_sound env.words facts segment.size valid hw
        change (boundsWith facts segment.size).lo ≤ width.toNat ∧
          width.toNat ≤ (boundsWith facts segment.size).hi at bound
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
      · simp [Segment.survivorUnder,guard,coverage,ha,separated,failure] at hit
  · simp [Segment.survivorUnder,guard,coverage,failure] at hit

/-- Any proposal accepted by the production fragment checker survives the
    actual write. No property of the endpoint proposal heuristic is assumed. -/
theorem Segment.eraseUnder_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {memory data : ByteArray}
    {segment result : Segment} {p n : Expr} {destination size : UInt256}
    (known : segment.Holds env memory)
    (hp : p.eval env.words = some destination) (hn : n.eval env.words = some size)
    (dataSize : data.size = size.toNat) (member : result ∈ segment.eraseUnder facts p n) :
    result.Holds env (MachineState.writeBytes memory data destination.toNat) := by
  by_cases apart : disjointWith facts segment.start segment.size p n = true
  · have same : result = segment := by simpa [Segment.eraseUnder,apart] using member
    rw [same]
    exact Segment.disjointUnder_write valid known hp hn dataSize apart
  · simp only [Segment.eraseUnder,ite_eq_right apart,List.mem_filterMap] at member
    obtain ⟨⟨off,count⟩,_,hit⟩ := member
    obtain ⟨fragment,separate⟩ := Segment.survivorUnder_valid valid known hit
    exact Segment.disjointUnder_write valid fragment hp hn dataSize separate

theorem Heap.eraseUnder_sound {env : Environment} {facts : List Fact}
    (factsValid : FactsHold env.words facts) {memory data : ByteArray} {heap : Heap}
    {p n : Expr} {destination size : UInt256}
    (valid : heap.Holds env memory)
    (hp : p.eval env.words = some destination) (hn : n.eval env.words = some size)
    (dataSize : data.size = size.toNat) :
    (heap.eraseUnder facts p n).Holds env (MachineState.writeBytes memory data destination.toNat) := by
  intro result member
  by_cases zero : n = numeral 0
  · have sizeZero : size.toNat = 0 := by
      have same : size = UInt256.ofNat 0 := by simpa [zero,numeral,Expr.eval] using hn.symm
      rw [same]
      rfl
    simp only [Heap.eraseUnder,beq_iff_eq,ite_eq_left zero] at member
    obtain ⟨start,width,hs,hw,contents⟩ := valid result member
    refine ⟨start,width,hs,hw,?_⟩
    exact Value.disjoint_write contents (Or.inr (Or.inl (dataSize.trans sizeZero)))
  · simp only [Heap.eraseUnder,beq_iff_eq,ite_eq_right zero] at member
    obtain ⟨old,oldMember,piece⟩ := List.mem_flatMap.mp (List.mem_of_mem_take member)
    exact Segment.eraseUnder_sound factsValid (valid old oldMember) hp hn dataSize piece

theorem Heap.writeUnder_sound {env : Environment} {facts : List Fact}
    (factsValid : FactsHold env.words facts) {memory data : ByteArray} {heap : Heap}
    {p n : Expr} {destination size : UInt256} {value : Value} {sequence : Sequence}
    (valid : heap.Holds env memory)
    (hp : p.eval env.words = some destination) (hn : n.eval env.words = some size)
    (computed : value.eval env = some sequence) (written : sequence.toBytes = data)
    (dataSize : data.size = size.toNat) :
    (heap.writeUnder facts p n value).Holds env
      (MachineState.writeBytes memory data destination.toNat) := by
  by_cases zero : n = numeral 0
  · simpa only [Heap.writeUnder,Heap.eraseUnder,beq_iff_eq,ite_eq_left zero] using
      (Heap.eraseUnder_sound factsValid valid hp hn dataSize)
  · intro result member
    simp only [Heap.writeUnder,beq_iff_eq,ite_eq_right zero] at member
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
    · exact Heap.eraseUnder_sound factsValid valid hp hn dataSize result old

theorem coverUnder_valid {facts : List Fact} {start size : Expr}
    {segments : List Segment} {s : Segment} {off : Nat}
    (hit : coverUnder facts start size segments = some (s,off)) :
    s ∈ segments ∧ ByteNormalize.distanceUnder facts s.start start = some off ∧
      ByteNormalize.withinUnder facts off size s.size = true := by
  induction segments with
  | nil => simp [coverUnder] at hit
  | cons first rest ih =>
    cases hd : ByteNormalize.distanceUnder facts first.start start with
    | none =>
      simp only [coverUnder,hd] at hit
      obtain ⟨member,dist,inside⟩ := ih hit
      exact ⟨List.mem_cons_of_mem _ member,dist,inside⟩
    | some k =>
      by_cases inside : ByteNormalize.withinUnder facts k size first.size = true
      · simp only [coverUnder,hd,inside,ite_true,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨List.mem_cons_self,hd,inside⟩
      · simp only [coverUnder,hd,ite_eq_right inside] at hit
        obtain ⟨member,dist,within⟩ := ih hit
        exact ⟨List.mem_cons_of_mem _ member,dist,within⟩

theorem Heap.coverUnder_resolves {env : Environment} {facts : List Fact}
    (factsValid : FactsHold env.words facts) {memory : ByteArray} {heap : Heap}
    {start size : Expr} {p n : UInt256} {s : Segment} {off : Nat}
    (valid : heap.Holds env memory) (hp : start.eval env.words = some p)
    (hn : size.eval env.words = some n)
    (hit : coverUnder facts start size heap.segments = some (s,off)) :
    (sliced s.value off size s.size).Resolves env memory p.toNat n.toNat := by
  obtain ⟨member,dist,within⟩ := coverUnder_valid hit
  obtain ⟨base,width,hbase,hwidth,known⟩ := valid s member
  have location := ByteNormalize.distanceUnder_sound factsValid dist hbase hp
  have resolved := slicedUnder_resolves factsValid hn hwidth within known
  simpa only [← location] using resolved

theorem prefixUnder_valid {facts : List Fact} {start : Expr} {width : Nat}
    {segments : List Segment} {segment : Segment} {off count : Nat}
    (hit : prefixUnder facts start width segments = some (segment,off,count)) :
    segment ∈ segments ∧ ByteNormalize.distanceUnder facts segment.start start = some off ∧
      off+count ≤ (boundsWith facts segment.size).lo ∧ 0 < count ∧ count ≤ width ∧
      (boundsWith facts start).hi+count < UInt256.size := by
  fun_induction prefixUnder facts start width segments with
  | case1 => simp at hit
  | case2 first rest delta hd countValue accepted =>
    simp only [Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    simp only [Bool.and_eq_true,decide_eq_true_eq] at accepted
    refine ⟨List.mem_cons_self,hd,?_,?_,?_,?_⟩ <;> omega
  | case3 first rest delta hd countValue rejected ih
  | case4 first rest hd ih =>
    obtain ⟨member,more⟩ := ih hit
    exact ⟨List.mem_cons_of_mem _ member,more⟩

theorem Heap.prefixUnder_resolves {env : Environment} {facts : List Fact}
    (factsValid : FactsHold env.words facts) {memory : ByteArray} {heap : Heap}
    {start : Expr} {width : Nat} {p : UInt256} {segment : Segment} {off count : Nat}
    (valid : heap.Holds env memory) (hp : start.eval env.words = some p)
    (hit : prefixUnder facts start width heap.segments = some (segment,off,count)) :
    (sliced segment.value off (numeral count) segment.size).Resolves env memory p.toNat count := by
  obtain ⟨member,dist,covered,positive,small,envelope⟩ := prefixUnder_valid hit
  obtain ⟨base,n,hbase,hn,known⟩ := valid segment member
  have location := ByteNormalize.distanceUnder_sound factsValid dist hbase hp
  have countBound : count < UInt256.size := by omega
  have countNat : (UInt256.ofNat count).toNat = count := Nat.mod_eq_of_lt countBound
  -- Use the semantic slice law directly: a fact about a literal may itself
  -- be refined, so syntactic equality with its unrefined range is unnecessary.
  unfold sliced
  split
  · rename_i same
    have parts : off = 0 ∧ numeral count = segment.size := by simpa using same
    have sizeValue : n = UInt256.ofNat count := by
      simpa only [← parts.2,numeral,Expr.eval,Option.some.injEq] using hn.symm
    rw [location,parts.1,Nat.add_zero]
    simpa only [sizeValue,countNat] using known
  · obtain ⟨sequence,computed,length,contents⟩ := known
    have widthBound := (boundsWith_sound env.words facts segment.size factsValid hn).1
    have nSmall : n.toNat < UInt256.size := n.val.isLt
    have offBound : off < UInt256.size := by omega
    have offNat : (UInt256.ofNat off).toNat = off := Nat.mod_eq_of_lt offBound
    refine ⟨sequence.slice off count,?_,rfl,?_⟩
    · simp [Value.eval,numeral,Expr.eval,computed,offNat,countNat]
    · rw [location]
      exact Sequence.inMemory_slice contents (by omega)

theorem Heap.contextualResolve_sound {env : Environment} {facts : List Fact}
    (factsValid : FactsHold env.words facts) {memory : ByteArray} {heap : Heap}
    (valid : heap.Holds env memory) (fuel : Nat) {start size : Expr} {p n : UInt256} {value : Value}
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    (hit : heap.contextualResolve facts start size fuel = some value) :
    value.Resolves env memory p.toNat n.toNat := by
  induction fuel generalizing start size p n value with
  | zero => simp [Heap.contextualResolve] at hit
  | succ remaining ih =>
    cases covered : coverUnder facts start size heap.segments with
    | some pair =>
      rcases pair with ⟨segment,off⟩
      have shape : value = sliced segment.value off size segment.size := by
        simpa [Heap.contextualResolve,covered] using hit.symm
      rw [shape]
      exact Heap.coverUnder_resolves factsValid valid hp hn covered
    | none =>
      cases chosenPrefix : prefixUnder facts start (boundsWith facts size).lo heap.segments with
      | none => simp [Heap.contextualResolve,covered,chosenPrefix] at hit
      | some triple =>
        rcases triple with ⟨segment,off,count⟩
        cases next : ByteNormalize.advanceUnder facts start count with
        | none => simp [Heap.contextualResolve,covered,chosenPrefix,next] at hit
        | some advanced =>
          obtain ⟨_,_,_,positive,small,envelope⟩ := prefixUnder_valid chosenPrefix
          have bound := (boundsWith_sound env.words facts size factsValid hn).1
          have withinSize : count ≤ n.toNat := by omega
          have countSmall : count < UInt256.size := by omega
          obtain ⟨rest,hrest,restNat⟩ := ByteNormalize.remainder_sound hn countSmall withinSize
          obtain ⟨address,haddress,addressNat⟩ := ByteNormalize.advanceUnder_sound factsValid next hp
          let remainder := ByteNormalize.remainder size count
          have tailSound (tail : Value)
              (found : ((heap.contextualResolve facts advanced remainder remaining).or
                (heap.resolve advanced remainder remaining)) = some tail) :
              tail.Resolves env memory (p.toNat+count) (n.toNat-count) := by
            cases hc : heap.contextualResolve facts advanced remainder remaining with
            | some v =>
                have same : v = tail := by simpa [hc] using found
                subst v
                simpa only [addressNat,restNat] using ih haddress hrest hc
            | none =>
                have found : heap.resolve advanced remainder remaining = some tail := by
                  simpa [hc] using found
                simpa only [addressNat,restNat] using Heap.resolve_sound valid remaining haddress hrest found
          simp [Heap.contextualResolve,covered,chosenPrefix,next] at hit
          change (((heap.contextualResolve facts advanced remainder remaining).or
            (heap.resolve advanced remainder remaining)).bind fun suffix =>
              some (.concat (sliced segment.value off (numeral count) segment.size) suffix)) =
                some value at hit
          cases tail : ((heap.contextualResolve facts advanced remainder remaining).or
              (heap.resolve advanced remainder remaining)) with
          | none => rw [tail] at hit; simp at hit
          | some suffix =>
              rw [tail] at hit
              have shape : value = .concat (sliced segment.value off (numeral count) segment.size) suffix := by
                simpa only [Option.bind_some,Option.some.injEq] using hit.symm
              rw [shape]
              have result := Value.concat_resolves (Heap.prefixUnder_resolves factsValid valid hp chosenPrefix)
                (tailSound suffix tail)
              have sum : count+(n.toNat-count) = n.toNat := by omega
              simpa only [sum] using result

/-- This is the actual ByteFlow sparse resolver, including its older fully
    checked fallback. FactsHold and Heap.Holds expose its frontend obligations;
    neither successful normalization nor queue closure substitutes for them. -/
theorem Heap.resolveUnder_sound {env : Environment} {facts : List Fact}
    (factsValid : FactsHold env.words facts) {memory : ByteArray} {heap : Heap}
    (valid : heap.Holds env memory) (fuel : Nat) {start size : Expr} {p n : UInt256} {value : Value}
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    (hit : heap.resolveUnder facts start size fuel = some value) :
    value.Resolves env memory p.toNat n.toNat := by
  cases contextual : heap.contextualResolve facts start size fuel with
  | some result =>
      have same : result = value := by simpa [Heap.resolveUnder,contextual] using hit
      subst result
      exact Heap.contextualResolve_sound factsValid valid fuel hp hn contextual
  | none =>
      have fallback : heap.resolve start size fuel = some value := by
        simpa [Heap.resolveUnder,contextual] using hit
      exact Heap.resolve_sound valid fuel hp hn fallback

end Decompiler.MemoryBytes
