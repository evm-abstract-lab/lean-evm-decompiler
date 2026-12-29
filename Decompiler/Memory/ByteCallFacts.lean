import Decompiler.Memory.ByteCall
import Decompiler.Memory.ByteNormalizeFacts

namespace Decompiler.MemoryBytes.ByteCall

open EvmSemantics

/-- The region contract records only bytes actually written by this dynamic
    call. It says nothing about the old tail or unrelated memory. Snapshot,
    scalar and path-fact agreement remain explicit analysis obligations. -/
def ReturnedWindow.Holds (window : ReturnedWindow) (env : Environment)
    (memory : ByteArray) : Prop :=
  ∃ p n, window.start.eval env.words = some p ∧ window.capacity.eval env.words = some n ∧
    (∀ length ∈ window.lengths,
      length.eval env.words = some (UInt256.ofNat (env.sources .returndata window.site).size)) ∧
    ∀ index, index < min (env.sources .returndata window.site).size n.toNat →
      memory[p.toNat+index]?.getD 0 = (env.sources .returndata window.site)[index]?.getD 0

/-- The real EVM writeReturn creates the exact partial-region invariant even
    when no complete old image is available. Empty, short, full and reverted
    return buffers use the same theorem; the flag is deliberately irrelevant. -/
theorem returned_holds {env : Environment} {site : Nat} {start capacity : Expr}
    {p n : UInt256} (hp : start.eval env.words = some p) (hn : capacity.eval env.words = some n)
    (memory out : ByteArray) (snapshot : env.sources .returndata site = out) :
    (ReturnedWindow.mk site start capacity []).Holds env
      (EVM.State.writeReturn memory out p.toNat n.toNat) := by
  refine ⟨p,n,hp,hn,by simp,?_⟩
  intro index inside
  simp only [snapshot] at inside ⊢
  rw [← Sequence.imageWrite_writeReturn (Sequence.ofBytes memory) memory out
    (Sequence.ofBytes_at memory) p.toNat n.toNat (p.toNat+index)]
  have hit : p.toNat ≤ p.toNat+index ∧
      p.toNat+index-p.toNat < ((Sequence.ofBytes out).slice 0 (min out.size n.toNat)).size := by
    simpa only [Sequence.slice,Nat.add_sub_cancel_left] using
      And.intro (Nat.le_add_right p.toNat index) inside
  rw [Sequence.imageWrite_contiguous,ite_eq_left hit]
  simp only [Nat.add_sub_cancel_left]
  rw [Sequence.slice_at inside,Sequence.ofBytes_at]
  simp

/-- A word-sized RETURNDATASIZE is always at most the natural byte-array
    length, including hypothetical arrays larger than a word. The recovery
    proof therefore needs no unstated non-wrapping return-length assumption. -/
theorem length_word_le (bytes : ByteArray) : (UInt256.ofNat bytes.size).toNat ≤ bytes.size :=
  Nat.mod_le _ _

theorem ReturnedWindow.query_sound {window : ReturnedWindow} {env : Environment}
    {memory : ByteArray} (holds : window.Holds env memory) {facts : List Fact}
    (valid : FactsHold env.words facts) {start size : Expr} {p n : UInt256}
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    {value : Value} (selected : window.query facts start size = some value) :
    value.Resolves env memory p.toNat n.toNat := by
  obtain ⟨base,capacity,hbase,hcapacity,lengths,contents⟩ := holds
  cases gap : ByteNormalize.distanceUnder facts window.start start with
  | none => simp [query,gap] at selected
  | some offset =>
    have checked : ByteNormalize.withinUnder facts offset size window.capacity = true ∧
        window.lengths.any (ByteNormalize.withinUnder facts offset size) = true ∧
        Value.source .returndata window.site (numeral offset) size = value := by
      simpa [query,gap,guard,Option.bind_eq_some_iff,and_assoc] using selected
    obtain ⟨length,present,covered⟩ := List.any_eq_true.mp checked.2.1
    have withinCapacity := ByteNormalize.withinUnder_sound valid checked.1 hn hcapacity
    have withinWord := ByteNormalize.withinUnder_sound valid covered hn (lengths length present)
    have withinReturn : offset+n.toNat ≤ (env.sources .returndata window.site).size :=
      Nat.le_trans withinWord (length_word_le _)
    have offsetBound : offset < UInt256.size := by
      have bound := capacity.val.isLt
      change capacity.toNat < UInt256.size at bound
      omega
    have offsetNat : (UInt256.ofNat offset).toNat = offset := Nat.mod_eq_of_lt offsetBound
    have position := ByteNormalize.distanceUnder_sound valid gap hbase hp
    rw [← checked.2.2]
    refine ⟨(Sequence.ofBytes (env.sources .returndata window.site)).slice offset n.toNat,?_,rfl,?_⟩
    · simp [Value.eval,numeral,Expr.eval,hn,offsetNat,Nat.not_lt.mpr withinReturn]
    · intro index inside
      change index < n.toNat at inside
      rw [Sequence.slice_at inside,Sequence.ofBytes_at,position]
      simpa [Nat.add_assoc] using contents (offset+index) (by omega)

/-- The production list search can use any retained region, with the exact
    same checker and assumptions as a single-window query. -/
theorem resolve_sound {windows : List ReturnedWindow} {env : Environment} {memory : ByteArray}
    (holds : ∀ window ∈ windows, window.Holds env memory) {facts : List Fact}
    (valid : FactsHold env.words facts) {start size : Expr} {p n : UInt256}
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    {value : Value} (selected : resolve windows facts start size = some value) :
    value.Resolves env memory p.toNat n.toNat := by
  induction windows with
  | nil => simp [resolve] at selected
  | cons first rest ih =>
      cases result : first.query facts start size with
      | none =>
          apply ih (fun window member => holds window (by simp [member]))
          simpa [resolve,List.findSome?,result] using selected
      | some bytes =>
          have same : bytes = value := by simpa [resolve,List.findSome?,result] using selected
          subst value
          exact first.query_sound (holds first (by simp)) valid hp hn result

/-- Every region retained by the production invalidator survives any actual
    write inside the supplied capacity. This covers full stores/copies and
    another call's possibly shorter prefix with the same contract. -/
theorem erase_holds {windows : List ReturnedWindow} {window : ReturnedWindow}
    {env : Environment} {memory bytes : ByteArray} (holds : window.Holds env memory)
    {facts : List Fact} (valid : FactsHold env.words facts)
    {start size : Expr} {p n : UInt256}
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    (width : bytes.size ≤ n.toNat)
    (kept : window ∈ erase windows facts start size) :
    window.Holds env (MachineState.writeBytes memory bytes p.toNat) := by
  obtain ⟨base,capacity,hbase,hcapacity,lengths,contents⟩ := holds
  have separated : bytes.size = 0 ∨
      base.toNat+capacity.toNat ≤ p.toNat ∨ p.toNat+n.toNat ≤ base.toNat := by
    unfold erase at kept
    split at kept
    · rename_i empty
      have equal : size = numeral 0 := by simpa only [beq_iff_eq] using empty
      have zero : n = UInt256.ofNat 0 := by simpa [equal,numeral,Expr.eval] using hn.symm
      have actual : n.toNat = 0 := by rw [zero]; rfl
      exact Or.inl (by omega)
    · exact Or.inr (ByteNormalize.disjointUnder_sound valid
        (List.mem_filter.mp kept).2 hbase hcapacity hp hn)
  refine ⟨base,capacity,hbase,hcapacity,lengths,?_⟩
  intro index inside
  rw [MachineState.writeBytes_getElem?_getD,ite_eq_right]
  · exact contents index inside
  · rcases separated with empty | before | after <;> omega

/-- Recording an actual size sample preserves the same partial memory
    region. Its equality is explicitly tied to this call's full snapshot;
    a newer call's RETURNDATASIZE cannot justify an older output region. -/
theorem observeLength_holds {windows : List ReturnedWindow} {env : Environment}
    {memory : ByteArray} (holds : ∀ window ∈ windows, window.Holds env memory)
    {site : Nat} {length : Expr}
    (sampled : length.eval env.words = some (UInt256.ofNat (env.sources .returndata site).size))
    {window : ReturnedWindow} (member : window ∈ observeLength windows site length) :
    window.Holds env memory := by
  obtain ⟨original,present,equal⟩ := List.mem_map.mp member
  subst window
  obtain ⟨base,capacity,hbase,hcapacity,lengths,contents⟩ := holds original present
  by_cases same : original.site = site
  · simp only [same,beq_self_eq_true,↓reduceIte]
    simp only [same] at lengths contents
    refine ⟨base,capacity,hbase,hcapacity,?_,contents⟩
    intro expression included
    have included := List.mem_of_mem_take included
    rcases List.mem_cons.mp included with equal | old
    · simpa [equal,same] using sampled
    · exact lengths expression (List.mem_filter.mp old).1
  · simpa only [beq_iff_eq,same,↓reduceIte] using
      (show original.Holds env memory from ⟨base,capacity,hbase,hcapacity,lengths,contents⟩)

end Decompiler.MemoryBytes.ByteCall
