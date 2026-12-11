import Decompiler.Memory.ResidualDemand
import Decompiler.Memory.ByteNormalizeFacts

namespace Decompiler.MemoryPresentation.ResidualDemand

open EvmSemantics

/-- Meaning of the production symbolic demand: both the numerical envelope
    and its current snapshot-relative interval cover this byte. -/
def Symbolic.Contains (query : Symbolic) (env : SSA.Ref → UInt256) (byte : Nat) : Prop :=
  ByteSpans.covers query.envelope byte ∧
    ∃ (base : UInt256) (index : Nat), query.base.eval env = some base ∧
      ByteSpans.covers query.relative index ∧ byte = base.toNat+index

def Demand.Contains (demand : Demand) (env : SSA.Ref → UInt256) (byte : Nat) : Prop :=
  ByteSpans.covers demand.bytes byte ∨
    ∃ query, demand.symbolic = some query ∧ query.Contains env byte

/-- The actual accepted relative cut denotes exactly the bytes of this write
    at or above the symbolic base. This includes a write before the base and
    an interval that extends beyond the UInt256 modulus in natural memory. -/
theorem relativeCut_exact {env : SSA.Ref → UInt256} {base write : Expr}
    {width : Nat} {cut : ByteSpan} {p w : UInt256} {facts : List MemoryBytes.Fact}
    (valid : MemoryBytes.FactsHold env facts)
    (checked : relativeCut base write width facts = some cut)
    (hb : base.eval env = some p) (hw : write.eval env = some w) (index : Nat) :
    cut.contains index ↔ w.toNat ≤ p.toNat+index ∧ p.toNat+index < w.toNat+width := by
  cases forward : MemoryBytes.ByteNormalize.distanceUnder facts base write with
  | some offset =>
    have same : cut = ⟨offset,offset+width⟩ := by
      simpa [relativeCut,forward] using checked.symm
    have located := MemoryBytes.ByteNormalize.distanceUnder_sound valid forward hb hw
    rw [same]
    simp only [ByteSpan.contains]
    omega
  | none =>
    cases backward : MemoryBytes.ByteNormalize.distanceUnder facts write base with
    | none => simp [relativeCut,forward,backward] at checked
    | some offset =>
      have same : cut = ⟨0,width-offset⟩ := by
        simpa [relativeCut,forward,backward] using checked.symm
      have located := MemoryBytes.ByteNormalize.distanceUnder_sound valid backward hw hb
      rw [same]
      simp only [ByteSpan.contains]
      omega

/-- No byte outside the real write is removed by symbolic subtraction. The
    theorem is about the production `Symbolic.subtract`, not a shadow model. -/
theorem Symbolic.subtract_keeps {env : SSA.Ref → UInt256} {query : Symbolic}
    {write : Expr} {width byte : Nat} {w : UInt256} {facts : List MemoryBytes.Fact}
    (valid : MemoryBytes.FactsHold env facts)
    (inside : query.Contains env byte) (hw : write.eval env = some w)
    (outside : ¬ (w.toNat ≤ byte ∧ byte < w.toNat+width)) :
    (query.subtract write width facts).Contains env byte := by
  cases found : relativeCut query.base write width facts with
  | none => simpa [Symbolic.subtract,found] using inside
  | some cut =>
    obtain ⟨envelope,base,index,hb,relative,atByte⟩ := inside
    have absent : ¬ cut.contains index := by
      intro hit
      exact outside (atByte ▸ ((relativeCut_exact valid found hb hw index).mp hit))
    simp only [Symbolic.subtract,found]
    refine ⟨envelope,base,index,hb,?_,atByte⟩
    exact ByteSpans.subtract_keeps relative absent

theorem Symbolic.subtractAbsolute_keeps {env : SSA.Ref → UInt256} {query : Symbolic}
    {cut : ByteSpan} {byte : Nat} (inside : query.Contains env byte)
    (outside : ¬ cut.contains byte) :
    (query.subtractAbsolute cut).Contains env byte := by
  exact ⟨ByteSpans.subtract_keeps inside.1 outside,inside.2⟩

theorem Symbolic.contains_nonempty {env : SSA.Ref → UInt256} {query : Symbolic}
    {byte : Nat} (inside : query.Contains env byte) : query.nonempty = true := by
  obtain ⟨envelope,base,index,hb,relative,atByte⟩ := inside
  have e : query.envelope.isEmpty = false := by
    cases h : query.envelope with
    | nil => simp [h] at envelope
    | cons => rfl
  have r : query.relative.isEmpty = false := by
    cases h : query.relative with
    | nil => simp [h] at relative
    | cons => rfl
  simp [Symbolic.nonempty,e,r]

theorem Demand.subtractAbsolute_keeps {env : SSA.Ref → UInt256} {demand : Demand}
    {cut : ByteSpan} {byte : Nat} (inside : demand.Contains env byte)
    (outside : ¬ cut.contains byte) :
    (demand.subtractAbsolute cut).Contains env byte := by
  rcases inside with numeric | ⟨query,found,symbolic⟩
  · exact Or.inl (ByteSpans.subtract_keeps numeric outside)
  · exact Or.inr ⟨query.subtractAbsolute cut,by simp [Demand.subtractAbsolute,found],
      Symbolic.subtractAbsolute_keeps symbolic outside⟩

theorem Demand.subtractSymbolic_keeps {env : SSA.Ref → UInt256} {demand : Demand}
    {write : Expr} {width byte : Nat} {w : UInt256} {facts : List MemoryBytes.Fact}
    (valid : MemoryBytes.FactsHold env facts)
    (inside : demand.Contains env byte) (hw : write.eval env = some w)
    (outside : ¬ (w.toNat ≤ byte ∧ byte < w.toNat+width)) :
    (demand.subtractSymbolic write width facts).Contains env byte := by
  rcases inside with numeric | ⟨query,found,symbolic⟩
  · exact Or.inl numeric
  · exact Or.inr ⟨query.subtract write width facts,by simp [Demand.subtractSymbolic,found],
      Symbolic.subtract_keeps valid symbolic hw outside⟩

theorem Demand.pruneEmpty_keeps {env : SSA.Ref → UInt256} {demand : Demand}
    {byte : Nat} (inside : demand.Contains env byte) :
    demand.pruneEmpty.Contains env byte := by
  rcases inside with numeric | ⟨query,found,symbolic⟩
  · exact Or.inl numeric
  · exact Or.inr ⟨query,by simp [Demand.pruneEmpty,found,Symbolic.contains_nonempty symbolic],symbolic⟩

/-- The whole production write transfer preserves every queried byte outside
    the definite physical write. Address identities are explicit assumptions
    of the source adapter; CALL capacity never supplies these premises. -/
theorem Demand.before_keeps {env : SSA.Ref → UInt256} {demand : Demand}
    {opcode : UInt8} {offset : Option Nat} {write : Option Expr} {w : UInt256} {byte : Nat}
    {facts : List MemoryBytes.Fact} (valid : MemoryBytes.FactsHold env facts)
    (inside : demand.Contains env byte)
    (absolute : ∀ start, offset = some start → w.toNat = start)
    (symbolic : ∀ expression, write = some expression → expression.eval env = some w)
    (outside : ¬ (w.toNat ≤ byte ∧ byte < w.toNat+(if opcode == 0x52 then 32 else 1))) :
    (demand.before opcode offset write facts).Contains env byte := by
  unfold Demand.before
  split
  · exact inside
  · apply Demand.pruneEmpty_keeps
    have afterAbsolute :
        ((offset.map fun start => (⟨start,start+(if opcode == 0x52 then 32 else 1)⟩ : ByteSpan)).map
          demand.subtractAbsolute).getD demand |>.Contains env byte := by
      cases h : offset with
      | none => simpa using inside
      | some start =>
        apply Demand.subtractAbsolute_keeps inside
        simpa only [ByteSpan.contains,← absolute start h] using outside
    cases h : write with
    | none => simpa using afterAbsolute
    | some expression =>
      exact Demand.subtractSymbolic_keeps valid afterAbsolute (symbolic expression h) outside

/-- Rebinding a sample cannot erase a demand: the old numeric envelope remains.
    If no dependency is rebound, the existing scalar agreement law transports
    its address to the predecessor environment without re-evaluating effects. -/
theorem Demand.cross_keeps {before after : SSA.Ref → UInt256} {demand : Demand}
    {entry byte : Nat} {output : Option SSA.Ref}
    (agree : ∀ reference, rebound entry output reference = false →
      before reference = after reference)
    (inside : demand.Contains after byte) :
    (demand.cross entry output).Contains before byte := by
  cases available : demand.symbolic with
  | none =>
    have shape : demand.cross entry output = demand := by simp [Demand.cross,available]
    rw [shape]
    rcases inside with numeric | ⟨query,found,_⟩
    · exact Or.inl numeric
    · simp [available] at found
  | some query =>
    by_cases changed : (Reading.Finalize.refs query.base).any (rebound entry output) = true
    · have shape : demand.cross entry output =
          {demand with bytes := ByteSpans.join demand.bytes query.envelope,symbolic := none} := by
        simp [Demand.cross,available,changed]
      rw [shape]
      apply Or.inl
      apply ByteSpans.join_covers
      rcases inside with numeric | ⟨value,found,symbolic⟩
      · exact Or.inl numeric
      · have same : value = query := Option.some.inj (found.symm.trans available)
        subst value
        exact Or.inr symbolic.1
    · have unchanged : (Reading.Finalize.refs query.base).any (rebound entry output) = false := by
        cases h : (Reading.Finalize.refs query.base).any (rebound entry output) <;> simp_all
      have equal := Reading.Finalize.eval_eq_of_agrees before after query.base (by
        intro reference member
        apply agree
        exact Bool.eq_false_iff.mpr (List.any_eq_false.mp unchanged reference member))
      have shape : demand.cross entry output = demand := by
        simp [Demand.cross,available,unchanged]
      rw [shape]
      rcases inside with numeric | ⟨value,found,symbolic⟩
      · exact Or.inl numeric
      · have same : value = query := Option.some.inj (found.symm.trans available)
        subst value
        obtain ⟨envelope,base,index,evaluated,relative,atByte⟩ := symbolic
        exact Or.inr ⟨query,available,envelope,base,index,equal.trans evaluated,relative,atByte⟩

/-- Calls, copies and all other non-definite writes keep predecessor demand.
    A short CALL output can therefore never be mistaken for a full overwrite. -/
theorem Demand.before_other (demand : Demand) (opcode : UInt8) (offset : Option Nat)
    (write : Option Expr) (notStore : opcode ≠ 0x52) (notByte : opcode ≠ 0x53)
    (facts : List MemoryBytes.Fact) :
    demand.before opcode offset write facts = demand := by
  simp [Demand.before,notStore,notByte]

theorem Demand.before_extent (demand : Demand) (opcode : UInt8) (offset : Option Nat)
    (write : Option Expr) (facts : List MemoryBytes.Fact) :
    (demand.before opcode offset write facts).extent = demand.extent := by
  unfold Demand.before
  split
  · rfl
  · cases offset <;> cases write <;> rfl

private theorem overlaps_shared {left right : ByteSpan} {byte : Nat}
    (a : left.contains byte) (b : right.contains byte) : left.overlaps right = true := by
  simp only [ByteSpan.contains] at a b
  simp only [ByteSpan.overlaps,Bool.and_eq_true,decide_eq_true_eq]
  omega

private theorem observes_shared {spans : List ByteSpan} {window : MemoryRangeFlow.Window}
    {start size byte : Nat}
    (inside : ByteSpans.covers spans byte)
    (hs : window.start.contains start) (hn : window.size.contains size)
    (lo : start ≤ byte) (hi : byte < start+size) :
    ByteSpans.observes spans [window] = true := by
  obtain ⟨demand,demandMember,demandContains⟩ := inside
  obtain ⟨write,writeMember,writeContains⟩ := ByteSpans.ofWindow_covers hs hn lo hi
  simp only [ByteSpans.observes,List.any_cons,List.any_nil,Bool.or_false]
  exact List.any_eq_true.mpr ⟨write,writeMember,
    List.any_eq_true.mpr ⟨demand,demandMember,overlaps_shared demandContains writeContains⟩⟩

/-- A write touching a demanded byte cannot be rejected by the production
    numeric/symbolic overlap predicate. Relative reasoning is an additional
    checked filter, never a replacement of unknown overlap with disjointness. -/
theorem Symbolic.mayObserve_of_shared {env : SSA.Ref → UInt256} {query : Symbolic}
    {writes : List MemoryRangeFlow.Window} {window : MemoryRangeFlow.Window}
    {write : Option Expr} {w : UInt256} {size byte : Nat}
    {facts : List MemoryBytes.Fact} (valid : MemoryBytes.FactsHold env facts)
    (inside : query.Contains env byte) (member : window ∈ writes)
    (hs : window.start.contains w.toNat) (hn : window.size.contains size)
    (lo : w.toNat ≤ byte) (hi : byte < w.toNat+size)
    (named : ∀ expression, write = some expression → expression.eval env = some w) :
    query.mayObserve writes write facts = true := by
  apply List.any_eq_true.mpr
  refine ⟨window,member,?_⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨observes_shared inside.1 hs hn lo hi,?_⟩
  cases hw : write with
  | none => rfl
  | some expression =>
    cases hc : relativeCut query.base expression window.size.hi facts with
    | none => simp [hc]
    | some cut =>
      obtain ⟨_,base,index,hb,relative,atByte⟩ := inside
      have upper : byte < w.toNat+window.size.hi := by
        change window.size.lo ≤ size ∧ size ≤ window.size.hi at hn
        omega
      have inCut : cut.contains index :=
        (relativeCut_exact valid hc hb (named expression hw) index).mpr (atByte ▸ ⟨lo,upper⟩)
      obtain ⟨span,spanMember,spanContains⟩ := relative
      simpa [hw,hc] using
        (List.any_eq_true.mpr ⟨span,spanMember,overlaps_shared spanContains inCut⟩ :
          query.relative.any (·.overlaps cut) = true)

theorem Demand.observes_of_shared {env : SSA.Ref → UInt256} {demand : Demand}
    {writes : List MemoryRangeFlow.Window} {window : MemoryRangeFlow.Window}
    {write : Option Expr} {w : UInt256} {size byte : Nat}
    {facts : List MemoryBytes.Fact} (valid : MemoryBytes.FactsHold env facts)
    (inside : demand.Contains env byte) (member : window ∈ writes)
    (hs : window.start.contains w.toNat) (hn : window.size.contains size)
    (lo : w.toNat ≤ byte) (hi : byte < w.toNat+size)
    (named : ∀ expression, write = some expression → expression.eval env = some w) :
    demand.observes writes write facts = true := by
  have nonempty : writes.isEmpty = false := by
    cases h : writes with
    | nil => simp [h] at member
    | cons => rfl
  simp only [Demand.observes,nonempty,Bool.not_false,Bool.true_and,Bool.or_eq_true]
  rcases inside with numeric | ⟨query,found,symbolic⟩
  · apply Or.inl ∘ Or.inr
    apply List.any_eq_true.mpr
    refine ⟨window,member,?_⟩
    have hit := observes_shared numeric hs hn lo hi
    simpa only [ByteSpans.observes,List.any_cons,List.any_nil,Bool.or_false] using hit
  · apply Or.inr
    simp only [found,Option.any_some]
    exact Symbolic.mayObserve_of_shared valid symbolic member hs hn lo hi named

end Decompiler.MemoryPresentation.ResidualDemand
