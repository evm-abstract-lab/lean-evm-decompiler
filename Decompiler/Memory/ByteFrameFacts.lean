import Decompiler.Memory.ByteFrame
import Decompiler.Memory.ByteTransfer

namespace Decompiler.MemoryBytes.ByteFrame

open EvmSemantics

/-- Dynamic bindings outside the component agree. Byte sources and storage
    snapshots are captured at their source occurrence, not read again here.
    The frontend must establish this for its complete source component. -/
structure AgreesOutsideWith (rebound : Rebound) (regions : RegionRebound)
    (before after : Environment) : Prop where
  words : ∀ ref, stableRef rebound ref = true → before.words ref = after.words ref
  saved : ∀ pc, rebound pc = false → before.saved pc = after.saved pc
  sources : ∀ kind pc, rebound pc = false → before.sources kind pc = after.sources kind pc
  storage : ∀ pc, rebound pc = false → before.storage pc = after.storage pc
  regionVersions : ∀ reference, regions reference = false →
    before.regionVersions reference = after.regionVersions reference

/-- A source-only transition leaves every region binding unchanged. The
    header's numeric PC never substitutes for a region-version obligation. -/
abbrev AgreesOutside (rebound : Rebound) (before after : Environment) : Prop :=
  AgreesOutsideWith rebound (fun _ => false) before after

/-- Source retirement checks the region's scalar extent, while leaving its
    independent parameter identity untouched. -/
@[simp] theorem stableValue_region (rebound : Rebound) (reference : RegionRef) (size : Expr) :
    stableValue rebound (.region reference size) = stableExpr rebound size := by
  simp [stableValue,stableValueWith]

theorem stableValueWith_region_rebound (rebound : Rebound) (regions : RegionRebound)
    (reference : RegionRef) (size : Expr) (changed : regions reference = true) :
    stableValueWith rebound regions (.region reference size) = false := by
  simp [stableValueWith,changed]

theorem stableExpr_eval {rebound : Rebound} {regions : RegionRebound} {before after : Environment}
    (agreement : AgreesOutsideWith rebound regions before after) (expression : Expr)
    (stable : stableExpr rebound expression = true) :
    expression.eval before.words = expression.eval after.words := by
  induction expression with
  | ref ref => exact congrArg some (agreement.words ref stable)
  | sampledHash pc =>
      exact congrArg some (agreement.words (.word pc) stable)
  | sampledUnary pc opcode argument ih =>
      exact congrArg some (agreement.words (.word pc) (Bool.and_eq_true_iff.mp stable).1)
  | lit => rfl
  | unary opcode argument ih => simp only [Expr.eval,ih stable]
  | binary opcode left right ih jh =>
      have both := Bool.and_eq_true_iff.mp stable
      simp only [Expr.eval,ih both.1,jh both.2]
  | ternary opcode a b c ih jh kh =>
      have parts := Bool.and_eq_true_iff.mp stable
      have first := Bool.and_eq_true_iff.mp parts.1
      simp only [Expr.eval,ih first.1,jh first.2,kh parts.2]

/-- The real byte evaluator, including exceptional source slices and word
    placement guards, is unchanged when only retired bindings are rebound. -/
theorem stableValueWith_eval {rebound : Rebound} {regions : RegionRebound} {before after : Environment}
    (agreement : AgreesOutsideWith rebound regions before after) (value : Value)
    (stable : stableValueWith rebound regions value = true) :
    value.eval before = value.eval after := by
  induction value with
  | empty => rfl
  | word expression | byte expression | zero expression =>
      simp only [Value.eval,stableExpr_eval agreement expression stable]
  | saved pc size =>
      have parts := Bool.and_eq_true_iff.mp stable
      have outside : rebound pc = false := by simpa using parts.1
      simp only [Value.eval,stableExpr_eval agreement size parts.2,agreement.saved pc outside]
  | region reference size =>
      have parts := Bool.and_eq_true_iff.mp stable
      have outside : regions reference = false := by simpa using parts.1
      simp only [Value.eval,stableExpr_eval agreement size parts.2,
        agreement.regionVersions reference outside]
  | returnedPrefix pc capacity =>
      have parts := Bool.and_eq_true_iff.mp stable
      have outside : rebound pc = false := by simpa using parts.1
      simp only [Value.eval,stableExpr_eval agreement capacity parts.2,
        agreement.sources .returndata pc outside]
  | source kind pc offset size =>
      have parts := Bool.and_eq_true_iff.mp stable
      have first := Bool.and_eq_true_iff.mp parts.1
      have outside : rebound pc = false := by simpa using first.1
      simp only [Value.eval,stableExpr_eval agreement offset first.2,
        stableExpr_eval agreement size parts.2,agreement.sources kind pc outside]
  | storageWords pc root count =>
      have parts := Bool.and_eq_true_iff.mp stable
      have first := Bool.and_eq_true_iff.mp parts.1
      have outside : rebound pc = false := by simpa using first.1
      simp only [Value.eval,stableExpr_eval agreement root first.2,
        stableExpr_eval agreement count parts.2,agreement.storage pc outside]
  | concat a b ih jh =>
      have parts := Bool.and_eq_true_iff.mp stable
      simp only [Value.eval,ih parts.1,jh parts.2]
  | slice value offset size ih =>
      have parts := Bool.and_eq_true_iff.mp stable
      have first := Bool.and_eq_true_iff.mp parts.1
      simp only [Value.eval,ih first.1,stableExpr_eval agreement offset first.2,
        stableExpr_eval agreement size parts.2]
  | select condition yes no ih jh =>
      have parts := Bool.and_eq_true_iff.mp stable
      have first := Bool.and_eq_true_iff.mp parts.1
      simp only [Value.eval,stableExpr_eval agreement condition first.1,ih first.2,jh parts.2]
  | imageWrite previous position words data ih jh =>
      have parts := Bool.and_eq_true_iff.mp stable
      have first := Bool.and_eq_true_iff.mp parts.1
      simp only [Value.eval,ih first.1,stableExpr_eval agreement position first.2,jh parts.2]
  | imageSlice previous position size ih =>
      have parts := Bool.and_eq_true_iff.mp stable
      have first := Bool.and_eq_true_iff.mp parts.1
      simp only [Value.eval,ih first.1,stableExpr_eval agreement position first.2,
        stableExpr_eval agreement size parts.2]

theorem stableValue_eval {rebound : Rebound} {before after : Environment}
    (agreement : AgreesOutside rebound before after) (value : Value)
    (stable : stableValue rebound value = true) :
    value.eval before = value.eval after :=
  stableValueWith_eval agreement value stable

theorem stableSegmentWith_holds {rebound : Rebound} {regions : RegionRebound} {before after : Environment}
    (agreement : AgreesOutsideWith rebound regions before after) (segment : Segment)
    (stable : stableSegmentWith rebound regions segment = true) {memory : ByteArray}
    (known : segment.Holds before memory) : segment.Holds after memory := by
  have parts := Bool.and_eq_true_iff.mp stable
  have first := Bool.and_eq_true_iff.mp parts.1
  obtain ⟨start,size,hs,hn,sequence,hv,length,contents⟩ := known
  refine ⟨start,size,?_,?_,sequence,?_,length,contents⟩
  · exact (stableExpr_eval agreement segment.start first.1).symm.trans hs
  · exact (stableExpr_eval agreement segment.size first.2).symm.trans hn
  · exact (stableValueWith_eval agreement segment.value parts.2).symm.trans hv

theorem stableSegment_holds {rebound : Rebound} {before after : Environment}
    (agreement : AgreesOutside rebound before after) (segment : Segment)
    (stable : stableSegment rebound segment = true) {memory : ByteArray}
    (known : segment.Holds before memory) : segment.Holds after memory :=
  stableSegmentWith_holds agreement segment stable known

theorem separated_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {segment : Segment}
    {window : MemoryRangeFlow.Window} {start width : UInt256} {destination count : Nat}
    (hs : segment.start.eval env.words = some start)
    (hn : segment.size.eval env.words = some width)
    (position : window.start.contains destination) (size : count ≤ window.size.hi)
    (checked : separated facts segment window = true) :
    width.toNat = 0 ∨ count = 0 ∨ start.toNat+width.toNat ≤ destination ∨
      destination+count ≤ start.toNat := by
  have a := boundsWith_sound env.words facts segment.start valid hs
  have n := boundsWith_sound env.words facts segment.size valid hn
  have apart := MemoryRange.Range.disjoint_sound checked a position
  change (boundsWith facts segment.size).lo ≤ width.toNat ∧
    width.toNat ≤ (boundsWith facts segment.size).hi at n
  rcases apart with empty | empty | left | right <;> omega

/-- The source adapter supplies a window containing the actual destination and
    an upper bound on the number of bytes written. The latter permits short
    CALL outputs without pretending that their untouched suffix was written. -/
def Frame.CoversWrite (frame : Frame) (destination size : Nat) : Prop :=
  ∃ windows, frame.writes = some windows ∧ ∃ window ∈ windows,
    window.start.contains destination ∧ size ≤ window.size.hi

theorem Frame.kept_write {frame : Frame} {facts : List Fact} {segment : Segment}
    {env : Environment} {memory data : ByteArray} {destination : Nat}
    (valid : FactsHold env.words facts) (kept : frame.keeps facts segment = true)
    (covered : frame.CoversWrite destination data.size)
    (known : segment.Holds env memory) :
    segment.Holds env (MachineState.writeBytes memory data destination) := by
  obtain ⟨windows,actual,window,member,position,size⟩ := covered
  have checked := (Bool.and_eq_true_iff.mp kept).2
  simp only [actual,Option.any_some,List.all_eq_true] at checked
  obtain ⟨start,width,hs,hn,contents⟩ := known
  refine ⟨start,width,hs,hn,?_⟩
  exact Value.disjoint_write contents (separated_sound valid hs hn position size (checked window member))

theorem Frame.projectHeap_subset (frame : Frame) (facts : List Fact) (heap : Heap)
    (segment : Segment) (member : segment ∈ (frame.projectHeap facts heap).segments) :
    segment ∈ heap.segments ∧ frame.keeps facts segment = true :=
  List.mem_filter.mp member

/-- Projecting is fact deletion, so it preserves every valid incoming heap.
    This is the exact production filter, not an alternate region language. -/
theorem Frame.projectHeap_holds (frame : Frame) (facts : List Fact) {heap : Heap}
    {env : Environment} {memory : ByteArray} (known : heap.Holds env memory) :
    (frame.projectHeap facts heap).Holds env memory := by
  intro segment member
  exact known segment (frame.projectHeap_subset facts heap segment member).1

/-- Any number and ordering of writes in the recorded footprint preserve the
    retained regions. No bound on the number of loop iterations is assumed. -/
theorem Frame.projectHeap_writes (frame : Frame) (facts : List Fact) {heap : Heap}
    {env : Environment} {memory : ByteArray} (known : heap.Holds env memory)
    (valid : FactsHold env.words facts) (writes : List (Nat × ByteArray))
    (covered : ∀ write ∈ writes, frame.CoversWrite write.1 write.2.size) :
    (frame.projectHeap facts heap).Holds env
      (writes.foldl (fun memory write => MachineState.writeBytes memory write.2 write.1) memory) := by
  have initial := frame.projectHeap_holds facts known
  have loop : ∀ (remaining : List (Nat × ByteArray)) (current : ByteArray),
      (frame.projectHeap facts heap).Holds env current →
      (∀ write ∈ remaining, frame.CoversWrite write.1 write.2.size) →
      (frame.projectHeap facts heap).Holds env
        (remaining.foldl (fun memory write => MachineState.writeBytes memory write.2 write.1) current) := by
    intro remaining
    induction remaining with
    | nil => intro current state _; exact state
    | cons write rest ih =>
        intro current state coverage
        apply ih
        · intro segment member
          exact Frame.kept_write valid (frame.projectHeap_subset facts heap segment member).2
            (coverage write (by simp)) (state segment member)
        · intro next member
          exact coverage next (List.mem_cons_of_mem _ member)
  exact loop writes memory initial covered

/-- The frame law combines byte preservation with dynamic binding retirement.
    It exposes the source/footprint and snapshot agreement premises separately;
    certificate closure alone is not claimed to prove either adapter. -/
theorem Frame.projectHeap_iteration (frame : Frame) (facts : List Fact) {heap : Heap}
    {before after : Environment} {memory : ByteArray} (known : heap.Holds before memory)
    (valid : FactsHold before.words facts) (writes : List (Nat × ByteArray))
    (covered : ∀ write ∈ writes, frame.CoversWrite write.1 write.2.size)
    (agreement : AgreesOutsideWith frame.rebinds frame.rebindsRegion before after) :
    (frame.projectHeap facts heap).Holds after
      (writes.foldl (fun memory write => MachineState.writeBytes memory write.2 write.1) memory) := by
  intro segment member
  have kept := (frame.projectHeap_subset facts heap segment member).2
  exact stableSegmentWith_holds agreement segment (Bool.and_eq_true_iff.mp kept).1
    (frame.projectHeap_writes facts known valid writes covered segment member)

end Decompiler.MemoryBytes.ByteFrame
