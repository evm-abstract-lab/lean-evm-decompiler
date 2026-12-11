import Decompiler.Reading.LayoutRange
import Decompiler.Reading.LayoutFactsSound
import Decompiler.Reading.LayoutSharing

namespace Decompiler.Reading.LayoutRange

open EvmSemantics MemoryBytes

/-- Reading the padded first word depends on observable bytes, not the
    internal function used to represent the sequence. This covers differently
    constructed but extensionally equal recovered byte values. -/
theorem decode32_equivalent {left right : Sequence} (same : left.Equivalent right) :
    decode32 left = decode32 right := by
  have encoded : (left.slice 0 32).toBytes = (right.slice 0 32).toBytes := by
    apply Proof.Memory.bytes_ext
    · simp [Sequence.slice]
    · intro index inside
      have bound : index < 32 := by simpa [Sequence.slice] using inside
      rw [Sequence.toBytes_at,Sequence.toBytes_at,
        Sequence.slice_at bound,Sequence.slice_at bound,same.2]
  simp only [decode32,encoded]

theorem decode32_same {left right : Option Sequence} (same : ByteNormalize.Same left right) :
    left.map decode32 = right.map decode32 := by
  cases same with
  | failed => rfl
  | values equal => simp only [Option.map_some,decode32_equivalent equal]

theorem decode32_slice32 (sequence : Sequence) :
    decode32 (sequence.slice 0 32) = decode32 sequence := by
  have bytes : ((sequence.slice 0 32).slice 0 32).toBytes = (sequence.slice 0 32).toBytes :=
    Option.some.inj (ByteNormalize.Same.values (Sequence.slice_whole (sequence.slice 0 32))).bytes
  simp only [decode32,bytes]

/-- A layout-derived range applies to the original read only after relating
    the actual recovered plan to the original bytes. Operational closure of
    the cooperative queue is not one of the semantic premises. -/
theorem wordBounds_of_same (env : Environment) (facts : List MemoryBytes.Fact)
    (valid : FactsHold env.words facts) (plan : LayoutFacts.Plan) (input : Value)
    (same : ByteNormalize.Same (plan.eval env) (input.eval env))
    {sequence : Sequence} (actual : input.eval env = some sequence) :
    (wordBounds facts plan).holds (decode32 sequence) := by
  cases recovered : plan.eval env with
  | none => rw [recovered,actual] at same; cases same
  | some output =>
    rw [recovered,actual] at same
    cases same with
    | values equal =>
      have bounded := wordBounds_sound env facts valid plan recovered
      rw [decode32_equivalent equal] at bounded
      exact bounded

/-- This is the exact recovery-report and sharing composition used by the
    cooperative layout producer. Every guard's failure alternative remains in
    `wordBounds`; only proved unconditional bounds can flow back to ranges. -/
theorem sharedRecoveryWith_wordBounds_sound (env : Environment) (scope : LayoutSharing.Scope)
    (context : LayoutFacts.Context)
    (valid : context.Holds env) (input : Value)
    {sequence : Sequence} (actual : input.eval env = some sequence) :
    (wordBounds context.ranges
      (LayoutSharing.shareWith scope (LayoutFacts.recoverReport context input).plan)).holds (decode32 sequence) := by
  apply wordBounds_of_same env context.ranges valid.ranges _ input _ actual
  rw [LayoutSharing.shareWith_eval]
  exact LayoutFacts.recoverReport_sound env context valid input

/-- A captured MLOAD's source word is an explicit boundary premise. Recovering
    its byte layout, sharing common alternatives, and reducing to a numeric
    interval cannot strengthen that premise or fabricate a new sample. -/
theorem capturedWordBoundsWith_sound (env : Environment) (scope : LayoutSharing.Scope)
    (context : LayoutFacts.Context)
    (valid : context.Holds env) (input : Value) (word : UInt256)
    (captured : input.eval env = some (Sequence.ofBytes (IR.be32 word))) :
    (wordBounds context.ranges
      (LayoutSharing.shareWith scope (LayoutFacts.recoverReport context input).plan)).holds word := by
  simpa only [decode32_word] using sharedRecoveryWith_wordBounds_sound env scope context valid input captured

theorem sharedRecovery_wordBounds_sound (env : Environment) (context : LayoutFacts.Context)
    (valid : context.Holds env) (input : Value)
    {sequence : Sequence} (actual : input.eval env = some sequence) :
    (wordBounds context.ranges
      (LayoutSharing.share (LayoutFacts.recoverReport context input).plan)).holds (decode32 sequence) :=
  sharedRecoveryWith_wordBounds_sound env {} context valid input actual

theorem capturedWordBounds_sound (env : Environment) (context : LayoutFacts.Context)
    (valid : context.Holds env) (input : Value) (word : UInt256)
    (captured : input.eval env = some (Sequence.ofBytes (IR.be32 word))) :
    (wordBounds context.ranges
      (LayoutSharing.share (LayoutFacts.recoverReport context input).plan)).holds word :=
  capturedWordBoundsWith_sound env {} context valid input word captured

end Decompiler.Reading.LayoutRange
