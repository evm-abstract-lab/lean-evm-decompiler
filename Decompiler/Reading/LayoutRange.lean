import Decompiler.Reading.LayoutFacts
import Decompiler.Memory.ByteContext

namespace Decompiler.Reading.LayoutRange

open EvmSemantics MemoryBytes MemoryRange

/-- The word read from a byte expression is always the first padded 32 bytes;
    an arbitrary sequence length must never be treated as a word length. -/
def decode32 (sequence : Sequence) : UInt256 :=
  UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (sequence.slice 0 32).toBytes)

theorem decode32_word (word : UInt256) :
    decode32 (Sequence.ofBytes (IR.be32 word)) = word := by
  have encoded : ((Sequence.ofBytes (IR.be32 word)).slice 0 32).toBytes = IR.be32 word := by
    apply Proof.Memory.bytes_ext
    · simp [Sequence.slice,Proof.Memory.be32_size]
    · intro index inside
      have bound : index < 32 := by simpa [Sequence.slice] using inside
      rw [Sequence.toBytes_at,Sequence.slice_at bound,Sequence.ofBytes_at]
      simp
  simpa [decode32,encoded] using Proof.Memory.decode_be32 word

/-- Both arms remain in the numeric guarantee. A successful layout guard
    alone is not an unconditional range fact about its sampled load. -/
def wordBounds (facts : List MemoryBytes.Fact) : LayoutFacts.Plan → Range
  | .value (.word expression) => boundsWith facts expression
  | .select _ yes no | .guarded _ yes no => (wordBounds facts yes).join (wordBounds facts no)
  | _ => Range.top

private theorem join_left {left right : Range} {word : UInt256}
    (known : left.holds word) : (left.join right).holds word := by
  simp only [Range.holds,Range.contains,Range.join] at *
  omega

private theorem join_right {left right : Range} {word : UInt256}
    (known : right.holds word) : (left.join right).holds word := by
  simp only [Range.holds,Range.contains,Range.join] at *
  omega

/-- This theorem is the bridge used by the layout-to-range reduction. It
    quantifies over arbitrary byte environments and includes the fallback
    branch. Contextual source facts remain explicit semantic premises. -/
theorem wordBounds_sound (env : Environment) (facts : List MemoryBytes.Fact)
    (valid : FactsHold env.words facts) (plan : LayoutFacts.Plan)
    {sequence : Sequence} (actual : plan.eval env = some sequence) :
    (wordBounds facts plan).holds (decode32 sequence) := by
  fun_induction wordBounds facts plan generalizing sequence with
  | case1 expression =>
    cases computed : expression.eval env.words with
    | none => simp [LayoutFacts.Plan.eval,Value.eval,computed] at actual
    | some word =>
      have equal : sequence = Sequence.ofBytes (IR.be32 word) := by
        simpa [LayoutFacts.Plan.eval,Value.eval,computed] using actual.symm
      rw [equal,decode32_word]
      exact boundsWith_sound env.words facts expression valid computed
  | case2 condition yes no ih jh =>
    cases computed : condition.eval env.words with
    | none => simp [LayoutFacts.Plan.eval,computed] at actual
    | some word =>
      by_cases zero : word.toNat = 0
      · apply join_right
        exact jh (by simpa [LayoutFacts.Plan.eval,computed,zero] using actual)
      · apply join_left
        exact ih (by simpa [LayoutFacts.Plan.eval,computed,zero] using actual)
  | case3 tests yes no ih jh =>
    by_cases selected : tests.all (ByteLift.Test.eval env) = true
    · apply join_left
      exact ih (by simpa [LayoutFacts.Plan.eval,selected] using actual)
    · apply join_right
      exact jh (by simpa [LayoutFacts.Plan.eval,selected] using actual)
  | case4 => exact Range.top_holds _

end Decompiler.Reading.LayoutRange
