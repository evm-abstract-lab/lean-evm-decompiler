import Decompiler.Memory.ByteQueryFacts
import Decompiler.Memory.ByteContext

namespace Decompiler.Reading.CaptureWidths

open EvmSemantics MemoryBytes

/-- A stored-word run has a natural byte length, while an `Expr` denotes a
    256-bit word. Expose its count-times-32 width only after the current facts
    prove that multiplication cannot wrap. Other supported values retain the
    existing exact-width query and its failure behavior. -/
def width? (facts : List Fact) : Value → Option Expr
  | .storageWords _ _ count =>
      if (boundsWith facts count).hi * 32 < UInt256.size then
        some (.binary 2 count (numeral 32))
      else none
  | value => ByteQuery.width value

/-- Soundness of the width function consumed by branch-local placement.
    Facts describe the actual environment; the computed byte sequence and
    the scalar width must evaluate there. In particular, multiplying a huge
    storage run's count modulo 2^256 never certifies a smaller byte sequence. -/
theorem width?_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) {value : Value} {size : Expr}
    {sequence : Sequence} {n : UInt256}
    (known : width? facts value = some size)
    (computed : value.eval env = some sequence)
    (actual : size.eval env.words = some n) : sequence.size = n.toNat := by
  cases value with
  | storageWords site root count =>
      simp only [width?] at known
      split at known
      · rename_i bounded
        have sizeEq : size = .binary 2 count (numeral 32) :=
          (Option.some.inj known).symm
        cases hp : root.eval env.words with
        | none => simp [Value.eval,hp] at computed
        | some key =>
          cases hn : count.eval env.words with
          | none => simp [Value.eval,hp,hn] at computed
          | some countValue =>
            have sequenceEq : sequence = Sequence.storageWords
                (env.storage site) key countValue.toNat := by
              simpa [Value.eval,hp,hn] using computed.symm
            have nEq : n = UInt256.mul countValue (UInt256.ofNat 32) := by
              simpa [sizeEq,Expr.eval,Word.binary,numeral,hn] using actual.symm
            have countBound := (boundsWith_sound env.words facts count valid hn).2
            have fits : countValue.toNat * 32 < UInt256.size :=
              Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 32 countBound) bounded
            rw [sequenceEq,nEq]
            change 32 * countValue.toNat = (countValue.toNat * 32) % UInt256.size
            rw [Nat.mod_eq_of_lt fits,Nat.mul_comm]
      · contradiction
  | _ =>
      apply ByteQuery.width_sound (computed := computed) (actual := actual)
      simpa only [width?] using known

end Decompiler.Reading.CaptureWidths
