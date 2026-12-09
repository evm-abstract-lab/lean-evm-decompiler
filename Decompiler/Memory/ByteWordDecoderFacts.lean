import Decompiler.Memory.ByteWordDecoder
import Decompiler.Reading.LayoutRangeFacts
import Decompiler.Memory.ByteObservedWordFacts

namespace Decompiler.MemoryBytes.ByteWordDecoder

open EvmSemantics

/-- Each usable lookup equation describes the frozen bytes of that actual
    dynamic capture. A static source PC by itself cannot establish this. -/
def Holds (env : Environment) (lookup : Lookup) : Prop :=
  ∀ site bytes, lookup site = some bytes →
    ByteNormalize.Same (bytes.eval env) (some (Sequence.ofBytes (env.saved site)))

private theorem decode32_zero32 : Reading.LayoutRange.decode32 (Sequence.zero 32) = 0 := by
  have equal : (Sequence.zero 32).Equivalent (Sequence.ofBytes (IR.be32 0)) := by
    constructor
    · simp [Sequence.zero,Sequence.ofBytes]
    · intro index
      by_cases inside : index < 32
      · rw [Sequence.zero_at,Sequence.ofBytes_at,Proof.Memory.be32_byte 0 index inside]
        simp [show (0 : UInt256).toNat = 0 from rfl]
      · simp [Sequence.at,Sequence.zero,Sequence.ofBytes,inside]
  exact (Reading.LayoutRange.decode32_equivalent equal).trans (Reading.LayoutRange.decode32_word 0)

theorem decode_sound (env : Environment) (lookup : Lookup)
    (captures : Holds env lookup) (fuel : Nat) (input : Value) (expression : Expr)
    (decoded : decode lookup fuel input = some expression) :
    expression.eval env.words = (input.eval env).map Reading.LayoutRange.decode32 := by
  induction fuel generalizing input expression with
  | zero => simp [decode] at decoded
  | succ fuel ih =>
    cases input with
    | word source =>
      have equal : source = expression := by simpa [decode] using decoded
      subst expression
      cases computed : source.eval env.words <;>
        simp [Value.eval,computed,Reading.LayoutRange.decode32_word]
    | saved site size =>
      by_cases width : size = numeral 32
      · subst size
        cases found : lookup site with
        | none => simp [decode,found] at decoded
        | some bytes =>
          have recognized : decode lookup fuel bytes = some expression := by
            simpa [decode,found,guard] using decoded
          have original := ih bytes expression recognized
          have captured := Reading.LayoutRange.decode32_same (captures site bytes found)
          rw [original,captured]
          simp [Value.eval,numeral,Expr.eval,show (UInt256.ofNat 32).toNat = 32 from rfl,
            Reading.LayoutRange.decode32_slice32]
      · simp [decode,width,guard,failure] at decoded
    | slice bytes offset size =>
      by_cases window : offset = numeral 0 ∧ size = numeral 32
      · obtain ⟨rfl,rfl⟩ := window
        have recognized : decode lookup fuel bytes = some expression := by
          simpa [decode,guard] using decoded
        rw [ih bytes expression recognized]
        cases computed : bytes.eval env <;>
          simp [Value.eval,numeral,Expr.eval,computed,show (UInt256.ofNat 32).toNat = 32 from rfl,
            Reading.LayoutRange.decode32_slice32]
      · simp [decode,window,guard,failure] at decoded
    | zero size =>
      by_cases width : size = numeral 32
      · subst size
        have equal : numeral 0 = expression := by simpa [decode] using decoded
        subst expression
        simp [Value.eval,numeral,Expr.eval,show (UInt256.ofNat 32).toNat = 32 from rfl,
          show UInt256.ofNat 0 = (0 : UInt256) from rfl,decode32_zero32]
      · simp [decode,width] at decoded
    | empty | byte | source | region | returnedPrefix | storageWords | concat | select | imageWrite | imageSlice =>
      simp [decode] at decoded

/-- A decoded complete memory window equals the reference machine's real
    word read, including zero padding at an unallocated suffix. -/
theorem decode_memory {env : Environment} {lookup : Lookup}
    (captures : Holds env lookup) {fuel : Nat} {input : Value} {expression : Expr}
    {memory : ByteArray} {address : Nat}
    (known : input.Resolves env memory address 32)
    (decoded : decode lookup fuel input = some expression) :
    expression.eval env.words = some (MachineState.readWord memory address) := by
  obtain ⟨sequence,computed,width,contents⟩ := known
  rw [decode_sound env lookup captures fuel input expression decoded,computed,Option.map_some]
  apply congrArg some
  have same : sequence.Equivalent
      (Sequence.ofBytes (IR.be32 (MachineState.readWord memory address))) := by
    refine ⟨by simpa [Sequence.ofBytes,Proof.Memory.be32_size] using width,?_⟩
    intro i
    by_cases inside : i < 32
    · rw [Sequence.ofBytes_at,ByteObservedWord.be32_readWord,Proof.Memory.read_byte _ _ _ _ inside]
      exact (contents i (width ▸ inside)).symm
    · simp [Sequence.at,Sequence.ofBytes,width,inside]
  rw [Reading.LayoutRange.decode32_equivalent same,Reading.LayoutRange.decode32_word]


end Decompiler.MemoryBytes.ByteWordDecoder
