import Decompiler.Memory.ByteImageFacts

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- The scalar length shapes recognized by the image query's direct-hit
    shortcut. This definition is definitionally equal to its private helper;
    the final theorem below is about the actual `ByteImage.resolve`. -/
private def sizeShape : Value → Option Expr
  | .empty => some (numeral 0)
  | .word _ => some (numeral 32)
  | .byte _ => some (numeral 1)
  | .zero n | .saved _ n | .region _ n | .source _ _ _ n | .slice _ _ n | .imageSlice _ _ n => some n
  | _ => none

private theorem sizeShape_sound {env : Environment} {value : Value} {size : Expr}
    {sequence : Sequence} {n : UInt256}
    (known : sizeShape value = some size) (computed : value.eval env = some sequence)
    (actual : size.eval env.words = some n) : sequence.size = n.toNat := by
  cases value with
  | empty =>
    have sizeEq : size = numeral 0 := by simpa [sizeShape] using known.symm
    have sequenceEq : sequence = Sequence.zero 0 := by simpa [Value.eval] using computed.symm
    have nEq : n = UInt256.ofNat 0 := by simpa [sizeEq,numeral,Expr.eval] using actual.symm
    rw [sequenceEq,nEq]
    rfl
  | word e =>
    have sizeEq : size = numeral 32 := by simpa [sizeShape] using known.symm
    have nEq : n = UInt256.ofNat 32 := by simpa [sizeEq,numeral,Expr.eval] using actual.symm
    cases he : e.eval env.words with
    | none => simp [Value.eval,he] at computed
    | some w =>
      have sequenceEq : sequence = Sequence.ofBytes (IR.be32 w) := by
        simpa [Value.eval,he] using computed.symm
      rw [sequenceEq,nEq]
      exact Proof.Memory.be32_size w
  | byte e =>
    have sizeEq : size = numeral 1 := by simpa [sizeShape] using known.symm
    have nEq : n = UInt256.ofNat 1 := by simpa [sizeEq,numeral,Expr.eval] using actual.symm
    cases he : e.eval env.words with
    | none => simp [Value.eval,he] at computed
    | some w =>
      have sequenceEq : sequence = Sequence.ofBytes ⟨#[UInt8.ofNat w.toNat]⟩ := by
        simpa [Value.eval,he] using computed.symm
      rw [sequenceEq,nEq]
      rfl
  | zero length =>
    have sizeEq : size = length := by simpa [sizeShape] using known.symm
    have sequenceEq : sequence = Sequence.zero n.toNat := by
      simpa [Value.eval,← sizeEq,actual] using computed.symm
    rw [sequenceEq]
    rfl
  | saved site length =>
    have sizeEq : size = length := by simpa [sizeShape] using known.symm
    have sequenceEq : sequence = (Sequence.ofBytes (env.saved site)).slice 0 n.toNat := by
      simpa [Value.eval,← sizeEq,actual] using computed.symm
    rw [sequenceEq]
    rfl
  | region reference length =>
    have sizeEq : size = length := by simpa [sizeShape] using known.symm
    have sequenceEq : sequence = (Sequence.ofBytes (env.regionVersions reference)).slice 0 n.toNat := by
      simpa [Value.eval,← sizeEq,actual] using computed.symm
    rw [sequenceEq]
    rfl
  | source kind site offset length =>
    have sizeEq : size = length := by simpa [sizeShape] using known.symm
    cases hp : offset.eval env.words with
    | none => simp [Value.eval,hp] at computed
    | some p =>
      simp [Value.eval,hp,← sizeEq,actual] at computed
      rw [← computed.2]
      rfl
  | slice previous offset length =>
    have sizeEq : size = length := by simpa [sizeShape] using known.symm
    cases old : previous.eval env with
    | none => simp [Value.eval,old] at computed
    | some original =>
      cases hp : offset.eval env.words with
      | none => simp [Value.eval,old,hp] at computed
      | some p =>
        have sequenceEq : sequence = original.slice p.toNat n.toNat := by
          simpa [Value.eval,old,hp,← sizeEq,actual] using computed.symm
        rw [sequenceEq]
        rfl
  | imageSlice previous offset length =>
    have sizeEq : size = length := by simpa [sizeShape] using known.symm
    cases hp : offset.eval env.words with
    | none => simp [Value.eval,hp] at computed
    | some p =>
      cases old : previous.eval env with
      | none => simp [Value.eval,old,hp,← sizeEq,actual] at computed
      | some original =>
        have sequenceEq : sequence = original.slice p.toNat n.toNat := by
          simpa [Value.eval,old,hp,← sizeEq,actual] using computed.symm
        rw [sequenceEq]
        rfl
  | returnedPrefix | storageWords | concat | select | imageWrite => simp [sizeShape] at known

private theorem directHit_sound {env : Environment} {memory : ByteArray}
    {previous value : Value} {start size : Expr} {p n : UInt256}
    (holds : (ByteImage.Image.mk (.imageWrite previous start false value)).Holds env memory)
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    (known : sizeShape value = some size) : value.Resolves env memory p.toNat n.toNat := by
  obtain ⟨sequence,evaluated,contents⟩ := holds
  cases old : previous.eval env with
  | none => simp [Value.eval,old] at evaluated
  | some original =>
    cases actual : value.eval env with
    | none => simp [Value.eval,old,hp,actual] at evaluated
    | some data =>
      have sequenceEq : sequence = original.imageWrite p.toNat false data := by
        simpa [Value.eval,old,hp,actual,guard] using evaluated.symm
      have dataSize := sizeShape_sound known actual hn
      refine ⟨data,actual,dataSize,?_⟩
      intro i inside
      have current := contents (p.toNat+i)
      rw [sequenceEq,Sequence.imageWrite_contiguous,ite_eq_left (by omega)] at current
      have offset : p.toNat+i-p.toNat = i := by omega
      simpa only [offset] using current.symm

/-- Every successful branch of the real image resolver is exact: zero length,
    the empty initial image, a full latest-write hit, and the general pure-byte
    query. The premise remains the complete-image invariant in this environment. -/
theorem ByteImage.resolve_sound {image : Image} {env : Environment} {memory : ByteArray}
    {start size : Expr} {p n : UInt256} {value : Value}
    (holds : image.Holds env memory) (hp : start.eval env.words = some p)
    (hn : size.eval env.words = some n) (hit : resolve image start size = some value) :
    value.Resolves env memory p.toNat n.toNat := by
  by_cases empty : size = numeral 0
  · have nEq : n = UInt256.ofNat 0 := by simpa [empty,numeral,Expr.eval] using hn.symm
    have valueEq : value = .empty := by simpa [resolve,empty] using hit.symm
    rw [valueEq,nEq]
    exact Value.empty_resolves env memory p.toNat
  · by_cases blank : image.value = .empty
    · have valueEq : value = .zero size := by simpa [resolve,empty,blank] using hit.symm
      rw [valueEq]
      obtain ⟨sequence,evaluated,contents⟩ := holds
      have sequenceEq : sequence = Sequence.zero 0 := by simpa [blank,Value.eval] using evaluated.symm
      refine ⟨Sequence.zero n.toNat,by simp [Value.eval,hn],rfl,?_⟩
      intro i inside
      have current := contents (p.toNat+i)
      rw [sequenceEq,Sequence.zero_at] at current
      simpa only [Sequence.zero_at] using current.symm
    · let fallback : Option Value := do
        let result := Value.imageSlice image.value start size
        guard (result.nodes ≤ 128)
        return result
      have fallback_sound (accepted : fallback = some value) : value.Resolves env memory p.toNat n.toNat := by
        by_cases fits : (Value.imageSlice image.value start size).nodes ≤ 128
        · have shape : value = .imageSlice image.value start size := by
            simpa [fallback,guard,fits] using accepted.symm
          rw [shape]
          exact ByteImage.imageSlice_sound holds hp hn
        · simp [fallback,guard,fits,failure] at accepted
      change (do
        if size == numeral 0 then return .empty
        if image.value == .empty then return .zero size
        if let .imageWrite _ location false data := image.value then
          if location == start && sizeShape data == some size then return data
        fallback) = some value at hit
      simp only [beq_iff_eq,ite_eq_right empty,ite_eq_right blank] at hit
      cases shape : image.value with
      | imageWrite previous location words data =>
        cases words with
        | true => exact fallback_sound (by simpa only [shape] using hit)
        | false =>
          by_cases direct : location = start ∧ sizeShape data = some size
          · have valueEq : value = data := by simpa [shape,direct] using hit.symm
            rw [valueEq]
            have knownImage : image = ⟨.imageWrite previous start false data⟩ := by
              cases image
              simpa only [Image.mk.injEq,← direct.1] using shape
            rw [knownImage] at holds
            exact directHit_sound holds hp hn direct.2
          · apply fallback_sound
            simpa [shape,direct] using hit
      | empty => exact False.elim (blank shape)
      | word | byte | zero | source | saved | region | returnedPrefix | storageWords | concat | slice | select | imageSlice =>
        exact fallback_sound (by simpa only [shape] using hit)

end Decompiler.MemoryBytes
