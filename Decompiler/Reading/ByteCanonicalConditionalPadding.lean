import Decompiler.Reading.ByteCanonicalPadding
import Decompiler.Reading.ByteCanonicalCapturedPrefixes
import Decompiler.Reading.BranchFacts

namespace Decompiler.Reading.ByteCanonical.ConditionalPadding

open EvmSemantics MemoryBytes MemoryBytes.ByteNormalize

private theorem same_symm {left right : Option Sequence} (same : Same left right) :
    Same right left := by
  cases same with
  | failed => exact .failed
  | values equal => exact .values ⟨equal.1.symm,fun i => (equal.2 i).symm⟩

private theorem padding_congr {left right : Option Sequence} (same : Same left right) :
    Same (left.map padRight32) (right.map padRight32) := by
  cases same with
  | failed => exact .failed
  | @values first last equal =>
    have suffix : Same (some (Sequence.zero (paddingSize first.size)))
        (some (Sequence.zero (paddingSize last.size))) := by
      rw [equal.1]
      exact .refl _
    exact (Same.values equal).concat suffix

private theorem aligned_sequence (bytes : Sequence) (aligned : bytes.size%32 = 0) :
    bytes.Equivalent (padRight32 bytes) := by
  rw [padRight32,paddingSize_aligned _ aligned]
  constructor
  · simp [Sequence.concat,Sequence.zero]
  · intro i
    by_cases inside : i < bytes.size <;>
      simp [Sequence.concat,Sequence.zero,Sequence.at,inside]

structure Agreement (facts : List Fact) (input body : Value) : Type where
  sound : ∀ env, FactsHold env.words facts → Same (input.eval env) ((body.eval env).map padRight32)

private def direct? (facts : List Fact) (input body : Value) : Option (Agreement facts input body) := do
  let view ← ByteCanonical.rightPad? facts input
  let same ← CapturedPrefixes.same? facts view.body body
  return ⟨fun env valid => (view.sound env valid).trans (padding_congr (same.sound env valid))⟩

private theorem aligned_same (facts : List Fact) (body : Value) (extent : Widths.Extent facts body)
    (aligned : LayoutArithmetic.alignedKnown facts extent.expression = true) :
    ∀ env, FactsHold env.words facts → Same (body.eval env) ((body.eval env).map padRight32) := by
  intro env valid
  obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words extent.expression extent.total
  have remainder := LayoutArithmetic.alignedKnown_sound env.words facts valid extent.expression hn aligned
  cases computed : body.eval env with
  | none => exact .failed
  | some bytes =>
    have size := extent.sound env valid bytes computed n hn
    exact .values (aligned_sequence bytes (by rw [size]; exact remainder))

private def aligned? (facts : List Fact) (input body : Value) : Option (Agreement facts input body) := do
  let extent ← Widths.extent? facts body
  if aligned : LayoutArithmetic.alignedKnown facts extent.expression = true then
    let same ← CapturedPrefixes.same? facts input body
    return ⟨fun env valid => (same.sound env valid).trans (aligned_same facts body extent aligned env valid)⟩
  else none

private theorem empty_same (facts : List Fact) (body : Value) (extent : Widths.Extent facts body)
    (total : ByteQuery.total body = true) (zero : (boundsWith facts extent.expression).hi = 0) :
    ∀ env, FactsHold env.words facts → Same (Value.empty.eval env) ((body.eval env).map padRight32) := by
  intro env valid
  obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words extent.expression extent.total
  obtain ⟨bytes,computed⟩ := ByteQuery.total_sound env body total
  have bound := (boundsWith_sound env.words facts extent.expression valid hn).2
  have size := extent.sound env valid bytes computed n hn
  have emptySize : bytes.size = 0 := by omega
  have paddedSize : (padRight32 bytes).size = 0 := by rw [padRight32_size,emptySize]
  simp only [Value.eval,computed,Option.map_some]
  apply Same.values
  constructor
  · exact paddedSize.symm
  · intro i
    simp [Sequence.at,Sequence.zero,paddedSize]

private def empty? (facts : List Fact) (input body : Value) : Option (Agreement facts input body) :=
  if equal : input = .empty then
    match Widths.extent? facts body with
    | some extent =>
        if checked : ByteQuery.total body = true ∧ (boundsWith facts extent.expression).hi = 0 then
          some ⟨by
            subst input
            exact empty_same facts body extent checked.1 checked.2⟩
        else none
    | none => none
  else none

/-- Check every leaf against one immutable padded prefix. Select conditions
    remain lazy while checking, and only total conditions can be removed.
    A failed query, unsupported scalar, non-fitting prefix or uncertain width
    causes refusal, leaving the original value and dependencies intact. -/
def agreement? (facts : List Fact) (input body : Value) : Option (Agreement facts input body) :=
  match input with
  | .select condition yes no =>
      if total : ByteQuery.scalarTotal condition = true then
        match agreement? (BranchFacts.assume facts condition true) yes body,
            agreement? (BranchFacts.assume facts condition false) no body with
        | some first,some last => some ⟨by
            intro env valid
            obtain ⟨value,computed⟩ := ByteQuery.scalarTotal_sound env.words condition total
            by_cases zero : value.toNat = 0
            · simpa [Value.eval,computed,zero] using
                last.sound env (BranchFacts.assume_sound env.words facts valid condition false computed zero)
            · simpa [Value.eval,computed,zero] using
                first.sound env (BranchFacts.assume_sound env.words facts valid condition true computed zero)⟩
        | _,_ => none
      else none
  | other => direct? facts other body <|> aligned? facts other body <|> empty? facts other body

private def candidate? (facts : List Fact) (input : Value) : Option Value :=
  match ByteCanonical.rightPad? facts input with
  | some view => some view.body
  | none => match input with
    | .select condition yes no =>
        candidate? (BranchFacts.assume facts condition true) yes <|>
          candidate? (BranchFacts.assume facts condition false) no
    | _ => none

/-- Successful checking rewrites the actual byte Value to a single prefix
    and minimum zero suffix. The old conditions therefore disappear from the
    same graph used by demand analysis, rather than only from printed text. -/
def reduce (facts : List Fact) (input : Value) : Slices.Rewrite facts input :=
  match candidate? facts input with
  | some body =>
      match agreement? facts input body,Widths.extent? facts body with
      | some agrees,some extent =>
          ⟨minimallyPadded body extent.expression,by
            intro env valid
            exact ((minimalView facts body extent).sound env valid).trans
              (same_symm (agrees.sound env valid))⟩
      | _,_ => ⟨input,fun _ _ => .refl _⟩
  | none => ⟨input,fun _ _ => .refl _⟩

/-- Apply the checked join wherever a byte consumer contains a choice. The
    pass is structural and never duplicates a payload or a storage producer;
    the enclosing canonicalizer supplies checked fixed-point iteration. -/
def pass (facts : List Fact) : Value → Value
  | .select condition yes no =>
      (reduce facts (.select condition
        (pass (BranchFacts.assume facts condition true) yes)
        (pass (BranchFacts.assume facts condition false) no))).val
  | .concat left right => .concat (pass facts left) (pass facts right)
  | .slice bytes offset size => .slice (pass facts bytes) offset size
  | .imageWrite previous start words bytes =>
      .imageWrite (pass facts previous) start words (pass facts bytes)
  | .imageSlice previous start size => .imageSlice (pass facts previous) start size
  | other => other

theorem pass_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (input : Value) :
    Same ((pass facts input).eval env) (input.eval env) := by
  induction input generalizing facts with
  | select condition yes no ih jh =>
    apply ((reduce facts _).property env valid).trans
    cases computed : condition.eval env.words with
    | none => simp only [Value.eval,computed]; exact .failed
    | some value =>
      by_cases zero : value.toNat = 0
      · simp [Value.eval,computed,zero]
        exact jh _ (BranchFacts.assume_sound env.words facts valid condition false computed zero)
      · simp [Value.eval,computed,zero]
        exact ih _ (BranchFacts.assume_sound env.words facts valid condition true computed zero)
  | concat left right ih jh => exact (ih facts valid).concat (jh facts valid)
  | slice bytes offset size ih => exact (ih facts valid).slice (offset.eval env.words) (size.eval env.words)
  | imageWrite previous start words bytes ih jh =>
    exact (ih facts valid).write (jh facts valid) (start.eval env.words) words
  | imageSlice previous start size ih => exact (ih facts valid).query (start.eval env.words) (size.eval env.words)
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords => exact .refl _

end Decompiler.Reading.ByteCanonical.ConditionalPadding
