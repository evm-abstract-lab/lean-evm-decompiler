import Decompiler.Reading.ByteCanonicalRanges
import Decompiler.Memory.ByteQueryFacts
import Decompiler.Memory.ByteNormalizeFacts
import Decompiler.Reading.CaptureWidths

namespace Decompiler.Reading.ByteCanonical.Widths

open EvmSemantics MemoryBytes MemoryBytes.ByteNormalize

/-- A byte length is a natural size represented by a checked word expression.
    The certificate is about the actual producer, including any failure; it
    does not infer a size from its printed spelling. -/
structure Extent (facts : List Fact) (bytes : Value) where
  expression : Expr
  total : ByteQuery.scalarTotal expression = true
  sound : ∀ env, FactsHold env.words facts → ∀ sequence,
    bytes.eval env = some sequence → ∀ n,
    expression.eval env.words = some n → sequence.size = n.toNat

private def visible (facts : List Fact) (bytes : Value) : Option (Extent facts bytes) :=
  match known : CaptureWidths.width? facts bytes with
  | some expression =>
      if total : ByteQuery.scalarTotal expression = true then
        some ⟨expression,total,fun env valid _ computed _ actual =>
          CaptureWidths.width?_sound env facts valid known computed actual⟩
      else none
  | none => none

private theorem concat_size (facts : List Fact) (left right : Value)
    (first : Extent facts left) (last : Extent facts right)
    (bounded : (boundsWith facts first.expression).hi +
      (boundsWith facts last.expression).hi < UInt256.size)
    (env : Environment) (valid : FactsHold env.words facts) (sequence : Sequence)
    (computed : (Value.concat left right).eval env = some sequence) (n : UInt256)
    (actual : (Expr.binary 1 first.expression last.expression).eval env.words = some n) :
    sequence.size = n.toNat := by
  obtain ⟨a,ha⟩ := ByteQuery.scalarTotal_sound env.words first.expression first.total
  obtain ⟨b,hb⟩ := ByteQuery.scalarTotal_sound env.words last.expression last.total
  have sum : UInt256.add a b = n := by simpa [Expr.eval,Word.binary,ha,hb] using actual
  have aBound := (boundsWith_sound env.words facts first.expression valid ha).2
  have bBound := (boundsWith_sound env.words facts last.expression valid hb).2
  have small : a.toNat+b.toNat < UInt256.size := by omega
  have sumNat : n.toNat = a.toNat+b.toNat := by
    rw [← sum]
    exact Nat.mod_eq_of_lt small
  cases leftEval : left.eval env with
  | none => simp [Value.eval,leftEval] at computed
  | some firstBytes =>
    cases rightEval : right.eval env with
    | none => simp [Value.eval,leftEval,rightEval] at computed
    | some lastBytes =>
      have equal : firstBytes.concat lastBytes = sequence := by
        simpa [Value.eval,leftEval,rightEval] using computed
      rw [← equal]
      change firstBytes.size+lastBytes.size = n.toNat
      rw [first.sound env valid _ leftEval _ ha,last.sound env valid _ rightEval _ hb,sumNat]

/-- Extend the existing visible-width domain through concatenation. Natural
    lengths are added only after proving that their sum fits in a word. This
    is essential: a modular sum alone cannot justify dropping a byte slice.
    Unsupported images and uncertain sums retain their original query. -/
def extent? (facts : List Fact) : (bytes : Value) → Option (Extent facts bytes)
  | .concat left right =>
      match extent? facts left,extent? facts right with
      | some first,some last =>
          if bounded : (boundsWith facts first.expression).hi +
              (boundsWith facts last.expression).hi < UInt256.size then
            some ⟨.binary 1 first.expression last.expression,
              by simp [ByteQuery.scalarTotal,Word.binary,first.total,last.total],
              concat_size facts left right first last bounded⟩
          else none
      | _,_ => none
  | bytes => visible facts bytes

private theorem whole_same (facts : List Fact) (bytes : Value) (size : Expr)
    (extent : Extent facts bytes)
    (equal : Ranges.normalize facts extent.expression = Ranges.normalize facts size)
    (env : Environment) (valid : FactsHold env.words facts) :
    Same (bytes.eval env) ((Value.slice bytes (.lit 0) size).eval env) := by
  obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words extent.expression extent.total
  have sizeEval : size.eval env.words = some n := by
    rw [← Ranges.normalize_eval env.words facts valid size,← equal,
      Ranges.normalize_eval env.words facts valid extent.expression]
    exact hn
  cases computed : bytes.eval env with
  | none => simp [Value.eval,computed]; exact .failed
  | some sequence =>
    have width := extent.sound env valid sequence computed n hn
    have same := Sequence.slice_whole sequence
    have reverse : sequence.Equivalent (sequence.slice 0 sequence.size) :=
      ⟨same.1.symm,fun i => (same.2 i).symm⟩
    simpa [Value.eval,computed,Expr.eval,sizeEval,← width,
      show (0 : UInt256).toNat = 0 from rfl] using Same.values reverse

/-- Remove a whole-value query after checking the actual byte extent. In
    particular a masked tail's `slice ++ zero` is exactly 32 bytes, including
    empty/full prefix endpoints; its outer 32-byte slice can then disappear
    before adjacent source windows are merged by the next byte pass. -/
def slice? (facts : List Fact) (bytes : Value) (offset size : Expr) :
    Option {result : Value // ∀ env, FactsHold env.words facts →
      Same (result.eval env) ((Value.slice bytes offset size).eval env)} :=
  if origin : offset = .lit 0 then
    match extent? facts bytes with
    | some extent =>
        if equal : Ranges.normalize facts extent.expression = Ranges.normalize facts size then
          some ⟨bytes,by
            subst offset
            exact whole_same facts bytes size extent equal⟩
        else none
    | none => none
  else none

end Decompiler.Reading.ByteCanonical.Widths
