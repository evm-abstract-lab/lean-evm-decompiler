import Decompiler.Reading.ByteCanonicalFacts
import Decompiler.Reading.LayoutArithmetic
import Decompiler.Reading.ByteCanonicalRanges
import Decompiler.Reading.ByteCanonicalPrefix
import Decompiler.Reading.ByteCanonicalWidths

namespace Decompiler.Reading.ByteCanonical.Slices

open EvmSemantics MemoryBytes MemoryBytes.ByteNormalize

/-- Each production byte rewrite carries its denotational contract under the
    actual path facts.  The proof is erased; no alternate unchecked algorithm
    is used by the renderer. -/
abbrev Rewrite (facts : List Fact) (source : Value) :=
  {result : Value // ∀ env, FactsHold env.words facts → Same (result.eval env) (source.eval env)}

private def unchanged (facts : List Fact) (value : Value) : Rewrite facts value :=
  ⟨value,fun _ _ => .refl _⟩

private theorem same_symm {left right : Option Sequence} (same : Same left right) :
    Same right left := by
  cases same with
  | failed => exact .failed
  | values equal => exact .values ⟨equal.1.symm,fun i => (equal.2 i).symm⟩

/-- Flatten a prefix of an already padded slice only when that prefix fits
    within the inner window.  Without this premise, bytes following the inner
    window could replace zeros introduced by padding. -/
private def nested (facts : List Fact) (bytes : Value) (offset size : Expr) :
    Rewrite facts (.slice bytes offset size) :=
  match bytes with
  | .slice source start width =>
      if checked : offset = .lit 0 ∧ ByteQuery.scalarTotal width = true ∧
          (boundsWith facts size).hi ≤ (boundsWith facts width).lo then
        ⟨.slice source start size,by
          intro env valid
          rcases checked with ⟨rfl,total,covered⟩
          obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words width total
          cases hs : source.eval env with
          | none => simp [Value.eval,hs]; exact .failed
          | some sequence =>
            cases hp : start.eval env.words with
            | none => simp [Value.eval,hs,hp]; exact .failed
            | some p =>
              cases hm : size.eval env.words with
              | none => simp [Value.eval,hs,hp,hm,hn,Expr.eval]; exact .failed
              | some m =>
                have lower := (boundsWith_sound env.words facts width valid hn).1
                have upper := (boundsWith_sound env.words facts size valid hm).2
                have inside : 0+m.toNat ≤ n.toNat := by omega
                simp only [Value.eval,hs,hp,hm,hn,Expr.eval]
                have law := Sequence.slice_slice sequence p.toNat n.toNat 0 m.toNat inside
                simp only [Nat.add_zero] at law
                exact same_symm (.values law)⟩
      else unchanged facts _
  | _ => unchanged facts _

/-- All slice consumers share the same checked prefix and nested-window
    rewrites. Subsequent fixed-point passes see any newly exposed word source. -/
def slice (facts : List Fact) (bytes : Value) (offset size : Expr) :
    Rewrite facts (.slice bytes offset size) :=
  match Widths.slice? facts bytes offset size with
  | some rewrite => rewrite
  | none => match Prefix.slice? facts bytes offset size with
    | some rewrite => rewrite
    | none => nested facts bytes offset size

private theorem add_nat (left right : UInt256) (small : left.toNat+right.toNat < UInt256.size) :
    (UInt256.add left right).toNat = left.toNat+right.toNat := Nat.mod_eq_of_lt small

/-- Guarded layout arithmetic and totality-checked word cancellation must
    agree on the equality used by the byte checker. In particular a zero
    slice origin contributes no offset, and `(length - remainder) + remainder`
    returns the original length even when the intermediate word wraps. -/
def scalar (facts : List Fact) (expression : Expr) : Expr :=
  Ranges.normalize facts (LayoutArithmetic.normalize facts expression)

theorem scalar_eval (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (expression : Expr) :
    (scalar facts expression).eval env = expression.eval env := by
  rw [scalar,Ranges.normalize_eval env facts valid,LayoutArithmetic.normalize_eval env facts valid]

private theorem adjacent_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (source : Value) (start first next last : Expr)
    (sameOffset : scalar facts next = scalar facts (.binary 1 start first))
    (offsetBound : (boundsWith facts start).hi+(boundsWith facts first).hi < UInt256.size)
    (lengthBound : (boundsWith facts first).hi+(boundsWith facts last).hi < UInt256.size) :
    Same ((Value.slice source start (Scalars.normalize (.binary 1 first last))).eval env)
      ((Value.concat (.slice source start first) (.slice source next last)).eval env) := by
  have offsetEval : next.eval env.words = (.binary 1 start first : Expr).eval env.words := by
    rw [← scalar_eval env.words facts valid next,sameOffset,scalar_eval env.words facts valid]
  simp only [Value.eval,Scalars.normalize_eval,offsetEval,Expr.eval,Word.binary]
  cases hs : source.eval env with
  | none => exact .failed
  | some sequence =>
    cases hp : start.eval env.words with
    | none => exact .failed
    | some p =>
      cases hn : first.eval env.words with
      | none => exact .failed
      | some n =>
        cases hm : last.eval env.words with
        | none => exact .failed
        | some m =>
          have pBound := (boundsWith_sound env.words facts start valid hp).2
          have nBound := (boundsWith_sound env.words facts first valid hn).2
          have mBound := (boundsWith_sound env.words facts last valid hm).2
          change Same (some (sequence.slice p.toNat (UInt256.add n m).toNat))
            (some ((sequence.slice p.toNat n.toNat).concat
              (sequence.slice (UInt256.add p n).toNat m.toNat)))
          rw [add_nat p n (by omega),add_nat n m (by omega)]
          exact same_symm (.values (Sequence.concat_slices sequence p.toNat n.toNat m.toNat))

/-- Merge adjacent windows of the same immutable source.  Natural length and
    offset additions are independently bounded; modular equality alone is
    insufficient for concatenating byte intervals. -/
def adjacent (facts : List Fact) (left right : Value) : Option (Rewrite facts (.concat left right)) :=
  match left,right with
  | .slice source start first,.slice other next last =>
      if checked : source = other ∧
          scalar facts next = scalar facts (.binary 1 start first) ∧
          (boundsWith facts start).hi+(boundsWith facts first).hi < UInt256.size ∧
          (boundsWith facts first).hi+(boundsWith facts last).hi < UInt256.size then
        some ⟨.slice source start (Scalars.normalize (.binary 1 first last)),by
          intro env valid
          rcases checked with ⟨rfl,same,offsetBound,lengthBound⟩
          exact adjacent_sound env facts valid source start first next last same offsetBound lengthBound⟩
      else none
  | _,_ => none

private theorem concat_assoc (first middle last : Sequence) :
    ((first.concat middle).concat last).Equivalent (first.concat (middle.concat last)) := by
  constructor
  · simp only [Sequence.concat]; omega
  · intro i
    by_cases inFirst : i < first.size
    · rw [Sequence.concat_left (by change i < first.size+middle.size; omega),
        Sequence.concat_left inFirst,Sequence.concat_left inFirst]
    · by_cases inMiddle : i < first.size+middle.size
      · rw [Sequence.concat_left inMiddle,
          Sequence.concat_right (by omega) inMiddle,
          Sequence.concat_right (by omega) (by change i < first.size+(middle.size+last.size); omega),
          Sequence.concat_left (by omega)]
      · by_cases inLast : i < first.size+middle.size+last.size
        · rw [Sequence.concat_right (by change first.size+middle.size ≤ i; omega) inLast,
            Sequence.concat_right (by omega) (by change i < first.size+(middle.size+last.size); omega),
            Sequence.concat_right (by omega) (by omega)]
          simp only [Sequence.concat]
          congr 1
          omega
        · simp [Sequence.concat,Sequence.at,show ¬i < first.size+(middle.size+last.size) by omega,inLast]

private theorem concat_assoc_same (env : Environment) (first middle last : Value) :
    Same ((Value.concat (.concat first middle) last).eval env)
      ((Value.concat first (.concat middle last)).eval env) := by
  cases hf : first.eval env <;> cases hm : middle.eval env <;> cases hl : last.eval env <;>
    simp only [Value.eval,hf,hm,hl]
  all_goals first | exact .failed | exact .values (concat_assoc _ _ _)

/-- Joining a prefix with a masked tail may expose adjacent slices through a
    final zero suffix.  The reassociation happens only when an actual merge is
    available, avoiding an oscillating associativity normalization. -/
def append (facts : List Fact) (left right : Value) : Rewrite facts (.concat left right) :=
  match adjacent facts left right with
  | some rewrite => rewrite
  | none => match right with
    | .concat middle last =>
      match adjacent facts left middle with
      | some rewrite => ⟨.concat rewrite.val last,by
          intro env valid
          exact ((rewrite.property env valid).concat (.refl _)).trans
            (concat_assoc_same env left middle last)⟩
      | none => unchanged facts _
    | _ => unchanged facts _

end Decompiler.Reading.ByteCanonical.Slices
