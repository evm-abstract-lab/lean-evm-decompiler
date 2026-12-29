import Decompiler.Reading.ByteCanonicalSlices

namespace Decompiler.Reading.ByteCanonical

open EvmSemantics MemoryBytes MemoryBytes.ByteNormalize

/-- The minimum right padding, so both zero and an already aligned length
    add no bytes.  In particular this is not `32 - length % 32`. -/
def paddingSize (length : Nat) : Nat := (32-length%32)%32

def padRight32 (bytes : Sequence) : Sequence :=
  bytes.concat (Sequence.zero (paddingSize bytes.size))

theorem paddingSize_zero : paddingSize 0 = 0 := by decide

theorem paddingSize_aligned (length : Nat) (aligned : length%32 = 0) :
    paddingSize length = 0 := by simp [paddingSize,aligned]

theorem paddingSize_small (length : Nat) (positive : 0 < length) (bound : length ≤ 32) :
    paddingSize length = 32-length := by
  by_cases aligned : length = 32
  · simp [paddingSize,aligned]
  · have small : length < 32 := by omega
    have padding : 32-length < 32 := by omega
    simp only [paddingSize,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt padding]

theorem paddingSize_partial (length : Nat) (partial_ : length%32 ≠ 0) :
    paddingSize length = 32-length%32 := by
  have bound := Nat.mod_lt length (by decide : 0 < 32)
  exact Nat.mod_eq_of_lt (by omega)

theorem padRight32_size (bytes : Sequence) :
    (padRight32 bytes).size = 32*((bytes.size+31)/32) := by
  simp only [padRight32,Sequence.concat,Sequence.zero,paddingSize]
  omega

theorem padRight32_prefix (bytes : Sequence) (index : Nat) (inside : index < bytes.size) :
    (padRight32 bytes).at index = bytes.at index := Sequence.concat_left inside

theorem padRight32_suffix (bytes : Sequence) (index : Nat) (after : bytes.size ≤ index) :
    (padRight32 bytes).at index = 0 := by
  by_cases inside : index < (padRight32 bytes).size
  · rw [padRight32,Sequence.concat_right after inside,Sequence.zero_at]
  · exact ite_eq_right inside

/-- This is the minimum padding in the existing EVM word language. The final
    low-bit mask is essential: a zero remainder adds zero bytes, not 32. -/
def minimalPaddingExpr (length : Expr) : Expr :=
  .binary 0x16 (.binary 3 (.lit 32) (.binary 0x16 length (.lit 31))) (.lit 31)

def minimalPaddingWord (length : UInt256) : UInt256 :=
  UInt256.land (UInt256.sub 32 (UInt256.land length 31)) 31

theorem minimalPaddingWord_nat (length : UInt256) :
    (minimalPaddingWord length).toNat = paddingSize length.toNat := by
  have remainder : (UInt256.land length 31).toNat ≤ 32 := by
    rw [MemoryBuffer.tail_mask]
    have := Nat.mod_lt length.toNat (by decide : 0 < 32)
    omega
  rw [minimalPaddingWord,MemoryBuffer.tail_mask,sub32_nat _ remainder,MemoryBuffer.tail_mask]
  rfl

theorem minimalPaddingExpr_eval (env : SSA.Ref → UInt256) (length : Expr) :
    (minimalPaddingExpr length).eval env = (length.eval env).map minimalPaddingWord := by
  cases actual : length.eval env <;>
    simp [minimalPaddingExpr,minimalPaddingWord,Expr.eval,Word.binary,actual]

private theorem normalized_equal (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (left right : Expr)
    (same : Slices.scalar facts left = Slices.scalar facts right) :
    left.eval env = right.eval env := by
  rw [← Slices.scalar_eval env facts valid left,same,Slices.scalar_eval env facts valid]

private theorem and_swap (left right : UInt256) : UInt256.land left right = UInt256.land right left := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (left.toNat &&& right.toNat)%UInt256.size = (right.toNat &&& left.toNat)%UInt256.size
  rw [Nat.and_comm]

/-- A checked padding relation relates actual scalar expressions to the byte
    sequence's length.  It never infers clean storage or a valid ABI encoding. -/
structure PaddingRule (facts : List Fact) (length extra : Expr) : Type where
  sound : ∀ env, FactsHold env facts → ∀ n, length.eval env = some n →
    ∃ padding, extra.eval env = some padding ∧ padding.toNat = paddingSize n.toNat

private def minimalPadding (facts : List Fact) (length extra : Expr)
    (shape : Slices.scalar facts extra = Slices.scalar facts (minimalPaddingExpr length)) :
    PaddingRule facts length extra :=
  ⟨by
    intro env valid n evaluated
    refine ⟨minimalPaddingWord n,?_,minimalPaddingWord_nat n⟩
    rw [normalized_equal env facts valid _ _ shape,minimalPaddingExpr_eval,evaluated]
    rfl⟩

private def smallPadding (facts : List Fact) (length extra : Expr)
    (shape : Slices.scalar facts extra = Slices.scalar facts (.binary 3 (.lit 32) length))
    (positive : 0 < (boundsWith facts length).lo)
    (bound : (boundsWith facts length).hi ≤ 32) : PaddingRule facts length extra :=
  ⟨by
    intro env valid n evaluated
    have ranges := boundsWith_sound env facts length valid evaluated
    have nonzero : 0 < n.toNat := by have := ranges.1; omega
    have inside : n.toNat ≤ 32 := Nat.le_trans ranges.2 bound
    refine ⟨UInt256.sub 32 n,?_,?_⟩
    · rw [normalized_equal env facts valid _ _ shape]
      simp [Expr.eval,Word.binary,evaluated]
    · rw [sub32_nat n inside,paddingSize_small n.toNat nonzero inside]⟩

private def partialPadding (facts : List Fact) (length extra : Expr) (swap : Bool)
    (shape : Slices.scalar facts extra =
      Slices.scalar facts (.binary 3 (.lit 32)
        (if swap then .binary 0x16 (.lit 31) length else .binary 0x16 length (.lit 31))))
    (partial_ : LayoutArithmetic.partialKnown facts length = true) : PaddingRule facts length extra :=
  ⟨by
    intro env valid n evaluated
    have remainder := Nat.mod_lt n.toNat (by decide : 0 < 32)
    have nonzero := LayoutArithmetic.partialKnown_sound env facts valid length evaluated partial_
    have maskBound : (UInt256.land n 31).toNat ≤ 32 := by rw [MemoryBuffer.tail_mask]; omega
    refine ⟨UInt256.sub 32 (UInt256.land n 31),?_,?_⟩
    · rw [normalized_equal env facts valid _ _ shape]
      cases swap <;> simp [Expr.eval,Word.binary,evaluated,and_swap 31 n]
    · rw [sub32_nat _ maskBound,MemoryBuffer.tail_mask,paddingSize_partial n.toNat nonzero]⟩

def paddingRule? (facts : List Fact) (length extra : Expr) : Option (PaddingRule facts length extra) :=
  if shape : Slices.scalar facts extra = Slices.scalar facts (minimalPaddingExpr length) then
    some (minimalPadding facts length extra shape)
  else if checked : Slices.scalar facts extra = Slices.scalar facts (.binary 3 (.lit 32) length) ∧
      0 < (boundsWith facts length).lo ∧ (boundsWith facts length).hi ≤ 32 then
    some (smallPadding facts length extra checked.1 checked.2.1 checked.2.2)
  else if checked : Slices.scalar facts extra =
      Slices.scalar facts (.binary 3 (.lit 32) (.binary 0x16 length (.lit 31))) ∧
      LayoutArithmetic.partialKnown facts length = true then
    some (partialPadding facts length extra false checked.1 checked.2)
  else if checked : Slices.scalar facts extra =
      Slices.scalar facts (.binary 3 (.lit 32) (.binary 0x16 (.lit 31) length)) ∧
      LayoutArithmetic.partialKnown facts length = true then
    some (partialPadding facts length extra true checked.1 checked.2)
  else none

/-- This is a view of the existing byte algebra, not a new executable opcode.
    The renderer may print `pad_right_32(body)` only with this certificate. -/
structure RightPadView (facts : List Fact) (input : Value) where
  body : Value
  sound : ∀ env, FactsHold env.words facts →
    Same (input.eval env) ((body.eval env).map padRight32)

private def paddingView (facts : List Fact) (body : Value) (length extra : Expr)
    (extent : Widths.Extent facts body)
    (lengthEq : extent.expression = length)
    (rule : PaddingRule facts length extra) : RightPadView facts (.concat body (.zero extra)) :=
  ⟨body,by
    intro env valid
    obtain ⟨n,evaluated⟩ := ByteQuery.scalarTotal_sound env.words extent.expression extent.total
    rw [lengthEq] at evaluated
    obtain ⟨padding,computed,size⟩ := rule.sound env.words valid n evaluated
    cases source : body.eval env with
    | none => simp only [Value.eval,source]; exact .failed
    | some sequence =>
        have sequenceSize := extent.sound env valid sequence source n (lengthEq ▸ evaluated)
        simp only [Value.eval,source,computed,Option.map_some]
        change Same (some (sequence.concat (Sequence.zero padding.toNat))) (some (padRight32 sequence))
        rw [size,← sequenceSize]
        exact .refl _⟩

def minimallyPadded (body : Value) (length : Expr) : Value :=
  .concat body (.zero (minimalPaddingExpr length))

/-- Materialize minimum padding as existing byte constructors. This checked
    encoding is consumed by dependency analysis as well as the renderer. -/
def minimalView (facts : List Fact) (body : Value) (extent : Widths.Extent facts body) :
    RightPadView facts (minimallyPadded body extent.expression) :=
  paddingView facts body extent.expression (minimalPaddingExpr extent.expression) extent rfl
    (minimalPadding facts extent.expression (minimalPaddingExpr extent.expression) rfl)

def rightPad? (facts : List Fact) (input : Value) : Option (RightPadView facts input) :=
  match input with
  | .concat body (.zero extra) =>
      match Widths.extent? facts body with
      | none => none
      | some extent =>
          match paddingRule? facts extent.expression extra with
          | none => none
          | some rule => some (paddingView facts body extent.expression extra extent rfl rule)
  | _ => none

end Decompiler.Reading.ByteCanonical
