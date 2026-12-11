import Decompiler.Reading.ByteCanonicalFacts
import Decompiler.Memory.ByteContext

namespace Decompiler.Reading.ByteCanonical.Prefix

open EvmSemantics MemoryBytes MemoryBytes.ByteNormalize

def bytePower (count : Nat) : UInt256 := UInt256.ofNat (256^count)

def clearSuffix (word : UInt256) (count : Nat) : UInt256 :=
  UInt256.mul (UInt256.div word (bytePower count)) (bytePower count)

theorem bytePower_nat (count : Nat) (inside : count < 32) :
    (bytePower count).toNat = 256^count := by
  change (256^count)%UInt256.size = 256^count
  apply Nat.mod_eq_of_lt
  change 256^count < 256^32
  exact Nat.pow_lt_pow_right (by decide) inside

/-- Division followed by multiplication rounds down. Its product is at most
    the original word, so there is no hidden modular multiplication overflow. -/
theorem clearSuffix_nat (word : UInt256) (count : Nat) (inside : count < 32) :
    (clearSuffix word count).toNat = word.toNat / 256^count * 256^count := by
  have factor := bytePower_nat count inside
  have positive : 0 < 256^count := Nat.pow_pos (by decide)
  have nonzero : (bytePower count).val.val ≠ 0 := by
    change (bytePower count).toNat ≠ 0
    rw [factor]
    omega
  have small : word.toNat / 256^count * 256^count < UInt256.size :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) word.val.isLt
  simp only [clearSuffix,UInt256.div,nonzero,↓reduceIte]
  change (word.toNat / (bytePower count).toNat * (bytePower count).toNat)%UInt256.size = _
  rw [factor,Nat.mod_eq_of_lt small]

private theorem rounded_div (word count exponent : Nat) (before : count ≤ exponent) :
    (word / 256^count * 256^count) / 256^exponent = word / 256^exponent := by
  have power : 256^exponent = 256^count * 256^(exponent-count) := by
    rw [← Nat.pow_add,Nat.add_sub_of_le before]
  rw [power,Nat.mul_comm (word / 256^count) (256^count),
    Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide)),Nat.div_div_eq_div_mul]

/-- Clearing any number of trailing bytes leaves every preceding big-endian
    byte intact, including inputs with arbitrary nonzero low-byte contents. -/
theorem clearSuffix_byte (word : UInt256) (count index : Nat) (inside : count < 32)
    (before : index < 32-count) :
    (IR.be32 (clearSuffix word count))[index]?.getD 0 = (IR.be32 word)[index]?.getD 0 := by
  have byteInside : index < 32 := by omega
  rw [Proof.Memory.be32_byte _ _ byteInside,Proof.Memory.be32_byte _ _ byteInside,
    clearSuffix_nat word count inside,rounded_div word.toNat count (31-index) (by omega)]

theorem clearSuffix_slice (word : UInt256) (count offset size : Nat)
    (inside : count < 32) (before : offset+size ≤ 32-count) :
    ((Sequence.ofBytes (IR.be32 word)).slice offset size).Equivalent
      ((Sequence.ofBytes (IR.be32 (clearSuffix word count))).slice offset size) := by
  constructor
  · rfl
  · intro index
    by_cases available : index < size
    · rw [Sequence.slice_at available,Sequence.slice_at available,Sequence.ofBytes_at,Sequence.ofBytes_at]
      exact (clearSuffix_byte word count (offset+index) inside (by omega)).symm
    · simp [Sequence.slice,Sequence.at,available]

def clearExpr (word : Expr) (count : Nat) : Expr :=
  .binary 2 (.binary 4 word (.lit (bytePower count))) (.lit (bytePower count))

theorem clearExpr_eval (env : SSA.Ref → UInt256) (word : Expr) (count : Nat) :
    (clearExpr word count).eval env = (word.eval env).map (fun value => clearSuffix value count) := by
  cases computed : word.eval env <;> simp [clearExpr,Expr.eval,Word.binary,computed,clearSuffix]

/-- Check the complete typed arithmetic expression after locating a candidate
    scale. Only literal byte powers below the word modulus are admitted. -/
structure View (expression : Expr) where
  word : Expr
  count : Nat
  shape : expression = clearExpr word count
  inside : count < 32

def view? (expression : Expr) : Option (View expression) :=
  let candidate := match expression with
    | .binary _ (.binary _ word (.lit scale)) _ =>
        ((List.range 32).find? (fun count => bytePower count == scale)).map (word,·)
    | _ => none
  match candidate with
  | none => none
  | some (word,count) =>
      if checked : expression = clearExpr word count ∧ count < 32 then
        some ⟨word,count,checked.1,checked.2⟩
      else none

theorem slice_same (env : Environment) (facts : List Fact) (valid : FactsHold env.words facts)
    (word offset size : Expr) (count : Nat) (inside : count < 32)
    (before : (boundsWith facts offset).hi+(boundsWith facts size).hi ≤ 32-count) :
    Same ((Value.slice (.word word) offset size).eval env)
      ((Value.slice (.word (clearExpr word count)) offset size).eval env) := by
  cases computed : word.eval env.words with
  | none => simp [Value.eval,computed,clearExpr_eval]; exact .failed
  | some value =>
      cases ho : offset.eval env.words with
      | none => simp [Value.eval,computed,ho,clearExpr_eval]; exact .failed
      | some position =>
          cases hs : size.eval env.words with
          | none => simp [Value.eval,computed,ho,hs,clearExpr_eval]; exact .failed
          | some length =>
              have offsetBound := (boundsWith_sound env.words facts offset valid ho).2
              have sizeBound := (boundsWith_sound env.words facts size valid hs).2
              simp only [Value.eval,computed,ho,hs,clearExpr_eval,Option.map_some]
              exact .values (clearSuffix_slice value count position.toNat length.toNat inside (by omega))

/-- A slice wholly before the cleared suffix can reuse the original word.
    All scalar operands still evaluate, so even a zero-length query preserves
    failure behavior. The matcher is shared by every byte-value consumer. -/
def slice? (facts : List Fact) (bytes : Value) (offset size : Expr) :
    Option { result : Value // ∀ env, FactsHold env.words facts →
      Same (result.eval env) ((Value.slice bytes offset size).eval env) } :=
  match bytes with
  | .word expression => match view? expression with
    | none => none
    | some decoded =>
      if before : (boundsWith facts offset).hi+(boundsWith facts size).hi ≤ 32-decoded.count then
        some ⟨.slice (.word decoded.word) offset size,by
          intro env valid
          rcases decoded with ⟨word,count,shape,inside⟩
          dsimp only at before ⊢
          rw [shape]
          exact slice_same env facts valid word offset size count inside before⟩
      else none
  | _ => none

end Decompiler.Reading.ByteCanonical.Prefix
