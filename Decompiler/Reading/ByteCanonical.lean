import Decompiler.Reading.ByteCanonicalFacts
import Decompiler.Reading.ByteCanonicalSlices
import Decompiler.Reading.ByteCanonicalPadding
import Decompiler.Memory.ByteContext
import Decompiler.Reading.BranchFacts

namespace Decompiler.Reading.ByteCanonical

open EvmSemantics MemoryBytes MemoryBytes.ByteNormalize

/-- The concrete expression recognized by the byte rewrite.  It uses the
    existing EVM scalar operations, including their modular arithmetic. -/
def tailMaskExpr (kept : Expr) : Expr :=
  .unary 0x19 (.binary 0x03
    (.binary 0x0a (.lit 256) (.binary 0x03 (.lit 32) kept)) (.lit 1))

theorem tailMaskExpr_eval (env : SSA.Ref → UInt256) (kept : Expr) :
    (tailMaskExpr kept).eval env = (kept.eval env).map tailMask := by
  cases actual : kept.eval env <;>
    simp [tailMaskExpr,Expr.eval,Word.unary,Word.binary,actual,tailMask]

/-- Successful structural recognition carries both the exact shape and the
    range checked by production.  No source PC, name, or contract is involved. -/
structure MaskView (facts : List Fact) (expression : Expr) where
  kept : Expr
  shape : expression = tailMaskExpr kept
  bounded : (boundsWith facts kept).hi ≤ 32

def maskView? (facts : List Fact) (expression : Expr) : Option (MaskView facts expression) :=
  let candidate := match expression with
    | .unary _ (.binary _ (.binary _ _ (.binary _ _ kept)) _) => some kept
    | _ => none
  match candidate with
  | some kept =>
      if checked : expression = tailMaskExpr kept ∧ (boundsWith facts kept).hi ≤ 32 then
        some ⟨kept,checked.1,checked.2⟩
      else none
  | none => none

/-- Resolving a saved scalar load is separate from algebraic normalization.
    The caller supplies an already recovered immutable 32-byte value, never a
    newly executed SLOAD, GAS, or returndata operation. -/
abbrev WordBytes := Expr → Option Value

def WordBytes.Holds (env : Environment) (resolve : WordBytes) : Prop :=
  ∀ expression bytes, resolve expression = some bytes →
    Same (bytes.eval env) ((Value.word expression).eval env)

def wordBytes (resolve : WordBytes) (expression : Expr) : Value :=
  (resolve expression).getD (.word expression)

theorem wordBytes_same (env : Environment) (resolve : WordBytes)
    (valid : resolve.Holds env) (expression : Expr) :
    Same ((wordBytes resolve expression).eval env) ((Value.word expression).eval env) := by
  cases found : resolve expression with
  | none => simp only [wordBytes,found,Option.getD_none]; exact .refl _
  | some bytes => simpa only [wordBytes,found,Option.getD_some] using valid expression bytes found

/-- A canonical byte prefix with explicit zeros.  All sizes remain expressions
    in the existing byte algebra, so the executable HIR language is untouched. -/
def maskedPrefix (bytes : Value) (kept : Expr) : Value :=
  .concat (.slice bytes (.lit 0) kept) (.zero (.binary 0x03 (.lit 32) kept))

private theorem same_symm {left right : Option Sequence} (same : Same left right) :
    Same right left := by
  cases same with
  | failed => exact .failed
  | values equal => exact .values ⟨equal.1.symm,fun i => (equal.2 i).symm⟩

theorem maskedPrefix_word_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (data kept : Expr)
    (bound : (boundsWith facts kept).hi ≤ 32) :
    Same ((maskedPrefix (.word data) kept).eval env)
      ((Value.word (.binary 0x16 data (tailMaskExpr kept))).eval env) := by
  cases dataEval : data.eval env.words with
  | none =>
      simp [maskedPrefix,Value.eval,Expr.eval,Word.binary,dataEval]
      exact .failed
  | some word =>
      cases keptEval : kept.eval env.words with
      | none =>
          simp [maskedPrefix,Value.eval,Expr.eval,Word.binary,dataEval,tailMaskExpr_eval,keptEval]
          exact .failed
      | some amount =>
          have inside : amount.toNat ≤ 32 :=
            Nat.le_trans (boundsWith_sound env.words facts kept valid keptEval).2 bound
          simp only [maskedPrefix,Value.eval,Expr.eval,Word.binary,dataEval,keptEval,
            tailMaskExpr_eval,Option.map_some]
          change Same
            (some (((Sequence.ofBytes (IR.be32 word)).slice 0 amount.toNat).concat
              (Sequence.zero (UInt256.sub 32 amount).toNat)))
            (some (Sequence.ofBytes (IR.be32 (UInt256.land word (tailMask amount)))))
          rw [sub32_nat amount inside]
          exact same_symm (.values (tailMask_sequence word amount inside))

theorem maskedPrefix_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (resolve : WordBytes) (resolved : resolve.Holds env)
    (data kept : Expr) (bound : (boundsWith facts kept).hi ≤ 32) :
    Same ((maskedPrefix (wordBytes resolve data) kept).eval env)
      ((Value.word (.binary 0x16 data (tailMaskExpr kept))).eval env) := by
  have replace := Same.concat
    ((wordBytes_same env resolve resolved data).slice (some 0) (kept.eval env.words))
    (.refl ((Value.zero (.binary 0x03 (.lit 32) kept)).eval env))
  exact replace.trans (maskedPrefix_word_same env facts valid data kept bound)

private theorem and_swap (left right : UInt256) : UInt256.land left right = UInt256.land right left := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (left.toNat &&& right.toNat)%UInt256.size = (right.toNat &&& left.toNat)%UInt256.size
  rw [Nat.and_comm]

private theorem and_expr_swap (env : SSA.Ref → UInt256) (left right : Expr) :
    (Expr.binary 0x16 left right).eval env = (Expr.binary 0x16 right left).eval env := by
  cases h : left.eval env <;> cases k : right.eval env <;>
    simp [Expr.eval,Word.binary,h,k,and_swap]

/-- One actual word rewrite.  Both operand orders of AND are accepted.  A
    rejected shape remains exact, including unsupported/partial expressions. -/
def rewriteWord (facts : List Fact) (resolve : WordBytes) (expression : Expr) : Value :=
  match expression with
  | .binary 0x16 left right =>
      match maskView? facts right with
      | some mask => maskedPrefix (wordBytes resolve left) mask.kept
      | none => match maskView? facts left with
        | some mask => maskedPrefix (wordBytes resolve right) mask.kept
        | none => wordBytes resolve expression
  | _ => wordBytes resolve expression

theorem rewriteWord_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (resolve : WordBytes) (resolved : resolve.Holds env)
    (expression : Expr) :
    Same ((rewriteWord facts resolve expression).eval env) ((Value.word expression).eval env) := by
  unfold rewriteWord
  split
  · rename_i left right
    split
    · rename_i mask _
      rcases mask with ⟨kept,shape,bound⟩
      dsimp only
      rw [shape]
      exact maskedPrefix_same env facts valid resolve resolved left kept bound
    · split
      · rename_i mask _
        rcases mask with ⟨kept,shape,bound⟩
        have swapped := and_expr_swap env.words left right
        simp only [Value.eval,swapped]
        rw [shape]
        exact maskedPrefix_same env facts valid resolve resolved right kept bound
      · exact wordBytes_same env resolve resolved _
  · exact wordBytes_same env resolve resolved _

/-- Bottom-up rewriting changes only immutable byte values.  A source value
    is never evaluated early, and choices retain their original lazy branches. -/
def canonicalizeValue (facts : List Fact) (resolve : WordBytes) : Value → Value
  | .word expression => rewriteWord facts resolve expression
  | .concat left right =>
      (Slices.append facts (canonicalizeValue facts resolve left) (canonicalizeValue facts resolve right)).val
  | .slice bytes offset size => (Slices.slice facts (canonicalizeValue facts resolve bytes) offset size).val
  | .select condition yes no => .select condition
      (canonicalizeValue (BranchFacts.assume facts condition true) resolve yes)
      (canonicalizeValue (BranchFacts.assume facts condition false) resolve no)
  | .imageWrite previous start words bytes =>
      .imageWrite (canonicalizeValue facts resolve previous) start words (canonicalizeValue facts resolve bytes)
  | .imageSlice previous start size => .imageSlice (canonicalizeValue facts resolve previous) start size
  | other => other

theorem canonicalizeValue_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (resolve : WordBytes) (resolved : resolve.Holds env)
    (value : Value) :
    Same ((canonicalizeValue facts resolve value).eval env) (value.eval env) := by
  induction value generalizing facts with
  | word expression => exact rewriteWord_same env facts valid resolve resolved expression
  | concat left right ih jh =>
      exact ((Slices.append facts _ _).property env valid).trans ((ih facts valid).concat (jh facts valid))
  | slice bytes offset size ih =>
      exact ((Slices.slice facts _ _ _).property env valid).trans
        ((ih facts valid).slice (offset.eval env.words) (size.eval env.words))
  | select condition yes no ih jh =>
      cases computed : condition.eval env.words with
      | none => simp only [canonicalizeValue,Value.eval,computed]; exact .failed
      | some value =>
          by_cases zero : value.toNat = 0
          · simp [canonicalizeValue,Value.eval,computed,zero]
            exact jh _ (BranchFacts.assume_sound env.words facts valid condition false computed zero)
          · simp [canonicalizeValue,Value.eval,computed,zero]
            exact ih _ (BranchFacts.assume_sound env.words facts valid condition true computed zero)
  | imageWrite previous start words bytes ih jh =>
      exact (ih facts valid).write (jh facts valid) (start.eval env.words) words
  | imageSlice previous start size ih => exact (ih facts valid).query (start.eval env.words) (size.eval env.words)
  | empty | byte | zero | source | saved | region | returnedPrefix | storageWords => exact .refl _

end Decompiler.Reading.ByteCanonical
