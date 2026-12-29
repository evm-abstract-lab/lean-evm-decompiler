import Decompiler.Reading.ByteCanonicalScalars
import Decompiler.Reading.LayoutArithmetic
import Decompiler.Reading.BranchFacts
import Decompiler.Memory.ByteScalarFacts

namespace Decompiler.Reading.ByteCanonical.Ranges

open EvmSemantics MemoryBytes

private theorem add_zero (value : UInt256) : UInt256.add value 0 = value := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (value.toNat+0)%UInt256.size = value.toNat
  have small : value.toNat < UInt256.size := value.val.isLt
  rw [Nat.add_zero,Nat.mod_eq_of_lt small]

private theorem zero_add (value : UInt256) : UInt256.add 0 value = value := by
  rw [WordLayout.add_comm,add_zero]

/-- The final complete-word offset equals the number of bytes before the
    partial tail. This is false for zero remainder, which is why that path
    fact remains an explicit premise. No storage encoding is assumed. -/
theorem rounded_tail (length : UInt256) (small : length.toNat ≤ 2^255-1)
    (partial_ : length.toNat%32 ≠ 0) :
    UInt256.sub (UInt256.mul (UInt256.div (UInt256.add length 31) 32) 32) 32 =
      UInt256.sub length (UInt256.land length 31) := by
  have identity := LayoutArithmetic.tail_word 0 length small partial_
  rw [zero_add] at identity
  rw [WordLayout.add_comm (UInt256.sub 0 32),WordLayout.add_sub_assoc,add_zero] at identity
  exact identity.symm

def roundedTail (length : Expr) : Expr :=
  .binary 3 (LayoutArithmetic.rounded length) (.lit 32)

def prefixLength (length : Expr) : Expr :=
  .binary 3 length (.binary 0x16 length (.lit 31))

theorem prefixLength_eval (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (length : Expr)
    (small : (boundsWith facts length).hi ≤ 2^255-1)
    (partial_ : LayoutArithmetic.partialKnown facts length = true) :
    (prefixLength length).eval env = (roundedTail length).eval env := by
  cases computed : length.eval env with
  | none => simp [prefixLength,roundedTail,LayoutArithmetic.rounded,Expr.eval,Word.binary,computed]
  | some value =>
      have bound := Nat.le_trans (boundsWith_sound env facts length valid computed).2 small
      have remainder := LayoutArithmetic.partialKnown_sound env facts valid length computed partial_
      simp [prefixLength,roundedTail,LayoutArithmetic.rounded,Expr.eval,Word.binary,computed,
        rounded_tail value bound remainder]

/-- The matcher validates the complete expression, not just the candidate
    extracted from its multiplication/division spine. -/
def tail (facts : List Fact) (expression : Expr) : Expr :=
  let candidate := match expression with
    | .binary _ (.binary _ (.binary _ (.binary _ length _) _) _) _ => some length
    | _ => none
  match candidate with
  | none => expression
  | some length =>
      if expression = roundedTail length ∧ (boundsWith facts length).hi ≤ 2^255-1 ∧
          LayoutArithmetic.partialKnown facts length = true then
        prefixLength length
      else expression

theorem tail_eval (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (expression : Expr) :
    (tail facts expression).eval env = expression.eval env := by
  unfold tail
  split
  · dsimp only
    split
    · rename_i checked
      rcases checked with ⟨shape,small,partial_⟩
      rw [shape]
      exact prefixLength_eval env facts valid _ small partial_
    · rfl
  · rfl

/-- Existing proved range-sensitive scalar rules also belong in the byte
    domain. A short-path length bound removes a redundant low-bit mask; a
    partial-tail fact relates the rounded source offset to the prefix length. -/
def pass (facts : List Fact) : Expr → Expr
  | .unary op value => .unary op (pass facts value)
  | .binary op left right =>
      let left := pass facts left
      let right := pass facts right
      tail facts (if op = 0x16 then maskUnder facts left right else .binary op left right)
  | .ternary op a b c => .ternary op (pass facts a) (pass facts b) (pass facts c)
  | other => other

theorem pass_eval (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (expression : Expr) :
    (pass facts expression).eval env = expression.eval env := by
  induction expression with
  | unary op value ih => simp only [pass,Expr.eval,ih]
  | binary op left right ih jh =>
      rw [pass,tail_eval env facts valid]
      split
      · rename_i equal
        subst op
        rw [maskUnder_sound env facts valid]
        simp only [Expr.eval,ih,jh]
      · simp only [Expr.eval,ih,jh]
  | ternary op a b c ih jh kh => simp only [pass,Expr.eval,ih,jh,kh]
  | ref | lit | sampledHash | sampledUnary => rfl

private def tailShape : Expr → Bool
  | .binary 3 (.binary 2 (.binary 4 (.binary 1 _ _) _) _) _ => true
  | _ => false

private theorem tail_irrelevant (facts : List Fact) (e : Expr) (miss : tailShape e = false) :
    tail facts e = e := by
  unfold tail
  split
  · dsimp only
    split
    · rename_i shape
      rw [shape.1] at miss
      contradiction
    · rfl
  · rfl

/-- Range facts can only matter at a mask or a candidate rounded-tail
    subtraction. Sampled words are atomic in the original traversal. -/
private def mayRefine : Expr → Bool
  | .unary _ arg => mayRefine arg
  | e@(.binary op left right) =>
      op == 0x16 || tailShape e || mayRefine left || mayRefine right
  | .ternary _ a b c => mayRefine a || mayRefine b || mayRefine c
  | _ => false

private theorem pass_unchanged (facts : List Fact) (e : Expr) (no : mayRefine e = false) :
    pass facts e = e := by
  induction e with
  | ref | lit | sampledHash | sampledUnary => rfl
  | unary op arg ih => rw [pass,ih no]
  | ternary op a b c ih jh kh =>
    simp only [mayRefine,Bool.or_eq_false_iff] at no
    rw [pass,ih no.1.1,jh no.1.2,kh no.2]
  | binary op left right ih jh =>
    simp only [mayRefine,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at no
    rw [pass,ih no.1.2,jh no.2]
    dsimp only
    rw [ite_eq_right no.1.1.1]
    exact tail_irrelevant _ _ no.1.1.2

/-- Check ranges after the original scalar pass. If that pass needs no
    further changes, idempotence makes its result available directly. -/
def finish (facts : List Fact) (scalar : Expr) : Expr :=
  let result := pass facts scalar
  if result == scalar then scalar else Scalars.normalize result

theorem finish_eq (facts : List Fact) (expression : Expr) :
    finish facts (Scalars.normalize expression) =
      Scalars.normalize (pass facts (Scalars.normalize expression)) := by
  unfold finish
  dsimp only
  split
  · rename_i equal
    rw [beq_iff_eq.mp equal,Scalars.normalize_idempotent]
  · rfl

def normalize (facts : List Fact) (expression : Expr) : Expr :=
  let scalar := Scalars.normalize expression
  if mayRefine scalar then finish (Scalars.facts facts) scalar else scalar

theorem normalize_eq (facts : List Fact) (expression : Expr) :
    normalize facts expression =
      Scalars.normalize (pass (Scalars.facts facts) (Scalars.normalize expression)) := by
  unfold normalize
  dsimp only
  split
  · exact finish_eq _ _
  · rename_i absent
    rw [pass_unchanged _ _ (Bool.eq_false_iff.mpr absent),Scalars.normalize_idempotent]

theorem normalize_eval (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (expression : Expr) :
    (normalize facts expression).eval env = expression.eval env := by
  rw [normalize_eq,Scalars.normalize_eval,
    pass_eval env (Scalars.facts facts) (Scalars.facts_sound env facts valid),Scalars.normalize_eval]

/-- Transport checked scalar ranges to the rewritten spellings while keeping
    the original keys available for snapshot and source-condition consumers. -/
def facts (original : List Fact) : List Fact :=
  original ++ original.map (fun (expression,range) => (normalize original expression,range))

theorem facts_sound (env : SSA.Ref → UInt256) (original : List Fact)
    (valid : FactsHold env original) : FactsHold env (facts original) := by
  intro expression range member actual computed
  rcases List.mem_append.mp member with old | fresh
  · exact valid expression range old actual computed
  · obtain ⟨⟨source,bound⟩,present,equal⟩ := List.mem_map.mp fresh
    simp only [Prod.mk.injEq] at equal
    rcases equal with ⟨rfl,rfl⟩
    rw [normalize_eval env original valid source] at computed
    exact valid source bound present actual computed

/-- Path facts are local to each actual byte choice. This lets the short
    payload use its full length and the long payload join its precise prefix
    and tail, without installing either conclusion at the function entry. -/
def value (facts : List Fact) : Value → Value
  | .word e => .word (normalize facts e)
  | .byte e => .byte (normalize facts e)
  | .zero n => .zero (normalize facts n)
  | .source kind pc offset size => .source kind pc (normalize facts offset) (normalize facts size)
  | .saved pc size => .saved pc (normalize facts size)
  | .region reference size => .region reference (normalize facts size)
  | .returnedPrefix pc capacity => .returnedPrefix pc (normalize facts capacity)
  | .storageWords pc key count => .storageWords pc (normalize facts key) (normalize facts count)
  | .concat left right => .concat (value facts left) (value facts right)
  | .slice bytes offset size => .slice (value facts bytes) (normalize facts offset) (normalize facts size)
  | .select condition yes no => .select (normalize facts condition)
      (value (BranchFacts.assume facts condition true) yes)
      (value (BranchFacts.assume facts condition false) no)
  | .imageWrite previous start words bytes =>
      .imageWrite (value facts previous) (normalize facts start) words (value facts bytes)
  | .imageSlice previous start size => .imageSlice (value facts previous) (normalize facts start) (normalize facts size)
  | .empty => .empty

theorem value_eval (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (input : Value) :
    (value facts input).eval env = input.eval env := by
  induction input generalizing facts with
  | select condition yes no ih jh =>
      simp only [value,Value.eval,normalize_eval env.words facts valid]
      cases computed : condition.eval env.words with
      | none => simp
      | some actual =>
          by_cases zero : actual.toNat = 0
          · simpa [zero] using
              jh _ (BranchFacts.assume_sound env.words facts valid condition false computed zero)
          · simpa [zero] using
              ih _ (BranchFacts.assume_sound env.words facts valid condition true computed zero)
  | empty => rfl
  | word | byte | zero | source | saved | region | returnedPrefix | storageWords =>
      simp only [value,Value.eval,normalize_eval env.words facts valid]
  | concat left right ih jh => simp only [value,Value.eval,ih facts valid,jh facts valid]
  | slice bytes offset size ih =>
      simp only [value,Value.eval,ih facts valid,normalize_eval env.words facts valid]
  | imageWrite previous start words bytes ih jh =>
      simp only [value,Value.eval,ih facts valid,jh facts valid,normalize_eval env.words facts valid]
  | imageSlice previous start size ih =>
      simp only [value,Value.eval,ih facts valid,normalize_eval env.words facts valid]

end Decompiler.Reading.ByteCanonical.Ranges
