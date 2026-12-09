import Decompiler.Reading.WordLayout
import Decompiler.Memory.ByteContext
import Decompiler.Simplify
import Decompiler.Analysis.FixedPoint

namespace Decompiler.Reading.ByteCanonical.Scalars

open EvmSemantics MemoryBytes

private theorem mul_comm (left right : UInt256) :
    UInt256.mul left right = UInt256.mul right left := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (left.toNat * right.toNat) % UInt256.size = (right.toNat * left.toNat) % UInt256.size
  rw [Nat.mul_comm]

private theorem and_comm (left right : UInt256) :
    UInt256.land left right = UInt256.land right left := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (left.toNat &&& right.toNat) % UInt256.size = (right.toNat &&& left.toNat) % UInt256.size
  rw [Nat.and_comm]

private theorem sub_self (value : UInt256) : UInt256.sub value value = 0 := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (UInt256.size-value.toNat+value.toNat) % UInt256.size = 0
  have bound : value.toNat ≤ UInt256.size := Nat.le_of_lt value.val.isLt
  rw [Nat.sub_add_cancel bound,Nat.mod_self]

private theorem sub_sub_comm (first second last : UInt256) :
    UInt256.sub (UInt256.sub first second) last =
      UInt256.sub (UInt256.sub first last) second := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (UInt256.size-last.toNat+(UInt256.size-second.toNat+first.toNat)%UInt256.size)%UInt256.size =
    (UInt256.size-second.toNat+(UInt256.size-last.toNat+first.toNat)%UInt256.size)%UInt256.size
  rw [Nat.add_mod_mod,Nat.add_mod_mod]
  congr 1
  omega

private theorem add_sub_left (first second : UInt256) :
    UInt256.add first (UInt256.sub second first) = second := by
  rw [WordLayout.add_comm,WordLayout.sub_add_cancel]

/-- Give equivalent constant-left and constant-right calculations the same
    syntax before comparing saved lengths or pointers. Sampled expressions
    remain atomic; this operation never creates or repeats an EVM sample. -/
def constantRight : Expr → Expr
  | .binary 1 (.lit n) other => .binary 1 other (.lit n)
  | .binary 2 (.lit n) other => .binary 2 other (.lit n)
  | .binary 0x16 (.lit n) other => .binary 0x16 other (.lit n)
  | other => other

theorem constantRight_eval (env : SSA.Ref → UInt256) (expression : Expr) :
    (constantRight expression).eval env = expression.eval env := by
  fun_cases constantRight expression
  · rename_i n other
    cases h : other.eval env <;> simp [Expr.eval,Word.binary,h,WordLayout.add_comm]
  · rename_i n other
    cases h : other.eval env <;> simp [Expr.eval,Word.binary,h,mul_comm]
  · rename_i n other
    cases h : other.eval env <;> simp [Expr.eval,Word.binary,h,and_comm]
  · rfl

def fold : Expr → Expr
  | .unary op value => (Expr.reduceUnary op value).val
  | .binary op left right => (Expr.reduceBinary op left right).val
  | .ternary op a b c => Expr.foldTernary op a b c
  | other => other

theorem fold_eval (env : SSA.Ref → UInt256) (expression : Expr) :
    (fold expression).eval env = expression.eval env := by
  cases expression with
  | unary op value => exact (Expr.reduceUnary op value).property env
  | binary op left right => exact (Expr.reduceBinary op left right).property env
  | ternary op a b c => exact Expr.eval_foldTernary env op a b c
  | ref | lit | sampledHash | sampledUnary => rfl

def nodes : Expr → Nat
  | .unary _ value => 1 + nodes value
  | .binary _ left right => 1 + nodes left + nodes right
  | .ternary _ a b c => 1 + nodes a + nodes b + nodes c
  | _ => 1

/-- Self-cancellation requires totality; a fact about a failed scalar is not
    sufficient evidence to replace `x - x` by a successful literal zero. -/
def subtract (left right : Expr) : Expr.Rewrite (.binary 3 left right) :=
  if checked : left = right ∧ ByteQuery.scalarTotal left = true then
    ⟨.lit 0,by
      intro env
      rcases checked with ⟨rfl,total⟩
      obtain ⟨value,computed⟩ := ByteQuery.scalarTotal_sound env left total
      simp [Expr.eval,Word.binary,computed,sub_self]⟩
  else ⟨fold (WordLayout.step (.binary 3 left right)),by
    intro env
    rw [fold_eval,WordLayout.step_eval]⟩

/-- The last subtraction may cancel an earlier address even with a remainder
    subtraction between them. Admit reassociation only when it actually
    removes scalar structure, avoiding a commutativity rewrite cycle. -/
def cancel : (expression : Expr) → Expr.Rewrite expression
  | .binary 3 (.binary 3 first middle) last =>
      let reduced := subtract first last
      if nodes reduced.val < nodes (.binary 3 first last) then
        ⟨.binary 3 reduced.val middle,by
          intro env
          have replace : (Expr.binary 3 reduced.val middle).eval env =
              (Expr.binary 3 (.binary 3 first last) middle).eval env := by
            simp only [Expr.eval,reduced.property env]
          rw [replace]
          cases hf : first.eval env <;> cases hm : middle.eval env <;> cases hl : last.eval env <;>
            simp [Expr.eval,Word.binary,hf,hm,hl,sub_sub_comm]⟩
      else subtract (.binary 3 first middle) last
  | .binary 3 left right => subtract left right
  | .binary 1 (.binary 3 first removed) last =>
      if checked : removed = last ∧ ByteQuery.scalarTotal removed = true then
        ⟨first,by
          intro env
          rcases checked with ⟨rfl,total⟩
          obtain ⟨value,computed⟩ := ByteQuery.scalarTotal_sound env removed total
          cases hf : first.eval env <;>
            simp [Expr.eval,Word.binary,hf,computed,WordLayout.sub_add_cancel]⟩
      else ⟨.binary 1 (.binary 3 first removed) last,fun _ => rfl⟩
  | .binary 1 first (.binary 3 middle removed) =>
      if checked : first = removed ∧ ByteQuery.scalarTotal removed = true then
        ⟨middle,by
          intro env
          rcases checked with ⟨rfl,total⟩
          obtain ⟨value,computed⟩ := ByteQuery.scalarTotal_sound env first total
          cases hm : middle.eval env <;>
            simp [Expr.eval,Word.binary,hm,computed,add_sub_left]⟩
      else ⟨.binary 1 first (.binary 3 middle removed),fun _ => rfl⟩
  | other => ⟨other,fun _ => rfl⟩

def step (expression : Expr) : Expr :=
  fold (cancel (WordLayout.step (constantRight expression))).val

theorem step_eval (env : SSA.Ref → UInt256) (expression : Expr) :
    (step expression).eval env = expression.eval env := by
  rw [step,fold_eval,(cancel _).property env,WordLayout.step_eval,constantRight_eval]

def pass : Expr → Expr
  | .unary op value => step (.unary op (pass value))
  | .binary op left right => step (.binary op (pass left) (pass right))
  | .ternary op a b c => step (.ternary op (pass a) (pass b) (pass c))
  | other => other

theorem pass_eval (env : SSA.Ref → UInt256) (expression : Expr) :
    (pass expression).eval env = expression.eval env := by
  induction expression with
  | unary op value ih => rw [pass,step_eval]; simp only [Expr.eval,ih]
  | binary op left right ih jh => rw [pass,step_eval]; simp only [Expr.eval,ih,jh]
  | ternary op a b c ih jh kh => rw [pass,step_eval]; simp only [Expr.eval,ih,jh,kh]
  | ref | lit | sampledHash | sampledUnary => rfl

def fuel (expression : Expr) : Nat := min 127 (2 * nodes expression) + 1

def normalize (expression : Expr) : Expr :=
  (Analysis.FixedPoint.iterate pass (fuel expression) expression).accepted expression

theorem normalize_eval (env : SSA.Ref → UInt256) (expression : Expr) :
    (normalize expression).eval env = expression.eval env :=
  Analysis.FixedPoint.accepted_related pass (fun left right => left.eval env = right.eval env)
    (fun _ => rfl) Eq.trans (pass_eval env) (fuel expression) expression

theorem normalize_idempotent (expression : Expr) : normalize (normalize expression) = normalize expression :=
  Analysis.FixedPoint.accepted_idempotent pass fuel (fun _ => Nat.zero_lt_succ _) expression

/-- Rewrite the actual typed byte value, so the final dependency graph sees
    scalar cancellations before deciding which captures must remain live. -/
def value : Value → Value
  | .word e => .word (normalize e)
  | .byte e => .byte (normalize e)
  | .zero n => .zero (normalize n)
  | .source kind pc offset size => .source kind pc (normalize offset) (normalize size)
  | .saved pc size => .saved pc (normalize size)
  | .region reference size => .region reference (normalize size)
  | .returnedPrefix pc capacity => .returnedPrefix pc (normalize capacity)
  | .storageWords pc key count => .storageWords pc (normalize key) (normalize count)
  | .concat left right => .concat (value left) (value right)
  | .slice bytes offset size => .slice (value bytes) (normalize offset) (normalize size)
  | .select condition yes no => .select (normalize condition) (value yes) (value no)
  | .imageWrite previous start words bytes =>
      .imageWrite (value previous) (normalize start) words (value bytes)
  | .imageSlice previous start size => .imageSlice (value previous) (normalize start) (normalize size)
  | .empty => .empty

theorem value_eval (env : Environment) (input : Value) : (value input).eval env = input.eval env := by
  induction input <;> simp_all only [value,Value.eval,normalize_eval env.words]

/-- Preserve both spellings of known facts. Normalizing a producer without
    transporting its range would silently discard the very information needed
    to validate adjacent byte intervals and minimal right padding. -/
def facts (original : List Fact) : List Fact :=
  original ++ original.map (fun (expression,range) => (normalize expression,range))

theorem facts_sound (env : SSA.Ref → UInt256) (original : List Fact)
    (valid : FactsHold env original) : FactsHold env (facts original) := by
  intro expression range member actual computed
  rcases List.mem_append.mp member with old | fresh
  · exact valid expression range old actual computed
  · obtain ⟨⟨source,bound⟩,present,equal⟩ := List.mem_map.mp fresh
    simp only [Prod.mk.injEq] at equal
    rcases equal with ⟨rfl,rfl⟩
    rw [normalize_eval env source] at computed
    exact valid source bound present actual computed

end Decompiler.Reading.ByteCanonical.Scalars
