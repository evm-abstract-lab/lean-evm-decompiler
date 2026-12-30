import Decompiler.Expression
import Decompiler.Memory.Range

namespace Decompiler.Reading.ScalarViews

open EvmSemantics

/-- The old packed-bytes header chooses its length mask from bit zero.
    This definition deliberately accepts every word, including malformed
    short headers. It does not assume that the decoded length is below 32. -/
def packedLength (head : UInt256) : UInt256 :=
  if (UInt256.land head 1).toNat == 0 then UInt256.div (UInt256.land head 255) 2
  else UInt256.div head 2

private def ordered (op : UInt8) (swap : Bool) (a b : Expr) : Expr :=
  if swap then .binary op b a else .binary op a b

/-- Match the actual arithmetic, allowing only commutations of AND and MUL.
    No selector, storage slot, program counter, or contract name is involved. -/
def lengthForm (head : Expr) (outer mul flag : Bool) : Expr :=
  .binary 4 (ordered 0x16 outer
    (.binary 3 (ordered 2 mul (.lit 256)
      (.unary 0x15 (ordered 0x16 flag (.lit 1) head))) (.lit 1)) head) (.lit 2)

def lengthForms (head : Expr) : List Expr :=
  [false,true].flatMap fun outer => [false,true].flatMap fun mul =>
    [false,true].map fun flag => lengthForm head outer mul flag

def packedLength? : Expr → Option Expr
  | e@(.binary 4 (.binary 0x16 a b) (.lit _)) =>
    [a,b].find? fun head => (lengthForms head).contains e
  | _ => none

private theorem land_comm (a b : UInt256) : UInt256.land a b = UInt256.land b a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat &&& b.toNat)%UInt256.size = (b.toNat &&& a.toNat)%UInt256.size
  rw [Nat.and_comm]

private theorem mul_comm (a b : UInt256) : UInt256.mul a b = UInt256.mul b a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat*b.toNat)%UInt256.size = (b.toNat*a.toNat)%UInt256.size
  rw [Nat.mul_comm]

private theorem land_all (a : UInt256) : UInt256.land a (UInt256.ofNat (UInt256.size-1)) = a := by
  have bitwise : a.toNat &&& (UInt256.size-1) = a.toNat :=
    MemoryRange.Range.and_lowMask (Nat.le_sub_one_of_lt a.val.isLt) (by decide)
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat &&& ((UInt256.size-1)%UInt256.size))%UInt256.size = a.toNat
  rw [Nat.mod_eq_of_lt (by decide : UInt256.size-1 < UInt256.size),bitwise]
  exact Nat.mod_eq_of_lt a.val.isLt

/-- Replacing the mask trick by a conditional is exact for all 256-bit words,
    not only initialized Solidity storage. The all-ones long mask comes from
    modular SUB(0,1), so ordinary natural subtraction would be incorrect. -/
theorem packedLength_arithmetic (head : UInt256) :
    UInt256.div (UInt256.land
      (UInt256.sub (UInt256.mul 256 (UInt256.isZero (UInt256.land 1 head))) 1) head) 2 =
      packedLength head := by
  rw [land_comm 1 head]
  unfold UInt256.isZero packedLength
  by_cases short : (UInt256.land head 1).toNat = 0
  · simp only [short,ite_eq_left,beq_self_eq_true]
    change UInt256.div (UInt256.land 255 head) 2 = UInt256.div (UInt256.land head 255) 2
    rw [land_comm]
  · simp only [short,beq_iff_eq,ite_false]
    change UInt256.div (UInt256.land (UInt256.ofNat (UInt256.size-1)) head) 2 = UInt256.div head 2
    rw [land_comm,land_all]

theorem lengthForm_eval (env : SSA.Ref → UInt256) (head : Expr) (outer mul flag : Bool) :
    (lengthForm head outer mul flag).eval env = (head.eval env).map packedLength := by
  cases evaluated : head.eval env with
  | none => cases outer <;> cases mul <;> cases flag <;>
      simp [lengthForm,ordered,Expr.eval,Word.binary,Word.unary,evaluated]
  | some value =>
    cases outer <;> cases mul <;> cases flag <;>
      simp [lengthForm,ordered,Expr.eval,Word.binary,Word.unary,evaluated]
    all_goals try rw [land_comm value 1]
    all_goals try rw [mul_comm (UInt256.isZero _)]
    all_goals try rw [land_comm value (UInt256.sub _ _)]
    all_goals exact packedLength_arithmetic value

private theorem lengthForms_eval (env : SSA.Ref → UInt256) (head value : Expr)
    (member : value ∈ lengthForms head) :
    value.eval env = (head.eval env).map packedLength := by
  simp only [lengthForms,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h | h | h | h | h | h | h | h <;> subst value <;>
    exact lengthForm_eval env head _ _ _

/-- The actual matcher admits only an expression whose evaluation is exactly
    the displayed conditional. Equality of the syntax includes the identity
    of each sampled producer, so similar-looking reads are not conflated. -/
theorem packedLength?_sound (env : SSA.Ref → UInt256) (value head : Expr)
    (found : packedLength? value = some head) :
    value.eval env = (head.eval env).map packedLength := by
  fun_cases packedLength? value
  · simp only [packedLength?] at found
    have selected := List.find?_some found
    exact lengthForms_eval env head _ (by simpa using selected)
  · simp only [packedLength?] at found
    contradiction

end Decompiler.Reading.ScalarViews
