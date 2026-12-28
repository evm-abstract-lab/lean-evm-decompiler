import Decompiler.High.Track.Common

namespace Decompiler.High.Track.Common
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

/-- Follow only the newest binding of a variable, and only if it is a variable. -/
def aliasOperand (q : Table) (e : EvmLang.High.Expr) : EvmLang.High.Expr :=
  match e with
  | .var n =>
    match q.lookup n with
    | some (.var k) => .var k
    | _ => e
  | _ => e

private theorem aliasOperand_ok {q : Table} {m : ByteArray} {env : Locals}
    (pre : available q m env) (e : EvmLang.High.Expr) :
    readTerm none env (aliasOperand q e) = readTerm none env e := by
  unfold aliasOperand
  split
  · rename_i n
    split
    · rename_i k found
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
      exact (pre n (.var k) (by rw [eq]; simp)).2.symm
    · rfl
  · rfl

/-- Compare strides in a common order without changing the original
    syntax. Both signed and unsigned words produce a uint. An invalid
    pair remains stuck in either order. -/
private theorem swappedProduct (x y : Scalar) :
    oneValue "*" [] [x,y] = oneValue "*" [] [y,x] := by
  have same (a b : UInt256) :
      some (Scalar.uint (.ofNat (a.toNat * b.toNat))) =
        some (Scalar.uint (.ofNat (b.toNat * a.toNat))) := by rw [Nat.mul_comm]
  cases x <;> cases y <;> first | rfl | exact same _ _

private def literalSecond : EvmLang.High.Expr → EvmLang.High.Expr → Bool
  | .var _,.literal _ => true
  | _,_ => false

/-- Normalize a name or the two direct operands of a fieldless binary application.
    Neither alias chains nor operand subtrees are traversed. -/
def normalize (q : Table) (e : EvmLang.High.Expr) : EvmLang.High.Expr :=
  match e with
  | .apply op [] [a,b] =>
    let x := aliasOperand q a
    let y := aliasOperand q b
    if op == "*" && literalSecond x y then .apply "*" [] [y,x]
    else .apply op [] [x,y]
  | _ => aliasOperand q e

theorem normalize_ok {q : Table} {m : ByteArray} {env : Locals}
    (pre : available q m env) (e : EvmLang.High.Expr) :
    compute env (normalize q e) = compute env e := by
  unfold normalize
  split
  · rename_i op a b
    dsimp only
    split
    · rename_i swap
      have eq := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp swap).1
      subst op
      simp only [compute,readTerm,readTerms,aliasOperand_ok pre]
      cases readTerm none env a <;> cases readTerm none env b <;>
        first | rfl | exact swappedProduct _ _
    · simp only [compute,readTerm,readTerms,aliasOperand_ok pre]
  · exact aliasOperand_ok pre _

theorem normalize_stride (q : Table) (n : Nat) (k : UInt256) :
    normalize q (.apply "*" [] [.literal (.uint k),.var n]) =
      normalize q (.apply "*" [] [.var n,.literal (.uint k)]) := by
  have named : ∃ i, aliasOperand q (.var n) = .var i := by
    unfold aliasOperand
    split <;> split <;> exact ⟨_,rfl⟩
  obtain ⟨i,eq⟩ := named
  simp only [normalize,eq]
  rfl

theorem normalize_var_head (q : Table) (n k : Nat) :
    normalize ((n,.var k)::q) (.var n) = .var k := by
  simp [normalize,aliasOperand,List.lookup]

theorem normalize_mapping_head (q : Table) (n k : Nat) (root : EvmLang.High.Expr) :
    normalize ((n,.var k)::q) (.apply "slot.mapping" [] [root,.var n]) =
      .apply "slot.mapping" [] [aliasOperand ((n,.var k)::q) root,.var k] := by
  simp [normalize,aliasOperand,List.lookup]

end Decompiler.High.Track.Common
