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

/-- Normalize a name or the two direct operands of a fieldless binary application.
    Neither alias chains nor operand subtrees are traversed. -/
def normalize (q : Table) (e : EvmLang.High.Expr) : EvmLang.High.Expr :=
  match e with
  | .apply op [] [a,b] => .apply op [] [aliasOperand q a,aliasOperand q b]
  | _ => aliasOperand q e

theorem normalize_ok {q : Table} {m : ByteArray} {env : Locals}
    (pre : available q m env) (e : EvmLang.High.Expr) :
    compute env (normalize q e) = compute env e := by
  unfold normalize
  split
  · simp only [compute,readTerm,readTerms,aliasOperand_ok pre]
  · exact aliasOperand_ok pre _

theorem normalize_var_head (q : Table) (n k : Nat) :
    normalize ((n,.var k)::q) (.var n) = .var k := by
  simp [normalize,aliasOperand,List.lookup]

theorem normalize_mapping_head (q : Table) (n k : Nat) (root : EvmLang.High.Expr) :
    normalize ((n,.var k)::q) (.apply "slot.mapping" [] [root,.var n]) =
      .apply "slot.mapping" [] [aliasOperand ((n,.var k)::q) root,.var k] := by
  simp [normalize,aliasOperand,List.lookup]

end Decompiler.High.Track.Common
