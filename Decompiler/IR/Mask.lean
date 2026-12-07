import Decompiler.Expression

namespace Decompiler.Expr
open EvmSemantics

private theorem land_comm (m a : UInt256) : UInt256.land a m = UInt256.land m a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.val &&& m.val).val = (m.val &&& a.val).val
  simp [Nat.and_comm]

theorem land_idempotent (m a : UInt256) : UInt256.land m (UInt256.land m a) = UInt256.land m a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (m.val &&& (m.val &&& a.val)).val = (m.val &&& a.val).val
  simp [← Nat.and_assoc]

private def maskedArg : Expr → Option (UInt256 × Expr)
  | .binary 0x16 (.lit m) a | .binary 0x16 a (.lit m) => some (m,a)
  | _ => none

private theorem maskedArg_eval {e a : Expr} {m} (h : maskedArg e = some (m,a)) (env : SSA.Ref → UInt256) :
    e.eval env = (a.eval env).map (UInt256.land m) := by
  unfold maskedArg at h
  split at h <;> cases h <;> cases val : a.eval env <;> simp [eval,Word.binary,val,land_comm m]

private def boundMask (facts : SSA.Ref → Option UInt256) : Expr → Option UInt256
  | .ref r => facts r
  | e => (maskedArg e).map Prod.fst

private theorem bounded (env : SSA.Ref → UInt256) (facts : SSA.Ref → Option UInt256)
    (ok : ∀ r m, facts r = some m → UInt256.land m (env r) = env r) {e : Expr} {m v}
    (bound : boundMask facts e = some m) (value : e.eval env = some v) : UInt256.land m v = v := by
  unfold boundMask at bound
  split at bound
  · cases value; exact ok _ _ bound
  · obtain ⟨⟨k,a⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp bound
    rw [maskedArg_eval hit env] at value
    obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp value
    exact land_idempotent _ _

private def copyMask (facts : SSA.Ref → Option UInt256) (e : Expr) : Expr :=
  match maskedArg e with
  | some (m,a) => if boundMask facts a == some m then a else e
  | none => e

private theorem copyMask_sound (env : SSA.Ref → UInt256) (facts : SSA.Ref → Option UInt256)
    (ok : ∀ r m, facts r = some m → UInt256.land m (env r) = env r) (e : Expr) :
    (copyMask facts e).eval env = e.eval env := by
  unfold copyMask
  split <;> try rfl
  rename_i m a hit
  split <;> try rfl
  rename_i h
  rw [maskedArg_eval hit env]
  cases v : a.eval env with
  | none => rfl
  | some x => simp [bounded env facts ok (beq_iff_eq.mp h) v]

def propagateMasks (facts : SSA.Ref → Option UInt256) : Expr → Expr
  | .binary op a b => copyMask facts (.binary op (propagateMasks facts a) (propagateMasks facts b))
  | .unary op a => .unary op (propagateMasks facts a)
  | .ternary op a b c => .ternary op (propagateMasks facts a) (propagateMasks facts b) (propagateMasks facts c)
  | .sampledUnary site op a => .sampledUnary site op (propagateMasks facts a)
  | e => e

theorem propagateMasks_sound (env : SSA.Ref → UInt256) (facts : SSA.Ref → Option UInt256)
    (ok : ∀ r m, facts r = some m → UInt256.land m (env r) = env r) (e : Expr) :
    (propagateMasks facts e).eval env = e.eval env := by
  induction e <;> simp_all [propagateMasks,copyMask_sound env facts ok,eval]

end Decompiler.Expr
