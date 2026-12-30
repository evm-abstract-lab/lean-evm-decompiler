import Decompiler.High.Simplify.Code

/-!
Removing two identical unsigned casts preserves the result even if the
source read fails. Only the translated expression changes. Its price list
and both physical operations stay at their respective sites.
-/
namespace Decompiler.High.Simplify.Narrow
open EvmLang EvmLang.High EvmSemantics EVM

def supported : Field → Bool
  | .address => true
  | .uint n => 0 < n && n ≤ 256
  | _ => false

private def once (f : Field) (v : Scalar) := oneValue "cast" [f] [v]

private def low (w : Nat) (x : UInt256) := UInt256.ofNat (x.toNat % 2^w)

private theorem low_twice (x : UInt256) (w : Nat) (hi : w ≤ 256) :
    low w (low w x) = low w x := by
  have small : x.toNat % 2^w < UInt256.size := by
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
      (Nat.pow_le_pow_right (by decide) hi)
  unfold low
  change UInt256.ofNat (((x.toNat % 2^w) % UInt256.size) % 2^w) = _
  rw [Nat.mod_eq_of_lt small, Nat.mod_mod]

private theorem address (v : Scalar) :
    once .address v = v.numeric.map (fun x => .uint (low 160 x)) := by
  have mask (x : UInt256) : addressWord x = low 160 x := by
    change UInt256.ofNat (x.toNat &&& (2^160-1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    rfl
  cases v <;> first | rfl | (rename_i x; change some (Scalar.uint (addressWord x)) = _; rw [mask]; rfl)

private theorem unsigned (v : Scalar) {w : Nat} (lo : 0 < w) (hi : w ≤ 256) :
    once (.uint w) v = v.numeric.map (fun x => .uint (low w x)) := by
  unfold once oneValue
  simp only [pureValues, valueEval]
  conv => lhs; arg 1; arg 1; whnf
  simp only [lo,hi,decide_true,Bool.and_self]
  cases v <;> rfl

private theorem same (v : Scalar) {f : Field} (valid : supported f) :
    (once f v).bind (once f) = once f v := by
  have repeatLow (w : Nat) (hi : w ≤ 256)
      (eq : ∀ a, once f a = a.numeric.map (fun x => .uint (low w x))) :
      (once f v).bind (once f) = once f v := by
    rw [eq]
    cases v.numeric with
    | none => rfl
    | some x =>
      change once f (.uint (low w x)) = some (.uint (low w x))
      rw [eq]
      change some (Scalar.uint (low w (low w x))) = _
      rw [low_twice x w hi]
  cases f <;> try contradiction
  case address => exact repeatLow 160 (by decide) address
  case uint w =>
    simp [supported] at valid
    exact repeatLow w valid.2 (fun x => unsigned x valid.1 valid.2)

theorem repeated {f : Field} (valid : supported f) (env : Locals) (e : Expr) :
    compute env (.apply "cast" [f] [.apply "cast" [f] [e]]) =
    compute env (.apply "cast" [f] [e]) := by
  have step (v : Expr) : compute env (.apply "cast" [f] [v]) = (compute env v).bind (once f) := by
    simp only [compute,readTerm,readTerms]
    cases readTerm none env v <;> rfl
  rw [step,step]
  cases compute env e with
  | none => rfl
  | some v => exact same v valid

end Decompiler.High.Simplify.Narrow
