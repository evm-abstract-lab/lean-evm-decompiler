import Decompiler.High.Outline.Payments

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

def remaining (v : Scalar) : Nat := (v.numeric.map UInt256.toNat).getD 0

theorem decreases {v w : Scalar} (test : oneValue "<" [] [v,.uint 32] = some (.boolean false))
    (step : oneValue "-" [] [v,.uint 32] = some w) : remaining w < remaining v := by
  cases v with
  | uint n | sint n =>
    change some (Scalar.boolean (decide (n.toNat < 32))) = some (.boolean false) at test
    have ge : 32 ≤ n.toNat := Nat.le_of_not_lt (of_decide_eq_false (Scalar.boolean.inj (Option.some.inj test)))
    change some (Scalar.uint (n - 32)) = some w at step
    cases step
    change (n - 32).toNat < n.toNat
    have sub : (n - 32).toNat = n.toNat - 32 :=
      Fin.sub_val_of_le (show (32 : UInt256).val ≤ n.val from ge)
    rw [sub]
    omega
  | _ => contradiction

end Decompiler.High.Outline.WordLoop
