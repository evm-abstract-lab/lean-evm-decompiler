import Decompiler.Simplify

namespace Regression.ScalarCancellation

open Decompiler EvmSemantics

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def unsupported : Expr := .unary 0xfe (.lit 1)

def run : IO Unit := do
  let retained := Expr.lit 32
  let atoms : List Expr := [.ref (.word 207),.lit 7,.sampledHash 99,
    .sampledUnary 100 0x54 unsupported]
  for canceled in atoms do
    for left in [false,true] do
      let sum := if left then Expr.binary 1 canceled retained else .binary 1 retained canceled
      let rewritten := (Expr.reduceBinary 3 sum canceled).val
      check (rewritten == retained) "modular addition/subtraction did not cancel a total atomic operand"
      -- These valuations exercise both ordinary addition and wrapping near
      -- 2^256. A sampled unary is read from its checkpoint, even though the
      -- decorative operand below would not itself be a supported evaluation.
      for n in [0,1,32,UInt256.size-32,UInt256.size-1] do
        let env := fun (_ : SSA.Ref) => UInt256.ofNat n
        check ((Expr.binary 3 sum canceled).eval env == some 32 && rewritten.eval env == some 32)
          "modular cancellation changed a wrapped word result"
  -- Equal unsupported operands must remain strict: canceling them would turn
  -- a failing expression into a successful literal result.
  for sum in [Expr.binary 1 retained unsupported,Expr.binary 1 unsupported retained] do
    let rewritten := (Expr.reduceBinary 3 sum unsupported).val
    check (rewritten == .binary 3 sum unsupported && rewritten.eval (fun _ => 0) == none)
      "cancellation erased failure of an unsupported repeated operand"
  -- The retained operand may fail. Its failure survives either legal atomic
  -- cancellation, so successful evaluation of the whole sum is not required.
  let atom := Expr.ref (.word 207)
  for sum in [Expr.binary 1 unsupported atom,Expr.binary 1 atom unsupported] do
    let rewritten := (Expr.reduceBinary 3 sum atom).val
    check (rewritten == unsupported && rewritten.eval (fun _ => 0) == none)
      "cancellation lost failure of the retained operand"
  let other := Expr.ref (.word 208)
  let unmatched := Expr.binary 1 retained atom
  check ((Expr.reduceBinary 3 unmatched other).val == .binary 3 unmatched other)
    "different source samples were incorrectly canceled"

end Regression.ScalarCancellation
