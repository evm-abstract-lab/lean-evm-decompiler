import Decompiler.High.Selector
import EvmSemantics.Data.Hex

namespace Regression.HighSelector
open Decompiler Decompiler.High.Selector Decompiler.High.Dispatcher DecompilerBase.Formal EvmSemantics EVM

private def bytes (s : String) := Hex.hexToBytes s.trimAscii.toString
private def weth := bytes (include_str "../Tests/Fixtures/weth9.hex")
private def router := bytes (include_str "../Tests/Fixtures/router02.hex")

-- The selector is a 4-byte value. No external names or signatures are
-- inferred from it. Verify every physical comparison PC and taken target.
private def rows (s : ByteArray) : List (Nat × Nat × Nat) :=
  ((table? s).getD []).map fun c => (c.pc,c.selector,c.target)

#guard rows weth == [
  (54,0x06fdde03,185), (65,0x095ea7b3,327), (76,0x18160ddd,417),
  (87,0x23b872dd,458), (98,0x2e1a7d4d,579), (109,0x313ce567,614),
  (120,0x70a08231,661), (131,0x95d89b41,738), (142,0xa9059cbb,880),
  (153,0xd0e30db0,970), (164,0xdd62ed3e,980)]

-- Router02 begins with a shift and a comparison tree. The length guard
-- remains valid but it cannot be treated as a linear division table.
#guard (recognize router).isSome && (table? router).isNone
#guard (extract (bytes "abcd")).toNat == 0xabcd0000
#guard (extract (bytes "12345678ffffffffffffffff")).toNat == 0x12345678

-- Check the exact remaining setup against the reference steps, including
-- the short input, a hit with trailing calldata and the full-chain miss.
private def invocation (data : ByteArray) (gas : Nat) : Invocation :=
  let env : ExecutionEnv :=
    { address := 0x1234, origin := 0x80, caller := 0x80, weiValue := 0
      calldata := data, code := .empty, codeAddr := 0x1234, gasPrice := 0
      header := default, depth := 0, permitStateMutation := true, blobVersionedHashes := #[]
      fork := .Osaka }
  ⟨env,AccountMap.empty,Substate.empty,gas⟩

private def reaches (data : String) (pc gas : Nat) (stack : List UInt256) : Bool := Id.run do
  let some q := recognize weth | return false
  let some cs := table? weth | return false
  let i := invocation (bytes data) gas
  let next := successor q cs i
  let fees := costs q cs i
  let after := fees.foldl (fun t _ => Osaka.next t) (i.start weth)
  return next.pc.toNat == pc && next.stack == stack && fees.sum == gas &&
    after.isRunning && after.pc == next.pc && after.stack == next.stack &&
    after.memory == next.memory && after.activeWords == 3 && after.gasAvailable == 0

#guard reaches "06fdde" 175 39 []
#guard reaches "06fdde03abcd" 185 84 [0x06fdde03]
#guard reaches "095ea7b3" 327 106 [0x095ea7b3]
#guard reaches "dd62ed3e" 980 304 [0xdd62ed3e]
#guard reaches "ffffffff" 175 304 [0xffffffff]

-- One unit short for the first JUMPI leaves nine units at the fault.
private def failsAtFirstJump : Bool := Id.run do
  let some q := recognize weth | return false
  let some cs := table? weth | return false
  let i := invocation (bytes "06fdde03") 83
  let fees := costs q cs i
  let after := fees.foldl (fun t _ => Osaka.next t) (i.start weth)
  return after.halt == .Exception .OutOfGas && after.pc.toNat == 64 &&
    after.gasAvailable == 9 && residual fees i.gas == 9

#guard failsAtFirstJump

-- A repeated key resolves to the earliest comparison. Modifying the
-- divisor, mask, jump target or even the last row rejects the entire table.
private def write (s : ByteArray) (pos : Nat) (v : UInt8) := ByteArray.mk (s.data.set! pos v)
private def duplicate :=
  write (write (write (write weth 56 0x09) 57 0x5e) 58 0xa7) 59 0xb3
#guard ((table? duplicate).bind (route · (bytes "095ea7b3"))) == some 185
#guard (table? (write weth 17 2)).isNone
#guard (table? (write weth 50 0)).isNone
#guard (table? (write weth 63 186)).isNone
#guard (table? (write weth 174 0)).isNone

end Regression.HighSelector
