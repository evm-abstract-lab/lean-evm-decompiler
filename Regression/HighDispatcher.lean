import Decompiler.High.Dispatcher
import EvmSemantics.Data.Hex

/-!
Regression checks for the actual guard recognizer and the terminating-arm
producer. Fixture recognition is a prefix result. The two real contracts
still require further continuation proofs before they can be published.
-/
namespace Regression.HighDispatcher
open Decompiler.High.Dispatcher DecompilerBase.Structured EvmSemantics EVM EvmLang.High

private def bytes (s : String) := Hex.hexToBytes s.trimAscii.toString

private def matchesPrefix (s : ByteArray) (free target : Nat) : Bool := Id.run do
  let some q := recognize s | return false
  return q.free.value.toNat == free && q.limit.toNat == 4 && q.dest.value.toNat == target &&
    q.fallthrough.toNat == 13 && (evidence? s).isNone

#guard matchesPrefix (bytes (include_str "../Tests/Fixtures/weth9.hex")) 96 175
#guard matchesPrefix (bytes (include_str "../Tests/Fixtures/router02.hex")) 128 399

-- Target 14 is inside PUSH1 data. Testing for a literal 0x5b byte alone
-- would spuriously admit this one. Truncated sites must fail as well.
#guard (recognize (bytes "60606040526004361061000e57605b00")).isNone
#guard (recognize (bytes "6060604052600436106100")).isNone

-- The fallthrough exits with STOP. Short input pays for JUMPDEST, two
-- PUSH0s and REVERT. Each arm is proven from its physical start PC.
private def simple := bytes "60606040526004361061000e57005b5f5ffd"

#guard (rows? simple).map (fun (yes,no) =>
    (yes.map (·.pc),yes.map (·.cost),no.map (·.pc),no.map (·.cost))) ==
    some ([14,15,16,17],[1,2,2,0],[13],[0])

private def published? (s : ByteArray) : Option Output :=
  (decompile produce s).toOption

#guard (published? simple).map (·.reading) ==
  some "if (evm.calldatasize() < 4) {\n    revert hex\"\"\n} else {\n    stop\n}"

-- Check placement in the actual published text. CALLDATASIZE pays its own
-- fee between the four initial checkpoints and the three on the right.
#guard (published? simple).map (·.text) ==
  some (header ++ "\n@gas(3, 3, 12, 3) if (evm.calldatasize() < @gas(3, 3, 10) 4) {" ++
    "\n    @gas(1, 2, 2, 0) revert hex\"\"\n} else {\n    @gas(0) stop\n}")

-- Valid destinations do not certify an unsupported opcode in either arm.
#guard (published? (bytes "60606040526004361061000e57005b35")).isNone
#guard (published? (bytes "60606040526004361061000e57355b00")).isNone

-- Different PUSH widths, threshold and nonempty returned bytes. The return
-- reads the low byte of the initial free pointer from the shared prologue.
private def readMemory := bytes "610180604052600836106012576001605ff35b600080fd"

-- The short arm now reads two bytes of the same initialized word. Both
-- results must survive in the reading without materializing the buffer.
private def readBoth := bytes "610180604052600836106012576001605ff35b6002605efd"

#guard (published? readBoth).map (·.reading) ==
  some "if (evm.calldatasize() < 8) {\n    revert hex\"0180\"\n} else {\n    return hex\"80\"\n}"

private def readBack (s : ByteArray) : Option Document := do
  let out ← published? s
  parseWhole out.text

private def run (d : Document) (size gas : Nat) : Report :=
  let env : ExecutionEnv :=
    { address := 0x1234, origin := 0x80, caller := 0x80, weiValue := 0
      calldata := ⟨Array.replicate size 0⟩, code := .empty, codeAddr := 0x1234, gasPrice := 0
      header := default, depth := 0, permitStateMutation := true, blobVersionedHashes := #[]
      fork := .Osaka }
  d.run ⟨env,AccountMap.empty,Substate.empty,gas⟩ 128

private def exits (s : ByteArray) (size gas : Nat) (kind : HaltKind) (left : Nat)
    (data : ByteArray := .empty) : Bool := Id.run do
  let some d := readBack s | return false
  let result := run d size gas
  let t := result.state.evm
  return result.status == .finished && t.halt == kind && t.gasAvailable == left && t.hReturn == data &&
    t.memory.size == 0 && t.activeWords == 0

-- Check the exact first unpaid checkpoint and the strict threshold.
#guard exits simple 4 17 (.Exception .OutOfGas) 11
#guard exits simple 4 38 (.Exception .OutOfGas) 9
#guard exits simple 4 39 .Success 0
#guard exits simple 3 39 (.Exception .OutOfGas) 0
#guard exits simple 3 43 (.Exception .OutOfGas) 1
#guard exits simple 3 44 .Reverted 0
#guard exits readMemory 7 47 .Reverted 1
#guard exits readMemory 8 47 .Returned 2 (bytes "80")
#guard exits readBoth 7 46 .Reverted 0 (bytes "0180")
#guard exits readBoth 8 46 .Returned 1 (bytes "80")

-- This applies to every program produced by this entry point. The theorem
-- quantifies over arbitrary worlds, input bytes and gas amounts.
example {s out} (ok : decompile produce s = .ok out) : FinalTextCorrect s out.text :=
  (produce_sound ok).1

end Regression.HighDispatcher
