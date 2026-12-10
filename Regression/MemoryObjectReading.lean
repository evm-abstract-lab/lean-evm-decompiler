import Decompiler
import Regression.ByteContent

namespace Regression.MemoryObjectReading

open Decompiler EvmSemantics EVM MemoryBytes MemoryPresentation

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- Closed source graph, actual numeric windows and actual byte lowering.
    These fixtures test the adapter, including refusal at an unknown overwrite. -/
def boundaries : IO Unit := do
  for (source,expected) in [
      ("60ab5f5360045ff3",some "ab000000"),
      ("63deadbeef60e01b5f5260aa60015360045ff3",some "deaabeef"),
      ("63deadbeef60e01b5f525f355f5360045ff3",none),
      ("63deadbeef60e01b5f525f3560205260045ff3",some "deadbeef")] do
    let code := Hex.hexToBytes source
    let (some ranges,_) := MemoryRangeFlow.analyze (IR.Body.ofBytes code) | throw (IO.userError "missing range plan")
    let some graph := ResidualControl.build ranges | throw (IO.userError "missing checked memory edges")
    let pc := code.size-1
    let found := (ConstantWindow.analyze ranges graph (some (({} : Std.HashSet Nat).insert pc)))[pc]?
    check (found.map Hex.bytesToHex == expected) s!"constant window at {pc} in {source}: {repr (found.map Hex.bytesToHex)}"

/-- The two branches admit multiple concrete buffer bases. Check the exact
    source REVERT PCs against the reference EVM on separate real executions. -/
def router (program : Program) (display : MemoryPresentation.Plan) : IO Unit := do
  let environment : ExecutionEnv := {
    address := 0x1234, origin := 0x80, caller := 0x80, weiValue := 0,
    calldata := .empty, code := .empty, codeAddr := 0x1234, gasPrice := 0,
    header := default, depth := 0, permitStateMutation := true, blobVersionedHashes := #[], fork := .Osaka }
  for (pc,args,message) in [
      (19736,[0,100,100],"UniswapV2Library: INSUFFICIENT_AMOUNT"),
      (19837,[1,0,100],"UniswapV2Library: INSUFFICIENT_LIQUIDITY")] do
    let some bytes := display.constantWindows[pc]? | throw (IO.userError s!"missing byte window at {pc}")
    check (ConstantWindow.errorString? bytes == some message) s!"wrong error at {pc}"
    check ((ConstantWindow.errorString? (bytes.set! (bytes.size-1) 0xff)).isNone) "noncanonical error padding accepted"
    let some value := display.content.consumers[pc]? | throw (IO.userError s!"missing published consumer at {pc}")
    let calldata := args.foldl (fun data n => data ++ IR.be32 (UInt256.ofNat n)) (Hex.hexToBytes "ad615dec")
    let input : Invocation := ⟨{environment with calldata},default,Substate.empty,1000000⟩
    let checked ← Regression.ByteContent.inspect program {consumers := ({} : Std.HashMap Nat Value).insert pc value} input
      (fun site _ _ actual => check (site == pc && actual == bytes) s!"incorrect recovered source bytes at {site}")
    check (checked == 1) s!"did not reach the expected physical REVERT at {pc}"

end Regression.MemoryObjectReading
