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

/-- A projection is checked at the original first load and terminal REVERT,
    with the concrete execution's original memory, cursor and byte length. -/
def checkFrame (program : Program) (frame : ErrorFrame.Frame) (input : Invocation) : IO ByteArray := do
  let before ← IO.mkRef (none : Option ByteArray)
  let returned ← IO.mkRef (none : Option ByteArray)
  let _ ← Regression.MemorySSA.execute program input 4096 fun a => do
    let state := a.observe
    if !state.isRunning || state.callStack.length != 0 then return
    if state.pc.toNat == frame.firstPC then before.set (some state.memory)
    if state.pc.toNat == frame.halt then
      let some previous ← before.get | throw (IO.userError "entry cursor was not sampled")
      let addr := (state.stack[0]?.getD 0).toNat
      let size := (state.stack[1]?.getD 0).toNat
      check (size ≤ 1024) "test REVERT unexpectedly large"
      let expected := MachineState.readPadded state.memory addr size
      let value := frame.value previous
      check (value.size == size && value.toBytes == expected) s!"wrong projected bytes at PC {frame.halt}"
      returned.set (some expected)
  let some result ← returned.get | throw (IO.userError s!"test did not reach PC {frame.halt}")
  return result

def routerIdentical (p : Program) (display : MemoryPresentation.Plan) : IO Unit := do
  let some f := display.errorFrames.toList.find? (fun (_,f) => f.halt == 20006) | throw (IO.userError "missing shared Router error frame")
  let weth : UInt256 := 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2
  let calldata := ([weth,1,0,0,128,UInt256.ofNat (UInt256.size-1)] : List UInt256).foldl
    (fun bytes w => bytes ++ IR.be32 w) (Hex.hexToBytes "02751cec")
  let environment : ExecutionEnv := {
    address := 0x1234, origin := 128, caller := 128, weiValue := 0
    calldata, code := .empty, codeAddr := 0x1234, gasPrice := 0, header := default, depth := 0
    permitStateMutation := true, blobVersionedHashes := #[], fork := .Osaka }
  let result ← checkFrame p f.2 ⟨environment,default,Substate.empty,1000000⟩
  check (result.size == 132 && ConstantWindow.errorString? result == some "UniswapV2Library: IDENTICAL_ADDRESSES")
    "removeLiquidityETH with token=WETH returned different bytes"

end Regression.MemoryObjectReading
