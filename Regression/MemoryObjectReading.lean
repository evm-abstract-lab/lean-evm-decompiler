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

/-- Exercise the template recognizer, SSA bindings and the reference EVM on
    the complete dispatcher, including the post-copy bytes outside the array. -/
def routerBuffers (p : Program) (plan : MemoryPresentation.Plan) : IO Unit := do
  for site in [911,15403,15784,17090,17882,19199] do
    let some b := plan.outputBuffers.consumers[site]? | throw (IO.userError s!"missing output loop at {site}")
    for wr in b.writes do check (plan.outputBuffers.writes[wr]? == some site) s!"untracked output write at {wr}"
  check ([15268,16955].all plan.dynamicABI.packets.contains && [17752,19045].all plan.dynamicABI.heads.contains)
    "dynamic ABI constructor lost its source field order"
  check ([15470,15500,17157,17187].all plan.joinedBytes.words.contains) "return-object join lost its sentinel arm"
  let data := [1,64,2,1,1].foldl (fun a n => a ++ IR.be32 (UInt256.ofNat n)) (Hex.hexToBytes "d06ca61f")
  let env : ExecutionEnv := {
    address := 0x1234, origin := 128, caller := 128, weiValue := 0, calldata := data,
    code := .empty, codeAddr := 0x1234, gasPrice := 0, header := default, depth := 0,
    permitStateMutation := true, blobVersionedHashes := #[], fork := .Osaka }
  let rows := Std.HashMap.ofList (p.sourceSSA.toList.map fun row => (row.pc,row))
  let owners := Std.HashSet.ofList (plan.copyObjects.objects.toList.map fun (_,o) => o.owner)
  let vars ← IO.mkRef ({} : Std.HashMap SSA.Ref UInt256)
  let previous ← IO.mkRef (none : Option SSA.Ref)
  let starts ← IO.mkRef ({} : Std.HashMap Nat ByteArray)
  let pending ← IO.mkRef (none : Option ByteArray)
  let seen ← IO.mkRef (0 : Nat)
  let _ ← Regression.MemorySSA.execute p ⟨env,default,Substate.empty,2000000⟩ 4096 fun a => do
    if !a.shell.running || !a.callers.isEmpty then return
    let st := a.observe
    let pc := st.pc.toNat
    if let some expected ← pending.get then
      check (st.memory == expected) s!"wrong post-copy memory at {pc}"
      pending.set none
      seen.modify (·+1)
    if let some r ← previous.get then
      if let some w := st.stack.head? then vars.modify (·.insert r w)
    previous.set ((rows[pc]?).bind (·.output))
    if owners.contains pc then
      for (v,d) in st.stack.zipIdx do vars.modify (·.insert (.entry pc d) v)
    let some (obj,role) := plan.copyObjects.roleAt pc | return
    if role == .cursor then starts.modify (·.insert obj.copy st.memory)
    if role == .tail then
      let some m := (← starts.get)[obj.copy]? | throw (IO.userError "missing preallocation image")
      let words ← vars.get
      check ([obj.base,obj.count,obj.offset].all words.contains) s!"missing original copy operand at {pc}"
      let model := obj.apply (words.getD · 0) data (.ofBytes m)
      check (model.count == 2 && model.data.toBytes == IR.be32 1 ++ IR.be32 1) s!"wrong decoded path at {pc}"
      pending.set (some model.after.toBytes)
  check ((← seen.get) == 1) "dispatcher did not execute the expected calldata array constructor"

/-- The two branches admit multiple concrete buffer bases. Check the exact
    source REVERT PCs against the reference EVM on separate real executions. -/
def router (program : Program) (view : Projection.View) : IO Unit := do
  let display := view.memoryDisplay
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

  -- Both ABI entry points reach the same error string through distinct
  -- source stores. Compare the selected layout with the actual REVERT
  -- operands and with the externally visible bytes after execution.
  for (selector,pc) in [("d06ca61f",16338),("1f00ca74",18042)] do
    let data := [1,64,1,1].foldl (fun bs n => bs ++ IR.be32 (UInt256.ofNat n)) (Hex.hexToBytes selector)
    let some value := display.content.consumers[pc]? | throw (IO.userError s!"missing byte operand at {pc}")
    let some folded := Reading.ConstantBytes.materialize? (Projection.byteLayout view pc value) |
      throw (IO.userError s!"final layout did not fold at {pc}")
    check (folded.val.size == 100 && ConstantWindow.errorString? folded.val == some "UniswapV2Library: INVALID_PATH")
      s!"incorrect ABI error at {pc}"
    let hit ← IO.mkRef false
    let input : Invocation := ⟨{environment with calldata := data},default,Substate.empty,1000000⟩
    let final ← Regression.MemorySSA.execute program input 4096 fun a => do
      let st := a.observe
      if !st.isRunning || !a.callers.isEmpty || st.pc.toNat != pc then return
      let at_ :: n :: _ := st.stack | throw (IO.userError s!"missing REVERT operands at {pc}")
      check (MachineState.readPadded st.memory at_.toNat n.toNat == folded.val) s!"source window disagrees at {pc}"
      hit.set true
    check ((← hit.get) && final.observe.halt == .Reverted && final.observe.hReturn == folded.val)
      s!"wrong final revert for selector {selector} at {pc}"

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
