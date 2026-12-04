import Decompiler

open Decompiler EvmSemantics EvmSemantics.EVM

/-- info: 'Decompiler.decompile_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.decompile_sound

/-- info: 'Decompiler.Machine.step_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Machine.step_eq_reference

/-- The empty prefix already witnesses a behavior. A pass that corrupts the DSL
    so that preparation fails cannot supply the proof required by the pipeline. -/
example (ir : Program) (code : ByteArray) (s : State) (fork : s.executionEnv.fork = .Osaka)
    (invalid : prepare ir = none) : ¬SoundFor fullTrace code ir := by
  intro sound
  have path : Behaves code s fullTrace [installCode code s] := ⟨fork, [], .nil _, rfl⟩
  obtain ⟨m, hm, _⟩ := sound s _ path
  simp [invalid] at hm

private def bytes := Hex.hexToBytes

private def wordBytes (value : UInt8) : ByteArray :=
  ⟨(List.replicate 31 0 ++ [value]).toArray⟩

private def initial (code : ByteArray) (value : Nat := 0) (arg : UInt8 := 0)
    (gas : Nat := 100000) : State :=
  let env : ExecutionEnv :=
    { address := 0x1234, origin := 0x80, caller := 0x80, weiValue := UInt256.ofNat value
      calldata := wordBytes arg, code, codeAddr := 0x1234, gasPrice := ⟨0⟩
      header := default, depth := 0, permitStateMutation := true, blobVersionedHashes := #[]
      fork := .Osaka }
  { toMachineState :=
      { gasAvailable := gas, activeWords := ⟨0⟩
        memory := .empty, returnData := .empty, hReturn := .empty }
    accountMap := AccountMap.empty, substate := Substate.empty, executionEnv := env
    pc := ⟨0⟩, stack := [], execLength := 0, halt := .Running }

private def assertThat (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)

private def machineFor (code : ByteArray) : IO (Program × Machine) := do
  let p := decompile fullTrace code
  let some m := prepare p | throw (IO.userError "generated an invalid program")
  assertThat "physical runtime changed on lowering" (m.runtime == code)
  return (p, m)

private def execute (step : State → State) (s : State) (fuel : Nat := 256) : IO (List State) :=
  if s.isDone then pure [s] else match fuel with
    | 0 => throw (IO.userError s!"fixture exceeded its step budget at PC {s.pc.toNat}")
    | n+1 => return s :: (← execute step (step s) n)

private def sameAtStep (s t : State) : Bool :=
  s.pc == t.pc && s.stack == t.stack && s.halt == t.halt && s.gasAvailable == t.gasAvailable &&
  s.memory == t.memory && s.returnData == t.returnData && s.hReturn == t.hReturn &&
  s.callStack.length == t.callStack.length

private def expectRun (name : String) (m : Machine) (s : State) (halt : HaltKind)
    (data : ByteArray := .empty) : IO (List State) := do
  let reference ← execute Osaka.next s
  let path ← execute m.step s
  assertThat (name ++ " source and DSL paths differ") (List.isEqv reference path sameAtStep)
  let some last := path.getLast? | throw (IO.userError (name ++ " empty path"))
  assertThat (name ++ " unexpected outcome: " ++ reprStr last.halt) (last.halt == halt)
  assertThat (name ++ " wrong returned bytes: " ++ Hex.bytesToHex last.hReturn) (last.hReturn == data)
  return path

private def hasGuard (p : Program) := p.any fun s => match s.form with
  | .require_ .. => true | _ => false

private def hasDiamond (p : Program) := p.any fun s => match s.form with
  | .ifElse .. => true | _ => false

private def testBranches : IO Unit := do
  let guardCode := bytes "5f35600d5760425f5360015ffd5b00"
  let (p, m) ← machineFor guardCode
  assertThat "literal guard missing" (hasGuard p && (render p).contains "require(v1 != 0, failure_data = 0x42)")
  let _ ← expectRun "literal failure" m (initial guardCode) .Reverted (bytes "42")
  let _ ← expectRun "literal success" m (initial guardCode (arg := 1)) .Success
  let _ ← expectRun "guard still charges gas" m (initial guardCode (gas := 1)) (.Exception .OutOfGas)
  let gasGuard := initial guardCode (gas := 25)
  let failed ← expectRun "OOG during failure payload" m gasGuard (.Exception .OutOfGas)
  assertThat "gas fixture never entered the failure arm" (failed.any fun s => s.pc.toNat == 8)
  let emptyGuard := bytes "34156008575f5ffd5b00"
  let (p, m) ← machineFor emptyGuard
  assertThat "inverted guard" ((render p).contains "require(v0 == 0, failure_data = empty)")
  let _ ← expectRun "no CALLVALUE" m (initial emptyGuard) .Success
  let _ ← expectRun "with CALLVALUE" m (initial emptyGuard 1) .Reverted
  let diamond := bytes "346009576001600c565b60025b5f5260205ff3"
  let (p, m) ← machineFor diamond
  assertThat "missing diamond" (hasDiamond p && (render p).contains "} else {")
  let _ ← expectRun "else returns 1" m (initial diamond) .Returned (wordBytes 1)
  let _ ← expectRun "then returns 2" m (initial diamond 1) .Returned (wordBytes 2)
  let extraEntry := bytes "346009576001600c565b60025b5f5260205ff3600956"
  assertThat "hid a separately targeted arm" (!(hasDiamond (decompile fullTrace extraEntry)))
  let bad := bytes "34156007575f5ffd5b00"
  let (p, m) ← machineFor bad
  assertThat "wrong guard address accepted" (!(hasGuard p))
  let _ ← expectRun "wrong guard target faults" m (initial bad) (.Exception .BadJumpDestination)
  pure ()

private def testLoopAndTransfers : IO Unit := do
  let loop := bytes "60035b8015600f57600190036002565b5000"
  let (p, m) ← machineFor loop
  assertThat "loop missing" ((render p).contains "for (; in@2[0] != 0; )")
  let path ← expectRun "loop" m (initial loop) .Success
  let values := (path.filter fun s => s.pc.toNat == 2).filterMap fun s => s.stack.head?.map UInt256.toNat
  assertThat "loop failed to rebind the header stack" (values == [3, 2, 1, 0])
  let raw := bytes "5f35565b005b5f5ffd"
  let (p, m) ← machineFor raw
  assertThat "dynamic operand omitted" ((render p).contains "@2 JUMP v1")
  let _ ← expectRun "unlisted destination reaches STOP" m (initial raw (arg := 3)) .Success
  let _ ← expectRun "unlisted destination reaches REVERT" m (initial raw (arg := 5)) .Reverted
  let _ ← expectRun "bad operand" m (initial raw (arg := 4)) (.Exception .BadJumpDestination)
  let conditional := bytes "345f5700"
  let (_, m) ← machineFor conditional
  let _ ← expectRun "untaken invalid destination" m (initial conditional) .Success
  let _ ← expectRun "taken invalid destination" m (initial conditional 1) (.Exception .BadJumpDestination)
  let merge := bytes "5f35600a57600f600d565b60115b565b005b00"
  let (_, m) ← machineFor merge
  assertThat "joint CFG/SSA missed incoming values" (m.table.getD 14 [] == [15, 17])
  for (arg, pc) in [(0, 15), (1, 17)] do
    let path ← expectRun "merged stack argument" m (initial merge (arg := arg)) .Success
    assertThat "transfer chose a different label" (path.any fun s => s.pc.toNat == pc)
  let misleading := {m with table := m.table.insert 14 [99]}
  let _ ← expectRun "bad hint cannot hide a real destination" misleading (initial merge (arg := 1)) .Success
  assertThat "selector changed an unlisted operand" (Control.select [15,17] 23 == .residual 23)

private def testSSAAndEffects : IO Unit := do
  let code := bytes "5f5f5f5f5f601160fff1805f5560015500"
  let (p, m) ← machineFor code
  let lines := p.flatMap fun s => s.bindings.toList
  let calls := lines.filter fun line => line.instruction.opcode == 0xf1
  let stores := lines.filter fun line => line.instruction.opcode == 0x55
  assertThat "CALL result was not shared by both stores"
    (calls.map (·.pc) == [9] && stores.map (·.inputs[1]?) == [some (.word 9), some (.word 9)])
  let path ← expectRun "CALL and stores" m (initial code) .Success
  assertThat "CALL executed multiple times" ((path.countP fun s => s.pc.toNat == 9 && s.isRunning) == 1)
  let corrupt := p.map fun s => {s with bindings := s.bindings.map fun l =>
    if l.instruction.opcode == 0x55 then {l with inputs := [.entry 0 999]} else l}
  assertThat "forged SSA store operands accepted" (prepare corrupt).isNone
  let effects := bytes "60075f5560095f555f5ffd"
  let (_, m) ← machineFor effects
  let path ← expectRun "two writes before REVERT" m (initial effects) .Reverted
  let writes := (path.filter fun s => s.isRunning && s.decodedOp == some .SSTORE).filterMap fun s =>
    s.stack[1]?.map UInt256.toNat
  assertThat "lost the order of intermediate writes" (writes == [7, 9])

private def testChildRollback : IO Unit := do
  let caller := bytes "5f5f5f5f5f61432161fffff100"
  let child : AccountAddress := 0x4321
  let childCode := bytes "60075f5560095f5560425f5360015ffd"
  let acct := {Account.empty with code := childCode}
  let s := {initial caller with accountMap := AccountMap.empty.set child acct}
  let (_, m) ← machineFor caller
  let path ← expectRun "caller resumes after nested REVERT" m s .Success
  let slot (t : State) := ((t.accountMap.get child).storage.get ⟨0⟩).toNat
  let provisional := (path.filter fun t => !t.callStack.isEmpty).map slot
  assertThat "lost provisional state in child" (provisional.contains 7 && provisional.contains 9)
  let some last := path.getLast? | throw (IO.userError "no final caller state")
  assertThat "child write survived REVERT" (slot last == 0)
  assertThat "caller lost child result" (last.stack.map UInt256.toNat == [0] && last.returnData == bytes "42")

private def testPhysicalCode : IO Unit := do
  let truncated := bytes "617f"
  let (p, m) ← machineFor truncated
  let first := m.step (initial truncated)
  assertThat "EOF PUSH did not right-pad" (first.stack.map UInt256.toNat == [0x7f00] && first.pc.toNat == 3)
  assertThat "EOF padding changed CODESIZE" (first.executionEnv.code.size == 2)
  assertThat "rendered a different PUSH value" ((render p).contains "PUSH2 0x7f00")
  let _ ← expectRun "truncated PUSH" m (initial truncated) .Success
  let _ ← expectRun "truncated PUSH with no gas" m (initial truncated (gas := 0)) (.Exception .OutOfGas)
  let full := {initial truncated with stack := List.replicate 1024 (UInt256.ofNat 9)}
  let _ ← expectRun "truncated PUSH with a full stack" m full (.Exception .StackOverflow)
  let (_, m) ← machineFor (bytes "600456615b00")
  let _ ← expectRun "JUMP into a PUSH immediate" m (initial m.runtime) (.Exception .BadJumpDestination)
  let (_, m) ← machineFor (bytes "56")
  let _ ← expectRun "stack underflow" m (initial m.runtime) (.Exception .StackUnderflow)
  let (_, m) ← machineFor (bytes "fe")
  let _ ← expectRun "invalid opcode" m (initial m.runtime) (.Exception .InvalidInstruction)
  let (_, m) ← machineFor .empty
  let _ ← expectRun "empty runtime" m (initial .empty) .Success
  assertThat "accepted control inside a straight-line arm" ((Form.ifElse 1 1 [op 0x56] []).lower 0).isNone
  assertThat "accepted an overflowing branch address" ((Form.require_ .zero 1 .emptyDup).lower 300).isNone
  for opcode in [0x00, 0x5b, 0x5f] do
    let _ ← machineFor ⟨Array.replicate 24576 opcode⟩
  for i in [:256] do
    let _ ← machineFor ⟨#[i.toUInt8]⟩
  pure ()

def main : IO Unit := do
  testBranches
  testLoopAndTransfers
  testSSAAndEffects
  testChildRollback
  testPhysicalCode
  IO.println "Passed guard, branch, loop, dynamic transfer, effect, SSA and byte-boundary tests."
