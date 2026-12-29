import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Decompiler
import Regression.HighDispatcher
import Regression.HighFrames
import Regression.HighSelector
import Regression.ChoiceSchedule
import Regression.FrameLengths
import Regression.Analysis
import Regression.Stackless
import Regression.MemoryDomains
import Regression.CertifiedValues
import Regression.CallWindows
import Regression.ValueFlow
import Regression.ReadingValueFlow
import Regression.ReadingLoopDemand
import Regression.MemoryRanges
import Regression.MemoryPresentation
import Regression.MemoryLoopRanges
import Regression.MemoryLiveness
import Regression.MemoryBuffers
import Regression.ByteContent
import Regression.ByteLoops
import Regression.ByteRegions
import Regression.BytePostLoops
import Regression.ByteImages
import Regression.ByteReadability
import Regression.ByteNormalization
import Regression.ByteWindows
import Regression.ByteLift
import Regression.ByteLiftGuards
import Regression.ReadableReturns
import Regression.ByteScalarNames
import Regression.ByteTextScopes
import Regression.ByteImageText
import Regression.ByteRegionReading
import Regression.SharedWindowText
import Regression.ScalarCancellation
import Regression.ByteWorklist
import Regression.ByteGuardBudget
import Regression.ByteRegionPhi
import Regression.ByteLoopFlow
import Regression.ByteObservedWord
import Regression.BytePredicates
import Regression.ByteCoordinates
import Regression.ByteCellInvariant
import Regression.DetachedSource
import Regression.CooperativeReading
import Regression.ResourceReading
import Decompiler.Proof.ValueOperands
import Decompiler.Proof.ValueSummary
import Regression.Reading
import Regression.Corpus

open Decompiler EvmSemantics EvmSemantics.EVM

/-- info: 'Decompiler.decompile_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.decompile_sound

-- Audit the production stream and both replay paths in addition to the
-- generator, wire, command and executor targets checked by the base.
/-- info: 'Decompiler.High.streamRecord_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.High.streamRecord_correct

/-- info: 'Decompiler.High.verifyText_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.High.verifyText_sound

/-- info: 'Decompiler.High.replayParse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.High.replayParse_eq

/-- info: 'Decompiler.High.verifyArtifact_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.High.verifyArtifact_sound

-- The general soundness theorem leaves kernel reduction of a concrete
-- file open. This small folded branch must replay without querying
-- the host word size through the optional layout search.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
example : DecompilerBase.Structured.FinalTextCorrect
    (ByteArray.mk #[52, 128, 3, 96, 8, 87, 95, 95, 253, 91, 0])
    ("evm-lang osaka message evm64\n@code(hex\"3480036008575f5ffd5b00\")\n" ++
     "let x0 = evm.callvalue();\n@gas(3, 3, 3, 10, 2, 2) revert hex\"\"") := by
  apply Decompiler.High.verifyText_sound
  decide +kernel

/-- info: 'Decompiler.Proof.Memory.step_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.Memory.step_eq

/-- info: 'Decompiler.Proof.CallMemory.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.CallMemory.returned

/-- info: 'Decompiler.Proof.CallMemory.immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.CallMemory.immediate

/-- info: 'Decompiler.Proof.Memory.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.Memory.preserves

/-- info: 'Decompiler.Proof.ValueCoverage.all_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.ValueCoverage.all_paths

/-- info: 'Decompiler.Proof.ValueOperands.bytes_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.ValueOperands.bytes_available

-- Lean 4.37's finite order and well-founded recursion instances add
-- classical choice to the types of these five results. Keep their exact
-- axiom pins below and verify the change before inspecting the proofs.
run_cmd do
  for name in [``Decompiler.Proof.ValueCoverage.visits_exact,
               ``Decompiler.Proof.ValueSummary.rules_exact,
               ``Decompiler.Proof.ValueSummary.exits_exact,
               ``Decompiler.Expr.propagateMasks_sound,
               ``Decompiler.MemoryBytes.Value.returndata_out_of_bounds] do
    let info ← Lean.getConstInfo name
    let mut fromType := false
    for dep in info.type.getUsedConstants do
      if (← Lean.collectAxioms dep).contains ``Classical.choice then
        fromType := true
        break
    unless fromType do
      Lean.throwError m!"The statement of {name} no longer requires Classical.choice"

/-- info: 'Decompiler.Proof.ValueCoverage.visits_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.ValueCoverage.visits_exact

/-- info: 'Decompiler.Proof.ValueSummary.rules_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.ValueSummary.rules_exact

/-- info: 'Decompiler.Proof.ValueSummary.exits_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.ValueSummary.exits_exact

/-- info: 'Decompiler.Machine.step_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Machine.step_eq_reference

/-- info: 'Decompiler.Proof.valueFlow_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Proof.valueFlow_preserves

/-- info: 'Decompiler.Expr.propagateMasks_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.Expr.propagateMasks_sound

/-- info: 'Decompiler.MemoryBytes.Heap.resolve_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.MemoryBytes.Heap.resolve_sound

/-- info: 'Decompiler.MemoryBytes.Value.returndata_out_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.MemoryBytes.Value.returndata_out_of_bounds

/-- info: 'Decompiler.MemoryByteLoops.copyWords_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Decompiler.MemoryByteLoops.copyWords_disjoint

/-- The empty prefix already witnesses a behavior. A pass that corrupts the DSL
    so that preparation fails cannot supply the proof required by the pipeline. -/
example (ir : Program) (code : ByteArray) (entry : Invocation)
    (invalid : prepare ir = none) : ¬SoundFor fullTrace code ir := by
  intro sound
  have path : Behaves code entry fullTrace [entry.start code] := ⟨[], .nil _, rfl⟩
  obtain ⟨m, hm, _⟩ := (sound.behavior entry _).mp path
  simp [invalid] at hm

private def bytes := Hex.hexToBytes

private def wordBytes (value : UInt8) : ByteArray :=
  ⟨(List.replicate 31 0 ++ [value]).toArray⟩

private def errorBytes (message : String) (pad : UInt8 := 0) : ByteArray :=
  let data := message.toUTF8
  bytes "08c379a0" ++ wordBytes 32 ++ Data.Bytes.natToBytesPadded data.size 32 ++ data ++
    ByteArray.mk (Array.replicate ((32-data.size%32)%32) pad)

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

private def execute (step : State → State) (s : State) (fuel : Nat := 2048) : IO (List State) :=
  if s.isDone then pure [s] else match fuel with
    | 0 => throw (IO.userError s!"fixture exceeded its step budget at PC {s.pc.toNat}")
    | n+1 => return s :: (← execute step (step s) n)

private def sameAtStep (s t : State) : Bool :=
  s.pc == t.pc && s.stack == t.stack && s.halt == t.halt && s.gasAvailable == t.gasAvailable &&
  s.memory == t.memory && s.returnData == t.returnData && s.hReturn == t.hReturn &&
  s.callStack.length == t.callStack.length

private def expectRun (name : String) (m : Machine) (s : State) (halt : HaltKind)
    (data : ByteArray := .empty) : IO (List State) := do
  if s.pc == 0 && s.stack.isEmpty && s.memory.isEmpty && s.activeWords == 0 && s.callStack.isEmpty then
    Regression.Stackless.compare m.body (Regression.Stackless.invocation s)
  let reference ← execute Osaka.next s
  let path ← execute m.step s
  assertThat (name ++ " source and DSL paths differ") (List.isEqv reference path sameAtStep)
  let some last := path.getLast? | throw (IO.userError (name ++ " empty path"))
  assertThat (name ++ " unexpected outcome: " ++ reprStr last.halt) (last.halt == halt)
  assertThat (name ++ " wrong returned bytes: " ++ Hex.bytesToHex last.hReturn) (last.hReturn == data)
  return path

private def hasGuard (p : Program) := (counts p).guards != 0
private def hasDiamond (p : Program) := (counts p).diamond != 0

private def testBranches : IO Unit := do
  let joinCode := Regression.Memory.joinedJumpCode
  let (_,joinMachine) ← machineFor joinCode
  let dirty := {initial joinCode 1 with memory := wordBytes 16, activeWords := 1}
  let path ← expectRun "dirty initial word can jump outside the fresh candidates" joinMachine dirty .Success
  assertThat "unlisted target 32 was skipped" (path.any (fun s => s.pc.toNat == 32))
  let _ ← expectRun "dirty initial word can have an invalid target" joinMachine
    {dirty with memory := wordBytes 2} (.Exception .BadJumpDestination)
  let guardCode := bytes "5f35600d5760425f5360015ffd5b00"
  let (p, m) ← machineFor guardCode
  assertThat "literal guard missing" (hasGuard p && (render p).contains "require(evm.calldataload(0) != 0, failure_data = 0x42)")
  let _ ← expectRun "literal failure" m (initial guardCode) .Reverted (bytes "42")
  let _ ← expectRun "literal success" m (initial guardCode (arg := 1)) .Success
  let _ ← expectRun "guard still charges gas" m (initial guardCode (gas := 1)) (.Exception .OutOfGas)
  let gasGuard := initial guardCode (gas := 25)
  let failed ← expectRun "OOG during failure payload" m gasGuard (.Exception .OutOfGas)
  assertThat "gas fixture never entered the failure arm" (failed.any fun s => s.pc.toNat == 8)
  let emptyGuard := bytes "34156008575f5ffd5b00"
  let (p, m) ← machineFor emptyGuard
  assertThat "inverted guard" ((render p).contains "require(msg.value == 0, failure_data = empty)")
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
  assertThat "loop missing" ((counts p).preLoop == 1 && (render p).contains "for (;;) {")
  let path ← expectRun "loop" m (initial loop) .Success
  let values := (path.filter fun s => s.pc.toNat == 2).filterMap fun s => s.stack.head?.map UInt256.toNat
  assertThat "loop failed to rebind the header stack" (values == [3, 2, 1, 0])
  let raw := bytes "5f35565b005b5f5ffd"
  let (p, m) ← machineFor raw
  assertThat "dynamic operand omitted" ((render p).contains "match v1 in destinations" && (renderSSA p).contains "@2 JUMP v1")
  let (src,layout) ← Regression.Reading.prepareLayout p
  let path ← expectRun "unlisted destination reaches STOP" m (initial raw (arg := 3)) .Success
  assertThat "unlisted STOP lost its raw transfer" ((← Regression.Reading.trace src layout path) == 1)
  let path ← expectRun "unlisted destination reaches REVERT" m (initial raw (arg := 5)) .Reverted
  assertThat "unlisted REVERT lost its raw transfer" ((← Regression.Reading.trace src layout path) == 1)
  assertThat "alternate source bodies missing" ((render p).contains "L3:" && (render p).contains "L5:")
  let _ ← expectRun "bad operand" m (initial raw (arg := 4)) (.Exception .BadJumpDestination)
  let conditional := bytes "345f5700"
  let (_, m) ← machineFor conditional
  let _ ← expectRun "untaken invalid destination" m (initial conditional) .Success
  let _ ← expectRun "taken invalid destination" m (initial conditional 1) (.Exception .BadJumpDestination)
  let merge := bytes "5f35600a57600f600d565b60115b565b005b00"
  let (_, m) ← machineFor merge
  assertThat "joint CFG/SSA missed incoming values" ((m.suggestions.getD 14 {}).targets == [15, 17])
  for (arg, pc) in [(0, 15), (1, 17)] do
    let path ← expectRun "merged stack argument" m (initial merge (arg := arg)) .Success
    assertThat "transfer chose a different label" (path.any fun s => s.pc.toNat == pc)
  let misleading := {m with suggestions := m.suggestions.insert 14 ⟨[99],[]⟩}
  let _ ← expectRun "bad hint cannot hide a real destination" misleading (initial merge (arg := 1)) .Success
  assertThat "non-label was accepted" ((IR.Branch.mk false 0).choose m.code.targets 23 1 == .badDestination)

private def testSSAAndEffects : IO Unit := do
  let code := bytes "5f5f5f5f5f601160fff1805f5560015500"
  let (p, m) ← machineFor code
  let lines := p.sourceSSA.toList
  let calls := lines.filter fun line => line.instruction.opcode == 0xf1
  let stores := lines.filter fun line => line.instruction.opcode == 0x55
  assertThat "CALL result was not shared by both stores"
    (calls.map (·.pc) == [9] && stores.map (·.inputs[1]?) == [some (.word 9), some (.word 9)])
  let path ← expectRun "CALL and stores" m (initial code) .Success
  assertThat "CALL executed multiple times" ((path.countP fun s => s.pc.toNat == 9 && s.isRunning) == 1)
  let corrupt := {p with sourceSSA := p.sourceSSA.map fun l =>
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

private def testFrameHalts : IO Unit := do
  for i in [:256] do
    let byte := i.toUInt8
    let image : ByteArray := ⟨#[byte]⟩
    let halt := HaltOp.decode? byte
    assertThat s!"terminal classification at {byte}" (halt.isSome == Reading.Operand.terminalAt image 0)
    if let some h := halt then
      let rows := (SSA.fragment 0 ⟨0,0,[]⟩ [op byte]).lines
      let stmt : Program := {executable := IR.Body.ofBytes image, layout := .ops #[op h.opcode], sourceSSA := rows}
      assertThat "DSL halt lost its source byte" (assemble stmt == some image && h.opcode == byte)
      if let .invalid source := h then
        let expected := "invalid(" ++ hex [source.val] ++ ")"
        -- Check the terminator's exact syntax in the unrestricted profile.
        -- Bounded reading adds an explicit assumptions header.
        assertThat "invalid instruction was not a standalone terminator"
          (render stmt .unrestricted == expected && renderSourceOrder stmt .unrestricted == expected &&
           render (decompile fullTrace image) .unrestricted == expected)
  let code := bytes "3460095760095f55fe5b00"
  let (p,m) ← machineFor code
  assertThat "discarded or reordered work on the invalid arm"
    ((render p).contains "if msg.value == 0 {\n    evm.sstore(0, 9)\n    invalid(0xfe)\n}" &&
     (renderSSA p).contains "@8 INVALID")
  let failed ← expectRun "branch writes then traps" m (initial code) (.Exception .InvalidInstruction)
  let slot (s : State) (address : AccountAddress) := (s.accountMap.get address).storage.get 0
  assertThat "INVALID lost the earlier SSTORE or fell through to the next label"
    (failed.any (fun s => s.pc.toNat == 8 && s.isRunning && slot s 0x1234 == 9) &&
     !failed.any (fun s => s.pc.toNat == 9))
  let ok ← expectRun "other arm stops normally" m (initial code 1) .Success
  assertThat "normal arm executed the failing arm" (!ok.any (fun s => s.pc.toNat == 7 || s.pc.toNat == 8))
  let early ← expectRun "SSTORE faults before INVALID" m (initial code (gas := 50)) (.Exception .OutOfGas)
  assertThat "executed INVALID after an earlier fault" (!early.any (fun s => s.pc.toNat == 8))
  let caller := bytes "5f5f5f5f5f61432161fffff100"
  let (_,parent) ← machineFor caller
  let child : AccountAddress := 0x4321
  let acct := {Account.empty with code,storage := Account.empty.storage.set 0 5}
  let state := {initial caller with accountMap := AccountMap.empty.set child acct}
  let path ← expectRun "caller resumes after child INVALID" parent state .Success
  let some last := path.getLast? | throw (IO.userError "no caller outcome")
  assertThat "child INVALID lost the write trace or failed to roll it back"
    (path.any (fun s => !s.callStack.isEmpty && s.halt == .Exception .InvalidInstruction && slot s child == 9) &&
     slot last child == 5 && last.stack == [0] && last.returnData.isEmpty)

private def testPhysicalCode : IO Unit := do
  let truncated := bytes "617f"
  let (p, m) ← machineFor truncated
  let first := m.step (initial truncated)
  assertThat "EOF PUSH did not right-pad" (first.stack.map UInt256.toNat == [0x7f00] && first.pc.toNat == 3)
  assertThat "EOF padding changed CODESIZE" (first.executionEnv.code.size == 2)
  assertThat "rendered a different PUSH value" ((render p).contains "v0 = 0x7f00" &&
    (renderSSA p).contains "PUSH2 0x7f00 /* physical immediate 0x7f */")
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
  assertThat "accepted control inside a straight-line arm" ((Region.failPath (.literal 1) (.ops #[op 0x56])).lower 0).isNone
  assertThat "accepted an overflowing branch address" ((Region.require_ (.literal 1) #[op 0x5f,op 0x5f]).lower 300).isNone
  for opcode in [0x00, 0x5b, 0x5f] do
    let _ ← machineFor ⟨Array.replicate 24576 opcode⟩
  for i in [:256] do
    let _ ← machineFor ⟨#[i.toUInt8]⟩
  pure ()

private def testEdgeArguments : IO Unit := do
  let diamond := bytes "346009576001600c565b60025b5f5260205ff3"
  let (p,_) ← machineFor diamond
  let show_ := render p
  assertThat "distinct incoming values lost their respective arms"
    (show_.contains "local1 = 2" && show_.contains "local1 = 1" &&
     show_.contains "return_bytes(be32(local1))" && !show_.contains "mem0" && !show_.contains " = phi(")
  let fail := bytes "6020356040356060355f3560255763deadbeef60e01b5f5260445260245260045260645ffd5b505050602a5f5500"
  let (p,m) ← machineFor fail
  let args := render p
  -- Forwarded byte aliases need no separate assignments. Follow the actual
  -- payload definition into REVERT and keep the original scalar samples and
  -- argument order observable, independently of the byte-local allocator.
  let selectorWord := "0xdeadbeef" ++ String.ofList (List.replicate 56 '0')
  let payloadRhs := "(pad_slice(be32(" ++ selectorWord ++
    "), 0, 4) ++ (be32(v2) ++ (be32(v5) ++ be32(v8))))"
  let payloads := (args.splitOn "\n").filterMap fun line =>
    match line.trimAscii.toString.splitOn " = " with
    | [name,rhs] => if rhs == payloadRhs then some name else none
    | _ => none
  let [payload] := payloads |
    throw (IO.userError "guard failure arm lost its ordered byte payload")
  let beforeGuard := (args.splitOn "require(").headD ""
  assertThat "guard failure arm lost the stack values supplied by its JUMPI"
    (beforeGuard.contains "v2 = evm.calldataload(0x20)" &&
     beforeGuard.contains "v5 = evm.calldataload(0x40)" &&
     beforeGuard.contains "v8 = evm.calldataload(0x60)" &&
     args.contains ("revert_bytes(" ++ payload ++ ")") &&
     !args.contains "bytes26" && !args.contains "bytes29" && !args.contains "bytes32" &&
     !args.contains "mstore(" && !args.contains "memory[" &&
     !args.contains "word@" && !args.contains "cell[" && !args.contains " = phi(")
  let _ ← expectRun "guard failure uses its actual calldata arguments" m (initial fail) .Reverted
    (bytes "deadbeef" ++ ⟨Array.replicate 96 0⟩)
  let state := initial fail
  let differentArgs := {state with executionEnv := {state.executionEnv with
    calldata := wordBytes 0 ++ wordBytes 1 ++ wordBytes 2 ++ wordBytes 3}}
  let _ ← expectRun "guard byte concatenation preserves argument order" m differentArgs .Reverted
    (bytes "deadbeef" ++ wordBytes 1 ++ wordBytes 2 ++ wordBytes 3)
  let equal := bytes "346009576007600c565b60075b5f5260205ff3"
  let (p,m) ← machineFor equal
  assertThat "different PUSH sites producing the same value did not coalesce"
    ((render p).contains "return_bytes(be32(7))" && !(render p).contains "local1 = 7")
  for x in [0,1] do
    let _ ← expectRun "equal arguments from both arms" m (initial equal x) .Returned (wordBytes 7)
  let swap := bytes "6002600160035b8183528015601957919091600190036006565b505f5260205ff3"
  let (p,m) ← machineFor swap
  let path ← expectRun "two loop variables swap simultaneously" m (initial swap) .Returned (wordBytes 2)
  let entries := (path.filter (fun s => s.pc.toNat == 6)).map (fun s => (s.stack.take 3).map UInt256.toNat)
  assertThat "loop assigned an argument before sampling its neighbor"
    (entries == [[3,1,2],[2,2,1],[1,1,2],[0,2,1]])
  assertThat "loop byte recovery changed the final swapped value"
    ((render p).contains "return_bytes(be32(2))")
  -- The recovered final bytes make the old memory addresses dead in the
  -- reader. Keep both swapped values observable at every iteration in this
  -- companion fixture, so the display must still use a parallel assignment.
  let visibleSwap := bytes "6002600160035b8183558015601957919091600190036006565b505f5260205ff3"
  let (p,m) ← machineFor visibleSwap
  let path ← expectRun "visible loop variables swap simultaneously" m (initial visibleSwap)
    .Returned (wordBytes 2)
  let entries := (path.filter (fun s => s.pc.toNat == 6)).map (fun s => (s.stack.take 3).map UInt256.toNat)
  assertThat "visible loop arguments were assigned sequentially"
    (entries == [[3,1,2],[2,2,1],[1,1,2],[0,2,1]] &&
     (render p).contains "(local1, local2, storageKey) = ((local1 - 1), storageKey, local2)")
  let dynamic := bytes "346009576001600f565b60025f35565b5f5260205ff3"
  let (p,m) ← machineFor dynamic
  let (src,layout) ← Regression.Reading.prepareLayout p
  let normal ← expectRun "known predecessor supplies 1" m (initial dynamic) .Returned (wordBytes 1)
  let other ← expectRun "open predecessor supplies its own stack" m (initial dynamic 1 (arg := 15)) .Returned (wordBytes 2)
  assertThat "specialized an unknown source transfer"
    ((← Regression.Reading.trace src layout normal) == 0 && (← Regression.Reading.trace src layout other) == 1 &&
     (render p).contains "match v13 in destinations" && (renderSSA p).contains "@15 JUMPDEST")
  let direct ← expectRun "arbitrary entry uses its incoming stack" m
    {initial dynamic with pc := 15,stack := [77]} .Returned (wordBytes 77)
  assertThat "incorrect entry stack" (direct.head!.stack == [77])
  let call := bytes "5f5f5f5f5f601160fff1805f5560015500"
  assertThat "duplicated a CALL expression" (((render (decompile fullTrace call)).splitOn "evm.call(").length == 2)

private def testCheckedReturnTargets : IO Unit := do
  let raw := bytes "60056017565b60015f5260205ff35b60025f5260205ff35b505f35601e565b56"
  let (p,m) ← machineFor raw
  let (src,layout) ← Regression.Reading.prepareLayout p
  -- Its caller pushes 5, but the callee overwrites it with CALLDATALOAD.
  assertThat "erased a guard solely because there was one candidate"
    ((render p).contains "if v26 != 5 { match v26 in destinations }")
  for (dest,result,escapes) in [(5,1,0),(14,2,1)] do
    let path ← expectRun "callee overwrites a guessed return address" m (initial raw (arg := dest)) .Returned (wordBytes result)
    assertThat "unlisted caller-selected code lost its original exit" ((← Regression.Reading.trace src layout path) == escapes)
  let _ ← expectRun "unlisted incorrect destination still faults" m (initial raw (arg := 1)) (.Exception .BadJumpDestination)
  -- A subtraction only identifies an end cursor when RETURN uses its subtrahend as its base.
  let correct := decompile fullTrace (bytes "5b5f5180910390f3")
  let otherBase := decompile fullTrace (bytes "5b5f51602051910390f3")
  -- Fresh-frame contents can now produce zero_bytes instead of a raw memory
  -- slice. The cursor role must still follow the actual RETURN base identity.
  assertThat "inferred returnEnd from the wrong base"
    ((render correct).contains "receive @0(returnEnd)" &&
      (render correct).contains "(returnEnd - 0)" && !(render otherBase).contains "returnEnd")
  let different := bytes "3460125760096021565b60015f5260205ff35b60186021565b60025f5260205ff35b60015056"
  let (p,m) ← machineFor different
  let (src,layout) ← Regression.Reading.prepareLayout p
  for (value,num,word) in [(0,1,9),(1,2,24)] do
    let path ← expectRun "distinct incoming addresses at a shared helper" m (initial different value) .Returned (wordBytes num)
    assertThat "conflicting incoming literals selected the wrong arm"
      (path.any (fun s => s.pc.toNat == 37 && s.stack.head? == some word) && (← Regression.Reading.trace src layout path) == 0)
  pure ()

private def testAuxdata : IO Unit := do
  let sized (body : ByteArray) := body ++ ⟨#[(body.size/256).toUInt8,body.size.toUInt8]⟩
  let digest : ByteArray := ⟨Array.replicate 32 0⟩
  let bzz := sized (bytes "a165627a7a72305820" ++ digest)
  let parse := Reading.Auxdata.parse
  let tagged (p : Program) := (listingCounts (render p)).metadataRanges == 1
  for (body,accepted) in [
      (bytes "a164736f6c6343000801",true),
      (bytes "a164736f6c6366302e382e312b",true),
      (bytes "a265627a7a72315820" ++ digest ++ bytes "6c6578706572696d656e74616cf5",true),
      (bytes "a1646970667358221220" ++ digest,true),
      (bytes "a1646970667358221320" ++ digest,false),
      (bytes "a264736f6c634300080164736f6c6343000801",false),
      (bytes "a1647465737443000801",false),
      (bytes "a164736f6c634300080100",false),
      (bytes "a165627a7a7230581f" ++ digest,false),
      (bytes "a16c6578706572696d656e74616cf5",false)] do
    assertThat "incorrect CBOR map admission" ((parse (sized body)).isSome == accepted)
  assertThat "length mismatch accepted" (parse (bzz ++ bytes "00ff")).isNone
  let copy := bytes "600260335f3960025ff3" ++ bzz
  let (p,m) ← machineFor copy
  assertThat "valid detached trailer absent" (tagged p && (renderSSA p).contains "@10 LOG1")
  let _ ← expectRun "CODECOPY sees trailer length bytes" m (initial copy) .Returned (bytes "0029")
  let sizeCode := bytes "385f5260205ff3" ++ bzz
  let (p,m) ← machineFor sizeCode
  assertThat "lost metadata after RETURN" (tagged p)
  let _ ← expectRun "CODESIZE includes all metadata" m (initial sizeCode) .Returned (wordBytes sizeCode.size.toUInt8)
  for prefix_ in ["5f", "345f57"] do
    let code := bytes prefix_ ++ bzz
    let (p,m) ← machineFor code
    assertThat "reachable CBOR map was hidden" (!tagged p && (render p).contains "log1(" && (renderSSA p).contains "LOG1")
    let _ ← expectRun "fallthrough executes CBOR header as an opcode" m (initial code) (.Exception .StackUnderflow)
  let code := bytes "600c56" ++ sized (bytes "a165627a7a723058205b" ++ ⟨Array.replicate 31 0⟩)
  let (p,m) ← machineFor code
  let path ← expectRun "jump into an instruction in the hash" m (initial code) .Success
  assertThat "addressable hash was hidden" (!tagged p && path.any (fun s => s.pc.toNat == 12))
  let (p,_) ← machineFor (bytes "00aabbcc")
  assertThat "detached ordinary data acquired an opcode or a metadata label"
    ((render p).contains "data [1, 4) = 0xaabbcc" && !(tagged p) && (renderSSA p).contains "@1 INVALID")
  let (p,_) ← machineFor (bytes "0060" ++ bzz)
  assertThat "metadata started inside a PUSH immediate" (!tagged p)

private def testGraphExecution : IO Unit := do
  let switches := bytes "5f3580600114601f57806001146028578060021460285760035f5260205ff35b60015f5260205ff35b60025f5260205ff3"
  let (p,m) ← machineFor switches
  assertThat "missed ordered word cases" ((counts p).switches == 1 && (counts p).switchArms == 3)
  for (arg,value) in [(0,3),(1,1),(2,2)] do
    let _ ← expectRun "ordered selector and default" m (initial switches (arg := arg)) .Returned (wordBytes value)
  let computed := bytes "3460056006015760075f555b005b5f5ffd"
  let (p,m) ← machineFor computed
  assertThat "missing open alternative on a computed single arm" ((render p).contains "instruction @6(operand" && (render p).contains "match operand")
  let arbitrary (dest cond : Nat) :=
    {initial computed with pc := 6, stack := [UInt256.ofNat dest,UInt256.ofNat cond]}
  let _ ← expectRun "unlisted target inside a structured branch" m (arbitrary 13 1) .Reverted
  let _ ← expectRun "bad structured operand" m (arbitrary 18 1) (.Exception .BadJumpDestination)
  let _ ← expectRun "untaken structured operand" m (arbitrary 18 0) .Success
  let multi := bytes "3460145736600b575f80fd5b60425f5360015ffd5b00"
  let (p,m) ← machineFor multi
  assertThat "multi-block failure body" ((render p).contains "on_fail {")
  let noInput := initial multi
  let noInput := {noInput with executionEnv := {noInput.executionEnv with calldata := .empty}}
  let _ ← expectRun "nested empty failure" m noInput .Reverted
  let _ ← expectRun "nested literal failure" m (initial multi) .Reverted (bytes "42")
  let _ ← expectRun "nested successful pass" m (initial multi 1) .Success
  let shared := bytes "34600557005b60425f5360015ffd"
  let (p,m) ← machineFor shared
  assertThat "taken shared revert guard" ((render p).contains "require(msg.value == 0, failure_data = 0x42)")
  let _ ← expectRun "shared fail" m (initial shared 1) .Reverted (bytes "42")
  let _ ← expectRun "shared pass" m (initial shared) .Success
  let clone := bytes "346007576007565b60015f5260205ff3"
  let (p,m) ← machineFor clone
  assertThat "no checked tail copy" ((counts p).copies > 0)
  for n in [0,1] do
    let _ ← expectRun "copied RETURN" m (initial clone n) .Returned (wordBytes 1)
  let irreducible := bytes "34600c575b36600c576011565b346004575b00"
  let (p,m) ← machineFor irreducible
  assertThat "no local multi-entry dispatcher" ((counts p).dispatchers == 1 && (render p).contains "dispatch source_pc")
  let _ ← expectRun "dispatcher B to exit" m (initial irreducible) .Success
  let _ ← expectRun "dispatcher cycle charges gas" m (initial irreducible 1 (gas := 100)) (.Exception .OutOfGas)
  let split := decompile fullTrace irreducible (strategy := .split)
  let some splitMachine := prepare split | throw (IO.userError "invalid node split")
  assertThat "multi-entry loop was not split" ((counts split).splitCycles == 1 && (render split).contains "split entries")
  let _ ← expectRun "split terminates" splitMachine (initial irreducible) .Success
  let _ ← expectRun "split preserves gas on the backedge" splitMachine (initial irreducible 1 (gas := 100)) (.Exception .OutOfGas)
  let head := bytes "5f5f5f5f5f61432161fffff1"
  let forward := head ++ bytes "6016573d5f5f3e3d5ffd5b00"
  let (p,m) ← machineFor forward
  assertThat "return buffer provenance missing" ((render p).contains "failure_data = returndata[0, length=evm.returndatasize()]")
  let child := {Account.empty with code := bytes "60425f5360015ffd"}
  let s := {initial forward with accountMap := AccountMap.empty.set 0x4321 child}
  let _ ← expectRun "forward original child revert bytes" m s .Reverted (bytes "42")
  let _ ← expectRun "skip lazy copy on success" m (initial forward) .Success
  let large := bytes "34156031577f4e487b71000000000000000000000000000000000000000000000000000000005f52601160045260245ffd5b00"
  let expected := bytes ("4e487b71" ++ String.ofList (List.replicate 62 '0') ++ "11")
  let (p,m) ← machineFor large
  assertThat "panic payload was not decoded" ((render p).contains "Panic(17)")
  let _ ← expectRun "panic guard passes" m (initial large) .Success
  let _ ← expectRun "36-byte panic payload" m (initial large 1) .Reverted expected
  pure ()

private def noReadingTransport (text : String) : Bool :=
  !([27,28,29,30,31].any fun n => text.contains (Char.ofNat n))

private def selectorArm (listing selector : String) : IO String := do
  let marker := "0x" ++ selector ++ " => {"
  let remaining := (listing.splitOn "\n").dropWhile (fun line => line.trimAscii.toString != marker)
  let header :: rest := remaining | throw (IO.userError ("missing selector arm " ++ selector))
  let closing := (header.toSlice.takeWhile (fun c => c == ' ')).toString ++ "}"
  let body := rest.takeWhile (· != closing)
  assertThat ("unterminated selector arm " ++ selector) ((rest.drop body.length).head? == some closing)
  return String.intercalate "\n" body

private def testWETH : IO Unit := do
  let text ← IO.FS.readFile "Tests/Fixtures/weth9.hex"
  let code := bytes text.trimAscii.toString
  let (p,m) ← machineFor code
  let (source,layout) ← Regression.Reading.prepareLayout p
  -- CopyDemand proves the generic selector and parallel-update laws. These
  -- checks cover the native public renderer: both occurrences of the shared
  -- transfer body must supply its actual post-substitution reads, and the
  -- transport must not turn a required SLOAD expression into a removable copy.
  let prepared := prepareReading p
  let listing := prepared.render
  assertThat "reading metadata leaked into WETH output"
    (noReadingTransport listing && noReadingTransport prepared.renderSourceOrder)
  for selector in ["23b872dd","a9059cbb"] do
    let arm ← selectorArm listing selector
    -- Allocation may renumber locals when earlier getter bindings disappear.
    -- Check the actual copies and their reader, not the allocator's old ID:
    -- each predecessor supplies exactly one common target, and the next
    -- condition reads it. No other local or tuple component may remain.
    let localLines := (arm.splitOn "\n").filter (·.contains "local")
    let assignments := localLines.filterMap fun line =>
      match line.trimAscii.toString.splitOn " = " with
      | [name,rhs] =>
          if name.startsWith "local" && !(name.drop 5).isEmpty &&
              (name.drop 5).toString.toList.all Char.isDigit then some (name,rhs)
          else none
      | _ => none
    let [(target,first),(other,second)] := assignments
      | throw (IO.userError ("WETH " ++ selector ++ " did not retain exactly one copy per predecessor"))
    assertThat ("WETH " ++ selector ++ " lost its used branch result")
      (target == other && localLines.length == 3 &&
        arm.contains ("if " ++ target ++ " != 0 {") &&
        !first.contains "local" && !second.contains "local")
    assertThat ("WETH " ++ selector ++ " changed effect/read multiplicity during copy cleanup")
      ((arm.splitOn "evm.sload(").length == 7 && (arm.splitOn "evm.sstore(").length == 4 &&
       (arm.splitOn "log3(").length == 2 && (arm.splitOn "return_bytes(").length == 2 &&
       arm.contains "return_bytes(be32(1))")
  let call (data : ByteArray) (value : Nat) :=
    let s := initial code value
    {s with executionEnv := {s.executionEnv with calldata := data}}
  let amount := wordBytes 0
  let balance := (bytes "70a08231") ++ amount
  let path ← expectRun "WETH balanceOf with empty storage" m (call balance 0) .Returned amount
  let escapes ← Regression.Reading.trace source layout path
  assertThat "WETH balanceOf lost its normal successor" (escapes == 0)
  let path ← expectRun "WETH nonpayable balanceOf" m (call balance 1) .Reverted
  let _ ← Regression.Reading.trace source layout path
  let path ← expectRun "WETH withdraw without balance" m (call ((bytes "2e1a7d4d") ++ wordBytes 1) 0) .Reverted
  let _ ← Regression.Reading.trace source layout path
  let path ← expectRun "WETH explicit deposit" m (call (bytes "d0e30db0") 1) .Success
  let escapes ← Regression.Reading.trace source layout path
  assertThat "WETH deposit lost its return continuation" (escapes == 0)
  let approve := bytes "095ea7b3" ++ wordBytes 0x81 ++ wordBytes 7
  let path ← expectRun "WETH displayed approve body" m (call approve 0) .Returned (wordBytes 1)
  let escapes ← Regression.Reading.trace source layout path
  assertThat "WETH approval did not follow its displayed return" (escapes == 0)
  assertThat "approval store was skipped or repeated" ((path.countP fun s => s.isRunning && s.decodedOp == some .SSTORE) == 1)
  let topAt (path : List State) (pc : Nat) := (path.find? fun s => s.isRunning && s.pc.toNat == pc).bind (·.stack.head?)
  assertThat "approve failed to use the immediate pushed at PC 339" (topAt path 1644 == some 391)
  let _ ← expectRun "entry directly at the same physical JUMP still checks an illegal operand" m
    {initial code with pc := 1644, stack := [1]} (.Exception .BadJumpDestination)
  let _ ← expectRun "entry directly at the same physical JUMP can take a different legal destination" m
    {initial code with pc := 1644, stack := [183]} .Success
  for (data,continuation) in [(bytes "d0e30db0",978),(.empty,183)] do
    let path ← expectRun "deposit reaches its own caller" m (call data 1) .Success
    assertThat "shared jump was specialized for the other caller"
      (topAt path 1244 == some continuation && (← Regression.Reading.trace source layout path) == 0)
  for (len,ch) in ([(1,65),(32,66)] : List (UInt8 × UInt8)) do
    let content := UInt256.ofNat (ch.toNat * 2^248)
    let size : UInt256 := if len == 1 then content + 2 else 65
    let store := (Account.empty.storage.set 0 size).set (keccak256 (wordBytes 0)) content
    let account := {Account.empty with code,storage := store}
    let state := {call (bytes "06fdde03") 0 with accountMap := AccountMap.empty.set 0x1234 account}
    let expected := wordBytes 32 ++ wordBytes len ++ ⟨#[ch] ++ Array.replicate 31 0⟩
    let path ← expectRun "name returns the padded string" m state .Returned expected
    let some joined := path.find? (fun s => s.pc.toNat == 313) | throw (IO.userError "missing join at 313")
    let some finished := path.find? (fun s => s.pc.toNat == 326) | throw (IO.userError "missing RETURN at 326")
    assertThat "wrong returnEnd on a padding branch"
      (joined.stack[1]? == some (finished.stack[0]! + finished.stack[1]!) &&
       path.any (fun s => s.pc.toNat == 290) == (len == 1) && (← Regression.Reading.trace source layout path) == 0)
  let getKey (addr slot : UInt8) := keccak256 (wordBytes addr ++ wordBytes slot)
  for (callee,halt) in [(bytes "600160025000",HaltKind.Success),(bytes "5f5ffd",.Reverted)] do
    let acct := {Account.empty with code,balance := 5,storage := Account.empty.storage.set (getKey 0x80 3) 5}
    let accounts := (AccountMap.empty.set 0x1234 acct).set 0x80 {Account.empty with code := callee}
    let input := {call (bytes "2e1a7d4d" ++ wordBytes 1) 0 with accountMap := accounts}
    let path ← expectRun "withdraw resumes after external CALL" m input halt
    assertThat "withdraw lost the child frame or confused its result with the return address"
      (path.any (fun s => !s.callStack.isEmpty) &&
       topAt path 2820 == (if halt == .Success then some 612 else none) &&
       (← Regression.Reading.trace source layout path) == 0)
  for (src,spendAllowance) in [(0x80,false),(0x81,true)] do
    let target : UInt8 := 0x82
    let data := bytes "23b872dd" ++ wordBytes src ++ wordBytes target ++ wordBytes 1
    let allowance := keccak256 (wordBytes 0x80 ++ ⟨(List.range 32).toArray.map fun i =>
      UInt8.ofNat ((getKey src 4).toNat >>> (8*(31-i)))⟩)
    let store := (Account.empty.storage.set (getKey src 3) 5).set allowance 9
    let acct := {Account.empty with code,storage := store}
    let state := {call data 0 with accountMap := AccountMap.empty.set 0x1234 acct}
    let path ← expectRun "WETH transferFrom" m state .Returned (wordBytes 1)
    let escapes ← Regression.Reading.trace source layout path
    assertThat "WETH transferFrom did not follow its checked continuation" (escapes == 0)
    let some last := path.getLast? | throw (IO.userError "missing WETH return")
    let stored := (last.accountMap.get 0x1234).storage
    assertThat "WETH balances" (stored.get (getKey src 3) == 4 && stored.get (getKey target 3) == 1)
    assertThat "WETH short-circuit allowance" (stored.get allowance == (if spendAllowance then 8 else 9))
  pure ()

private def testSSAFormals : IO Unit := do
  let p : BlockArguments.Parameter := ⟨.block 8,2⟩
  let other : BlockArguments.Parameter := ⟨.instruction 8,0⟩
  let s := p.mark ++ " + " ++ other.mark ++ " + " ++ p.mark ++ " /* in@8[2] */"
  let doc := BlockArguments.fragments s
  assertThat "source parameter got conflated with an opcode operand or changed comment data"
    (BlockArguments.finish doc == "arg1 + operand2 + arg1 /* in@8[2] */\n\nsource parameters {\n    block @8(skip(2), arg1)\n    instruction @8(operand2)\n}")
  assertThat "SSA parameter projection manufactured an absent operand"
    ((BlockArguments.bind [p] p.point ([] : List Nat)).lookup p == some none &&
     (BlockArguments.bind [p] p.point [17,18,19]).lookup p == some (some 19))
  let words : Reading.Operand.WordSources := #[some (.producer 7),some (.literal 42)]
  let rebound := Reading.Operand.transferWords 7 (.shift 0 1) true words
  assertThat "reusing a source PC revived an old loop value"
    (Reading.Operand.lookup rebound 0 == some (.producer 7) && (Reading.Operand.lookup rebound 1).isNone &&
     Reading.Operand.lookup rebound 2 == some (.literal 42))

private def testCopyTextTransport : IO Unit := do
  -- These are integration checks for the JSON/control-delimiter bridge, not
  -- example substitutes for the proved demand and projection algorithms.
  -- In particular, formal demand must run after the actual tuple is projected.
  let used : BlockArguments.Parameter := ⟨.block 8,2⟩
  let unused : BlockArguments.Parameter := ⟨.block 19,3⟩
  let fields : List Reading.CopyText.Field := [
    {target := .entry 8 0, name := "local7"
     value := Reading.CopyText.readMark (.word 9) "v9"
     source := some (.savedRef (.word 9))},
    {target := .entry 8 1, name := unused.mark
     value := Reading.CopyText.readMark (.word 10) "v10"
     source := some (.savedRef (.word 10))},
    {target := .entry 8 2, name := "local8"
     value := "evm.sload(" ++ used.mark ++ " + " ++ Reading.CopyText.readMark (.word 12) "v12" ++ ")"}]
  let text := Reading.CopyText.tupleMark fields ++ "\nuse(" ++
    Reading.CopyText.readMark (.entry 8 0) "local7" ++ ")"
  let document := BlockArguments.fragments text
  let output := BlockArguments.finish document
  assertThat "copy transport lost a live operand, required evaluation, or source formal"
    (!BlockArguments.copyFailed document &&
     output == "(local7, local8) = (v9, evm.sload(arg1 + v12))\nuse(local7)\n\nsource parameters {\n    block @8(skip(2), arg1)\n}")
  assertThat "a removed copy's left side became its own formal demand"
    ((BlockArguments.parameters document).contains used &&
     !(BlockArguments.parameters document).contains unused)
  assertThat "typed copy/source metadata reached the final text" (noReadingTransport output)
  -- A scalar slot cannot hide another assignment. The actual fragment entry
  -- must report failure so its caller can select the physical source fallback.
  let nested : Reading.CopyText.Field :=
    {target := .entry 20 0, name := "local9", value := Reading.CopyText.tupleMark fields}
  assertThat "nested assignment transport bypassed the copy fallback"
    (BlockArguments.copyFailed (BlockArguments.fragments (Reading.CopyText.tupleMark [nested])))
  -- A broken typed read cannot become ordinary untracked text: otherwise
  -- its real target could be removed as if the read did not exist.
  let broken := String.singleton (Char.ofNat 28) ++ "broken-read"
  assertThat "malformed typed read bypassed the copy fallback"
    (BlockArguments.copyFailed (BlockArguments.fragments broken))
  let brokenField : Reading.CopyText.Field :=
    {target := .entry 20 0, name := "local9", value := broken}
  assertThat "malformed typed operand bypassed the copy fallback"
    (BlockArguments.copyFailed (BlockArguments.fragments (Reading.CopyText.tupleMark [brokenField])))
  -- Loop spelling aliases must describe the same identity at the real RHS
  -- formatter and the tuple target. This checks that metadata connection,
  -- rather than re-testing the separately proved alias-table laws.
  let header : SSA.Ref := .entry 30 0
  let interior : SSA.Ref := .entry 40 0
  let view : Projection.View :=
    {trackCopies := true, names := Std.HashMap.ofList [(header,"cursor")]
     depths := Std.HashMap.ofList [(30,[0])]}
  let view := view.withReadingAlias interior header
  let text := Projection.formatAssignment view [(header,.lit 32)] ++ "\nuse(" ++
    Projection.formatExpr view (.ref interior) ++ ")"
  let document := BlockArguments.fragments text
  assertThat "a loop spelling alias disconnected the actual read from its assignment"
    (!BlockArguments.copyFailed document &&
     BlockArguments.finish document == "cursor = 0x20\nuse(cursor)")

private def testRouterReading : IO Unit := do
  let text ← IO.FS.readFile "Tests/Fixtures/router02.hex"
  let code := bytes text.trimAscii.toString
  let (p,m) ← machineFor code
  for (other,pc,message) in [((0xa1 : UInt8),20006,"UniswapV2Library: IDENTICAL_ADDRESSES"),
                             (0,20202,"UniswapV2Library: ZERO_ADDRESS")] do
    let data := bytes "baa2abde" ++ wordBytes 0xa1 ++ wordBytes other ++ wordBytes 1 ++
      wordBytes 0 ++ wordBytes 0 ++ wordBytes 0x81 ++ wordBytes 255
    let s := initial code
    let expected := errorBytes message
    let path ← expectRun message m {s with executionEnv := {s.executionEnv with calldata := data}} .Reverted expected
    let some before := path.find? (fun t => t.pc.toNat == pc && t.decodedOp == some .REVERT) |
      throw (IO.userError s!"missing Router02 REVERT at {pc}")
    assertThat message (m.revertView before expected == .known expected.toList)
  let (source,layout) ← Regression.Reading.prepareLayout p
  let evidence := layout.operandEvidence source
  let weth := Hex.hexToUInt256 "c02aaa39b223fe8d0a0e5c4f27ead9083c756cc2"
  let tokenInputs : List (Reading.Operand.WordSource × Reading.Operand.WordSource) :=
    [(.literal weth,.producer 535),(.producer 1165,.producer 1157),(.literal weth,.producer 1626),
     (.literal weth,.producer 2565),(.producer 2816,.producer 2808),(.literal weth,.producer 3119)]
  let pairs := layout.nodes.toList.zipIdx.filterMap fun (n,id) => do
    guard (n.pc == 16597)
    let s ← evidence.entries[id]?
    return (← Reading.Operand.lookup s 18,← Reading.Operand.lookup s 19)
  assertThat "lost a caller-specific pair of original token addresses" (tokenInputs.all pairs.contains)
  let mut masked := 0
  let mut shared := 0
  for (n,id) in layout.nodes.toList.zipIdx do
    if let some piece := source.pieces[n.pc]? then
      if let .openJump pc .. := piece.exit then
        let goal := evidence.targets[id]?
        assertThat s!"unproved Router02 jump at @{pc}" (goal.isSome && n.targets == goal.toList)
        if pc == 16142 && goal == some 20979 then masked := masked+1
        if pc == 5017 then shared := shared+1
  assertThat "skipped the multiply used masked and shared jumps" (masked ≥ 2 && shared ≥ 2)
  -- Execute the burn and both visits to sortTokens. Distinct non-address return
  -- values make confusing CALL output with the saved token arguments observable.
  for (sig,second) in [("baa2abde",some (0xb2 : UInt8)),("02751cec",none)] do
    let tokenA := wordBytes 0xa1
    let tokenB := second.map wordBytes |>.getD ByteArray.empty
    let arguments := bytes sig ++ tokenA ++ tokenB ++ wordBytes 1 ++ wordBytes 0 ++ wordBytes 0 ++ wordBytes 0x81 ++ wordBytes 255
    let init := initial code (gas := 1000000)
    let state := {init with executionEnv := {init.executionEnv with calldata := arguments}}
    let probe ← execute Osaka.next state
    let some before := probe.find? (fun s => s.pc.toNat == 11898) | throw (IO.userError "missing pair code lookup")
    let pair := AccountAddress.ofUInt256 before.stack.head!
    let mock := bytes "60035f52600560205260405ff3"
    let prepared := {state with accountMap := state.accountMap.set pair {Account.empty with code := mock}}
    let path ← execute Osaka.next prepared
    let tokenBWord := second.map (fun x => UInt256.ofNat x.toNat) |>.getD weth
    let atPool := path.filter (fun s => s.pc.toNat == 16597 && s.callStack.isEmpty)
    assertThat "deep pair inputs differ from calldata at the original entry"
      (atPool.any fun s => s.stack[18]? == some tokenBWord && s.stack[19]? == some 0xa1)
    let afterBurn := path.dropWhile (fun s => s.pc.toNat != 12118)
    let some sort := afterBurn.find? (fun s => s.pc.toNat == 19871 && s.callStack.isEmpty) |
      throw (IO.userError "did not reach second sort after burn")
    assertThat "burn results used as token addresses" (sort.stack[0]? == some tokenBWord && sort.stack[1]? == some 0xa1)
    let _ ← Regression.Reading.trace source layout path
  for (selector,address) in [("ad5c4648","c02aaa39b223fe8d0a0e5c4f27ead9083c756cc2"),
      ("c45a0155","5c69bee701ef814a2b6a3edd4b1652cb9cc5aa6f")] do
    let s := initial code
    let input := {s with executionEnv := {s.executionEnv with calldata := bytes selector}}
    let path ← expectRun "Router02 selector arm" m input .Returned ((⟨Array.replicate 12 0⟩ : ByteArray) ++ bytes address)
    let escapes ← Regression.Reading.trace source layout path
    assertThat "Router02 getter lost its normal successor" (escapes == 0)
  for (selector,amount,result) in [("ad615dec",2,4),("054d50d4",1,1),("85f8c259",1,1)] do
    let s := initial code
    let data := bytes selector ++ wordBytes amount ++ wordBytes 100 ++ wordBytes 200
    let input := {s with executionEnv := {s.executionEnv with calldata := data}}
    let path ← expectRun "Router02 shared arithmetic and return continuation" m input .Returned (wordBytes result)
    let escapes ← Regression.Reading.trace source layout path
    assertThat "Router02 arithmetic path escaped the displayed continuation" (escapes == 0)
  let path ← expectRun "Router02 unknown selector" m (initial code) .Reverted
  let _ ← Regression.Reading.trace source layout path
  pure ()

private def reorderedDiamond (order : List Nat) : ByteArray := Id.run do
  let mut atPC := 7
  let mut labels : Array UInt8 := #[0,0,0]
  for block in order do
    labels := labels.set! block atPC.toUInt8
    atPC := atPC + (if block == 2 then 7 else 6)
  let mut code : Array UInt8 := #[0x34,0x60,labels[1]!,0x57,0x60,labels[0]!,0x56]
  for block in order do
    if block == 2 then code := code ++ #[0x5b,0x5f,0x52,0x60,32,0x5f,0xf3]
    else code := code ++ #[0x5b,0x60,(block+1).toUInt8,0x60,labels[2]!,0x56]
  return ⟨code⟩

private def testNonlocalOrder : IO Unit := do
  for order in [[0,1,2],[1,0,2],[0,2,1],[1,2,0],[2,0,1],[2,1,0]] do
    let code := reorderedDiamond order
    let (p,m) ← machineFor code
    let (src,l) ← Regression.Reading.prepareLayout p
    checkListing p
    for (value,answer) in [(0,1),(1,2)] do
      let path ← expectRun "reordered diamond" m (initial code value) .Returned (wordBytes answer)
      assertThat "reordered branch escaped" ((← Regression.Reading.trace src l path) == 0)
  let loop := bytes "60036010565b50005b600190036010565b8015600557600856"
  let (p,_) ← machineFor loop
  let (src,l) ← Regression.Reading.prepareLayout p
  let text := render p
  assertThat "noncontiguous cycle lost its backedge" (text.contains "continue loop_" && text.contains "for (;;) {")
  let init := (text.splitOn "\n").find? (·.endsWith " = 3")
  let some line := init | throw (IO.userError "missing initial loop counter")
  let counter := (line.trimAscii.toString.splitOn " = ").head!
  assertThat "nonlocal loop lost its initial value or its updating edge"
    (text.contains ("if " ++ counter ++ " != 0") && text.contains (counter ++ " = (") &&
     text.contains " - 1)" && !(text.contains " = phi("))
  let path ← execute Osaka.next (initial loop)
  assertThat "test loop never iterated" ((path.countP fun s => s.pc.toNat == 8) == 3)
  assertThat "loop occurrence skipped the exit" ((← Regression.Reading.trace src l path) == 0)
where
  checkListing p := do
    let s := render p
    assertThat "plain diamond still needs a label transfer" ((listingCounts s).printedGotos == 0)
    assertThat "diamond copied its common return" ((s.splitOn "return_bytes(").length == 2)
    assertThat "diamond lost the assignments on its two incoming edges"
      (s.contains "local1 = 1" && s.contains "local1 = 2" && s.contains "return_bytes(be32(local1))" && !(s.contains " = phi("))

private def testRevertBuffers : IO Unit := do
  -- Exercise admission and the materialization bound. Even an empty
  -- RETURNDATACOPY can fail when its source offset exceeds the buffer.
  let large : Reading.LayoutFacts.Plan := .value (.zero (.lit (UInt256.ofNat (UInt256.size-1))))
  let short : Reading.LayoutFacts.Plan := .slice large (.lit 32) (.lit 4)
  let live : Reading.LayoutFacts.Plan := .value (.source .returndata 7 (.lit 1) (.lit 0))
  let bytesOf := fun plan => (Reading.ConstantBytes.materialize? plan).map Subtype.val
  assertThat "closed byte fold materialized a huge result" (bytesOf large).isNone
  assertThat "short selected window lost its zero bytes"
    (bytesOf (.select (.lit 0) live short) == some (bytes "00000000"))
  assertThat "runtime return-data access or sampled condition became a constant"
    ((bytesOf live).isNone && (bytesOf (.select (.sampledHash 8) short live)).isNone)
  for (name,msg,pad) in [("router-ds-math-guard","ds-math-mul-overflow",(0 : UInt8)),
      ("router-codecopy-liquidity-guard","UniswapV2Library: INSUFFICIENT_LIQUIDITY",0),
      ("router-codecopy-liquidity-dirty","UniswapV2Library: INSUFFICIENT_LIQUIDITY",255)] do
    let raw ← IO.FS.readFile ("Tests/Fixtures/" ++ name ++ ".hex")
    let code := bytes raw.trimAscii.toString
    let (p,m) ← machineFor code
    let output := errorBytes msg pad
    let path ← expectRun name m (initial code) .Reverted output
    let some before := path.find? (fun s => s.isRunning && s.decodedOp == some .REVERT) |
      throw (IO.userError "missing source REVERT")
    assertThat "actual bytes did not match recovered case" (m.revertView before output == .known output.toList)
    assertThat "unexpected bytes lost" (m.revertView before (bytes "42") == .original [0x42])
    assertThat "unrelated code consumed a payload case" (m.revertView (initial .empty) output == .original output.toList)
    let img := Graph.index code (p.sourceSSA.map (·.instruction)).toList
    let some (_,f) := (MemoryPresentation.ErrorFrame.analyze img).toList.find? (fun (_,f) => f.halt == before.pc.toNat) |
      throw (IO.userError "missing source error frame")
    let entry := initial code
    let actual ← Regression.MemoryObjectReading.checkFrame p f ⟨entry.executionEnv,entry.accountMap,entry.substate,entry.gasAvailable⟩
    assertThat "frame projection dropped source bytes" (actual == output)
    let text := render p
    let exact := "revert Error(" ++ reprStr msg ++ ")"
    assertThat "dirty padding incorrectly represented as canonical bytes" (text.contains exact == (pad == 0))
    if pad != 0 then
      assertThat "dirty padding missing from byte-exact output" (text.contains "0xffffffffffffffff" && text.contains msg)
    if name == "router-codecopy-liquidity-guard" then
      -- Move the initial buffer to 60: its own ABI offset word overwrites
      -- [64,96), so the second cursor is 32. This reaches the real REVERT.
      let overlap := code.set! 1 60
      let aliasProgram := decompile fullTrace overlap
      let image := Graph.index overlap (aliasProgram.sourceSSA.map (·.instruction)).toList
      let some (_,aliasFrame) := (MemoryPresentation.ErrorFrame.analyze image).toList.head? |
        throw (IO.userError "alias fixture lost the frame")
      let unusual ← Regression.MemoryObjectReading.checkFrame aliasProgram aliasFrame
        ⟨(initial overlap).executionEnv,entry.accountMap,entry.substate,entry.gasAvailable⟩
      assertThat "overwritten cursor was replaced by the original pointer" (unusual.size == 160 &&
        (MemoryPresentation.ConstantWindow.errorString? unusual).isNone)
      let some copy := p.sourceSSA.find? (·.instruction.opcode == 0x39) | throw (IO.userError "missing CODECOPY")
      let dynamic := code.set! copy.pc 0x37
      let changed := decompile fullTrace dynamic
      let img := Graph.index dynamic (changed.sourceSSA.map (·.instruction)).toList
      assertThat "CALLDATACOPY was treated as immutable code" (MemoryPresentation.ErrorFrame.analyze img).isEmpty
      let s := initial code
      let dirty := {s with memory := ⟨(Array.replicate 288 0).set! 236 0xa5⟩, activeWords := 9}
      let changed := ⟨output.data.set! 108 0xa5⟩
      let _ ← expectRun "pre-existing padding is observable" m dirty .Reverted changed
      assertThat "fresh-memory proposal concealed dirty input" (m.revertView before changed == .original changed.toList)

private def testNumericTransfer : IO Unit := do
  let inputs := [0,1,2,31,255,256,2^255,UInt256.size-1]
  for op in [0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x0b,0x10,0x11,0x12,0x13,
      0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e] do
    for (x,i) in inputs.zipIdx do
      let y := inputs[(i+3)%inputs.length]!
      let raw := if (Word.unary op).isSome then [x] else if (Word.binary op).isSome then [x,y] else [x,y,i]
      let args := raw.map UInt256.ofNat
      let s := {initial ⟨#[op]⟩ with stack := args}
      let state := Osaka.next s
      let some result := state.stack.head? | throw (IO.userError s!"missing result for opcode {op}")
      assertThat "fold disagrees with Osaka" (state.isRunning && Word.eval op args == some result)
      for facts in [raw.map Graph.Words.one, raw.map (fun a => .interval 0 a),
          raw.map (fun a => .bits ((UInt256.size-1) ^^^ a) 0), raw.map (fun a => .congruent 32 (a%32))] do
        assertThat s!"numeric transfer excluded a concrete result for {op}"
          ((Graph.Words.transfer op facts).accepts result.toNat)

private def testGenerated : IO Unit := do
  let pool : Array UInt8 := #[0x00,0x01,0x03,0x10,0x14,0x15,0x16,0x34,0x50,0x54,0x56,0x57,0x5b,0x5f,0x60,0x80,0x90,0xfe]
  for seed in [:128] do
    let mut n := seed+1
    let mut raw := #[]
    for _ in [:3+seed%28] do
      n := (n*1664525+1013904223)%4294967296
      let byte := pool[n%pool.size]!
      raw := raw.push byte
      if byte == 0x60 then raw := raw.push (UInt8.ofNat ((n/256)%48))
    let code : ByteArray := ⟨raw⟩
    for strategy in [Structure.Strategy.dispatcher, .split] do
      let p := decompile fullTrace code (strategy := strategy)
      let some m := prepare p | throw (IO.userError s!"generated program {seed} failed admission")
      assertThat "generated image differed" (m.runtime == code && (counts p).admittedGraph)
      let s := {initial code (gas := 150) with stack := [UInt256.ofNat (seed%32),1]}
      let mut reference := s
      let mut actual := s
      for _ in [:16] do
        if reference.isDone then break
        reference := Osaka.next reference
        actual := m.step actual
        assertThat s!"generated trace diverged at seed {seed}" (sameAtStep reference actual)

def main : IO Unit := do
  Regression.Corpus.run
  testRevertBuffers
  Regression.PackedHashReading.boundaries
  testNumericTransfer
  testGenerated
  Regression.ValueFlow.run (Regression.Stackless.invocation (initial .empty))
  Regression.ReadingValueFlow.run (Regression.Stackless.invocation (initial .empty))
  Regression.ReadingLoopDemand.run
  Regression.MemoryRanges.run (Regression.Stackless.invocation (initial .empty))
  Regression.MemoryPresentation.run (Regression.Stackless.invocation (initial .empty))
  Regression.MemoryLoopRanges.run (Regression.Stackless.invocation (initial .empty))
  Regression.MemoryLiveness.run (Regression.Stackless.invocation (initial .empty))
  Regression.MemoryBuffers.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteContent.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteLoops.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteRegions.run
  Regression.BytePostLoops.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteImages.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteReadability.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteNormalization.run
  Regression.ByteWindows.run
  Regression.ByteLift.run
  Regression.ByteLiftGuards.run
  Regression.ReadableReturns.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteScalarNames.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteTextScopes.run
  Regression.ByteImageText.run
  Regression.ByteRegionReading.run
  Regression.SharedWindowText.run
  Regression.ScalarCancellation.run
  Regression.ByteWorklist.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteGuardBudget.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteRegionPhi.run
  Regression.ByteLoopFlow.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteObservedWord.run (Regression.Stackless.invocation (initial .empty))
  Regression.BytePredicates.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteCoordinates.run (Regression.Stackless.invocation (initial .empty))
  Regression.ByteCellInvariant.run (Regression.Stackless.invocation (initial .empty))
  Regression.DetachedSource.run
  Regression.CooperativeReading.run
  Regression.ResourceReading.run
  Regression.CallWindows.run (Regression.Stackless.invocation (initial .empty))
  Regression.CertifiedValues.run (Regression.Stackless.invocation (initial .empty))
  Regression.MemoryDomains.run (Regression.Stackless.invocation (initial .empty))
  Regression.MemorySSA.run (Regression.Stackless.invocation (initial .empty))
  Regression.Stackless.regressions (Regression.Stackless.invocation (initial .empty))
  Regression.analysis
  Regression.Reading.rejects
  testGraphExecution
  testBranches
  testLoopAndTransfers
  testSSAAndEffects
  testChildRollback
  testFrameHalts
  testPhysicalCode
  testAuxdata
  testEdgeArguments
  testCheckedReturnTargets
  testNonlocalOrder
  testWETH
  testSSAFormals
  testCopyTextTransport
  testRouterReading
  Regression.corpus
  IO.println "Passed guard, branch, loop, dynamic transfer, effect, SSA and byte-boundary tests."
