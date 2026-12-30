import Lean.Elab.Command
import Lean.Util.CollectAxioms
import EvmSemantics.EVM.StepF
import EthLib.Execution.Evm.Instructions.StackOnly
import EthLib.Execution.Proofs.Evm.Interpreter
import EthLib.Execution.Evm.Call.MessageCall

/-!
PUSH0 with one unit of gas in an ordinary child frame.
EthLib calls the Fulu / Osaka fork combination `fusaka`.
The comparison covers gas at two precise points, the CALL failure flag and the
return data. It makes no claim about equality of whole states or transactions.
-/
namespace FrameComparison
open EvmSemantics EvmSemantics.EVM
open EthLib.Execution.Evm

/-- A running Osaka bytecode frame with room to push and one gas left. -/
structure Push0Frame (s : State) : Prop where
  osaka : s.fork = .Osaka
  running : s.halt = .Running
  bytecode : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig
    s.executionEnv.fork s.executionEnv.codeAddr = false
  inBounds : s.pc.toNat < s.executionEnv.code.size
  opcode : s.executionEnv.code[s.pc.toNat]'inBounds = 0x5f
  room : s.stack.length < 1024
  gas : s.gasAvailable = 1

theorem Push0Frame.decoded {s : State} (h : Push0Frame s) :
    ∃ imm, s.decoded = some (.Push ⟨0⟩, imm) := by
  unfold State.decoded Decode.decodeAt
  rw [dite_eq_left h.inBounds, h.opcode, h.osaka]
  exact ⟨_, rfl⟩

theorem Push0Frame.fails {s : State} (h : Push0Frame s) :
    stepFE s = .error .OutOfGas := by
  obtain ⟨imm, decoded⟩ := h.decoded
  have space : ¬(s.stack.length + (Operation.Push ⟨0⟩).pushArity >
      1024 + (Operation.Push ⟨0⟩).popArity) := by
    change ¬(s.stack.length + 1 > 1024 + 0)
    exact Nat.not_lt.mpr h.room
  have short : ¬Gas.baseCost s.fork (.Push ⟨0⟩) ≤ s.gasAvailable := by
    rw [h.gas, h.osaka]
    decide
  simp only [stepFE, Id.run, h.running]
  split
  · rename_i active
    rw [h.bytecode] at active
    contradiction
  · simp only [decoded, ite_eq_right space, dite_eq_right short]

theorem Push0Frame.halted {s : State} (h : Push0Frame s) :
    stepF s = {s with halt := .Exception .OutOfGas} := by
  rw [stepF, h.fails]

theorem Push0Frame.returned {s : State} (h : Push0Frame s)
    {parent : Frame} {rest : List Frame} (calls : s.callStack = parent :: rest)
    (ordinary : parent.createAddr = none) :
    stepF (stepF s) = (stepF s).resumeException parent rest := by
  rw [h.halted]
  simp only [stepF, stepFE, Id.run, calls, State.resumeByHalt, ordinary]

theorem eth_push0 (e : Evm .fusaka Nat) (gas : e.gas = 1) :
    pushN 0 e = .error .outOfGas := by
  unfold pushN chargeGas
  rw [gas]
  rfl

theorem eth_halt (e : Evm .fusaka Nat) :
    (exceptionalHalt e .outOfGas).gas = 0 ∧
    (exceptionalHalt e .outOfGas).error = some .outOfGas ∧
    (exceptionalHalt e .outOfGas).output = ByteArray.empty ∧
    (exceptionalHalt e .outOfGas).running = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both frames point to the same code byte with the same gas. No equality
of unrelated stack, account or memory data is required for this gas check. -/
structure MatchingFrames (s : State) (e : Evm .fusaka Nat) : Prop extends Push0Frame s where
  ethRunning : e.running = true
  code : e.code = s.executionEnv.code
  pc : e.pc = s.pc.toNat
  sameGas : e.gas = s.gasAvailable

variable {s : State} {e : Evm .fusaka Nat}

theorem MatchingFrames.eth_decoded (h : MatchingFrames s e) :
    ∃ i : e.pc < e.code.size, Op.ofByte .fusaka (e.code[e.pc]'i) = some (.push 0) := by
  rw [h.code, h.pc]
  refine ⟨h.inBounds, ?_⟩
  rw [h.opcode]
  rfl

theorem MatchingFrames.eth_instruction (h : MatchingFrames s e) :
    pushN 0 e = .error .outOfGas :=
  eth_push0 e (h.sameGas.trans h.gas)

/-- The current model resumes the CALL-family parent with a zero flag,
empty return data and exactly the gas it held while its child ran. -/
theorem Push0Frame.caller (h : Push0Frame s)
    {parent : Frame} {rest : List Frame} (calls : s.callStack = parent :: rest)
    (ordinary : parent.createAddr = none) :
    (stepF (stepF s)).stack = 0 :: parent.stack ∧
    (stepF (stepF s)).returnData = ByteArray.empty ∧
    (stepF (stepF s)).gasAvailable = parent.gasAvailable := by
  rw [h.returned calls ordinary]
  exact ⟨rfl, rfl, rfl⟩

/-- EthLib decodes the same byte, then executes its actual instruction. -/
theorem MatchingFrames.eth_step (h : MatchingFrames s e) :
    step .fusaka e = .error .outOfGas := by
  obtain ⟨inside, op⟩ := h.eth_decoded
  have runs : instruction (Meter := Nat) .fusaka (.push 0) = some (pushN 0) := rfl
  rw [step_of_instruction inside op runs, h.eth_instruction]
  rfl

/-- This one instruction ends the EthLib frame for every permitted gas bound
and every runner for nested messages. No nested message runs in this case. -/
theorem MatchingFrames.eth_frame (h : MatchingFrames s e)
    {bound : Nat} (runner : MessageRunner .fusaka Nat bound) (within : e.gas ≤ bound) :
    runFrame (step .fusaka) (step_decreases .fusaka) bound runner e within =
      .ok (exceptionalHalt e .outOfGas) :=
  runFrame_of_step_eq_error h.ethRunning h.eth_step rfl

/-- After message rollback the EthLib CALL continuation succeeds with a failure flag, empty data
and the caller's suspended gas balance, for every output window. -/
theorem eth_resume (e caller : Evm .fusaka Nat)
    (room : caller.stack.val.length < STACK_LIMIT)
    (newAccount : Nat) (offset size : EthLib.Base.U256) :
    ∃ after, resumeCall .fusaka caller newAccount offset size
        (rollbackOnError caller.state (exceptionalHalt e .outOfGas)) = .ok after ∧
      after.stack.val = 0 :: caller.stack.val ∧
      after.returnData = ByteArray.empty ∧ after.gas = caller.gas := by
  have space := Nat.ne_of_lt room
  simp [resumeCall, incorporateChild, rollbackOnError, exceptionalHalt, refillStateGas, GasMeter.refill,
    GasMeter.absorb, GasMeter.exhaust, pushWord, Stack.push, space, advance,
    bind, Except.bind, pure, Except.pure]

/-- Both bytecode steps fail from one gas. The halted child fields read one
and zero. Neither CALL continuation credits the child gas. The failure flags
and empty return data also agree. This compares these fields only. -/
theorem push0_comparison (h : MatchingFrames s e)
    {bound : Nat} (runner : MessageRunner .fusaka Nat bound) (within : e.gas ≤ bound)
    {parent : Frame} {rest : List Frame} (calls : s.callStack = parent :: rest)
    (ordinary : parent.createAddr = none)
    (caller : Evm .fusaka Nat) (room : caller.stack.val.length < STACK_LIMIT)
    (newAccount : Nat) (offset size : EthLib.Base.U256) :
    (stepF s).halt = .Exception .OutOfGas ∧
    step .fusaka e = .error .outOfGas ∧
    ∃ child after,
      runFrame (step .fusaka) (step_decreases .fusaka) bound runner e within = .ok child ∧
      child.error = some .outOfGas ∧ child.running = false ∧
      ((stepF s).gasAvailable, child.gas) = (1, 0) ∧
      resumeCall .fusaka caller newAccount offset size (rollbackOnError caller.state child) =
        .ok after ∧
      (stepF (stepF s)).gasAvailable = parent.gasAvailable ∧ after.gas = caller.gas ∧
      (stepF (stepF s)).stack = 0 :: parent.stack ∧ after.stack.val = 0 :: caller.stack.val ∧
      (stepF (stepF s)).returnData = ByteArray.empty ∧ after.returnData = ByteArray.empty := by
  obtain ⟨flag, empty, gas⟩ := h.toPush0Frame.caller calls ordinary
  obtain ⟨after, resumed, flag', empty', gas'⟩ := eth_resume e caller room newAccount offset size
  obtain ⟨spent, error, _, stopped⟩ := eth_halt e
  refine ⟨?_, h.eth_step, _, after, h.eth_frame runner within, error, stopped, ?_,
    resumed, gas, gas', flag, flag', empty, empty'⟩
  · rw [h.toPush0Frame.halted]
  · rw [h.toPush0Frame.halted, spent]
    exact congrArg (fun n => (n, 0)) h.gas

/-- At message entry with no value transfer and no active precompile, the
actual EthLib message runner gives exactly the rolled-back frame above. -/
theorem eth_message (msg : Message .fusaka) (state : EthLib.Execution.State.TransactionState)
    (sub : EthLib.Execution.Evm.Substate)
    (noTransfer : ¬(msg.shouldTransferValue = true ∧ msg.value ≠ 0))
    (ordinary : precompileAddress .fusaka msg = none)
    (h : MatchingFrames s (startFrame msg state sub msg.gas)) :
    Subtype.val <$> processMessage .fusaka msg state sub msg.gas (Nat.le_refl _) =
      .ok (rollbackOnError state (exceptionalHalt (startFrame msg state sub msg.gas) .outOfGas)) := by
  unfold processMessage
  rw [processMessageWith]
  have entered : startState .fusaka msg state = state := rfl
  simp only [entered, ite_eq_right noTransfer, ordinary,
    bind, Except.bind, pure, Except.pure]
  rw [runFrameWith, dite_eq_left (by rfl)]
  split <;> rename_i outcome <;> rw [h.eth_step] at outcome <;> cases outcome
  rfl

/-- Specialization to the message runner of a non-creating call that does
not transfer ether. The caller resumes from the actual returned child. -/
theorem push0_message_comparison (caller : Evm .fusaka Nat) (msg : Message .fusaka)
    (h : MatchingFrames s (startFrame msg caller.state caller.substate.child msg.gas))
    (noTransfer : ¬(msg.shouldTransferValue = true ∧ msg.value ≠ 0))
    (bytecode : precompileAddress .fusaka msg = none)
    {parent : Frame} {rest : List Frame} (calls : s.callStack = parent :: rest)
    (ordinary : parent.createAddr = none) (room : caller.stack.val.length < STACK_LIMIT)
    (newAccount : Nat) (offset size : EthLib.Base.U256) :
    ∃ child after,
      Subtype.val <$> processMessage .fusaka msg caller.state caller.substate.child
        msg.gas (Nat.le_refl _) = .ok child ∧
      (stepF s).halt = .Exception .OutOfGas ∧ child.error = some .outOfGas ∧
      ((stepF s).gasAvailable, child.gas) = (1, 0) ∧
      resumeCall .fusaka caller newAccount offset size child = .ok after ∧
      (stepF (stepF s)).gasAvailable = parent.gasAvailable ∧ after.gas = caller.gas ∧
      (stepF (stepF s)).stack = 0 :: parent.stack ∧ after.stack.val = 0 :: caller.stack.val ∧
      (stepF (stepF s)).returnData = ByteArray.empty ∧ after.returnData = ByteArray.empty := by
  have finished := eth_message msg caller.state caller.substate.child noTransfer bytecode h
  obtain ⟨flag, empty, gas⟩ := h.toPush0Frame.caller calls ordinary
  obtain ⟨after, resumed, flag', empty', gas'⟩ := eth_resume
    (startFrame msg caller.state caller.substate.child msg.gas) caller room newAccount offset size
  refine ⟨_, after, finished, ?_, rfl, ?_, resumed, gas, gas', flag, flag', empty, empty'⟩
  · rw [h.toPush0Frame.halted]
  · rw [h.toPush0Frame.halted]
    exact congrArg (fun n => (n, 0)) h.gas

/-- A pair of states satisfying the local hypotheses for any caller balance.
This witnesses consistency of the hypotheses. It does not assert reachability from a transaction. -/
theorem frame_pair_exists (g : Nat) :
    ∃ (s : State) (e : Evm .fusaka Nat) (parent : Frame) (caller : Evm .fusaka Nat),
      MatchingFrames s e ∧ s.callStack = [parent] ∧ parent.createAddr = none ∧
      parent.gasAvailable = g ∧ caller.gas = parent.gasAvailable ∧
      caller.stack.val.length < STACK_LIMIT ∧
      e = startFrame e.message caller.state caller.substate.child e.message.gas ∧
      e.message.target.isSome = true ∧ e.message.shouldTransferValue = false ∧
      precompileAddress .fusaka e.message = none := by
  let code : ByteArray := ⟨#[0x5f]⟩
  let parent : Frame := { (default : Frame) with gasAvailable := g, createAddr := none }
  let s : State := { (default : State) with
    executionEnv := { (default : ExecutionEnv) with
      address := 90, codeAddr := 90, code, depth := 1, fork := .Osaka,
      precompileConfig := {} }
    gasAvailable := 1, halt := .Running, pc := 0, stack := [], callStack := [parent] }
  let a := EthLib.Base.Address.ofNat 90
  let msg : Message .fusaka := {
    blockEnv := {
      chainId := 1, coinbase := default, number := 0, gasLimit := 30000000,
      timestamp := 0, difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => 0,
      prevRandao := fun _ => default, excessBlobGas := fun _ => 0,
      parentBeaconBlockRoot := fun _ => default, slotNumber := fun _ => 0 }
    txEnv := { origin := default, gasPrice := 0, blobVersionedHashes := fun _ => [] }
    caller := default, target := some a, currentTarget := a, value := 0, calldata := .empty,
    codeAddress := some a, code, depth := 1, gas := 1,
    shouldTransferValue := false, isStatic := false, disablePrecompiles := false }
  let snapshot : EthLib.Execution.State.TransactionState :=
    .ofBlock ⟨⟨∅, ∅, ∅⟩, ∅, ∅, ∅, ∅⟩
  let caller := startFrame {msg with depth := 0, gas := g} snapshot .empty g
  let e := startFrame msg caller.state caller.substate.child msg.gas
  refine ⟨s, e, parent, caller, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, Nat.zero_lt_succ 0, rfl, Nat.zero_lt_succ 1023, rfl⟩, rfl, rfl, rfl, rfl⟩
  · exact Nat.zero_lt_succ 1023

/-- An unconditional witness for every caller balance. Looking only at
    remaining gas in the failed child distinguishes the two machines.
    Reading the resumed parent's gas and failure flag does not. -/
theorem raw_gas_differs (g : Nat) :
    ∃ (s : State) (caller : Evm .fusaka Nat) (msg : Message .fusaka) (child after : Evm .fusaka Nat),
      MatchingFrames s (startFrame msg caller.state caller.substate.child msg.gas) ∧
      caller.gas = g ∧
      Subtype.val <$> processMessage .fusaka msg caller.state caller.substate.child
        msg.gas (Nat.le_refl _) = .ok child ∧
      (stepF s).halt = .Exception .OutOfGas ∧ child.error = some .outOfGas ∧
      (stepF s).gasAvailable ≠ child.gas ∧
      resumeCall .fusaka caller 0 0 0 child = .ok after ∧
      (stepF (stepF s)).gasAvailable = g ∧ after.gas = g ∧
      (stepF (stepF s)).stack.head? = some 0 ∧ after.stack.val.head? = some 0 ∧
      (stepF (stepF s)).returnData = .empty ∧ after.returnData = .empty := by
  obtain ⟨s, e, parent, caller, h, calls, ordinary, gas, equal, room, start, _, noValue,
    bytecode⟩ := frame_pair_exists g
  have matching : MatchingFrames s
      (startFrame e.message caller.state caller.substate.child e.message.gas) :=
    by rw [← start]; exact h
  have noTransfer : ¬(e.message.shouldTransferValue = true ∧ e.message.value ≠ 0) := by
    simp only [noValue, Bool.false_eq_true, false_and, not_false_eq_true]
  obtain ⟨child, after, run, low, high, raw, resumed, a, b, first, second, other⟩ :=
    push0_message_comparison caller e.message matching noTransfer bytecode calls ordinary room 0 0 0
  refine ⟨s, caller, e.message, child, after, matching, equal.trans gas, run, low, high, ?_,
    resumed, a.trans gas, b.trans (equal.trans gas), ?_, ?_, other⟩
  · obtain ⟨one, zero⟩ := Prod.mk.inj raw
    rw [one, zero]
    decide
  · rw [first]; rfl
  · rw [second]; rfl

run_cmd do
  for name in [``raw_gas_differs,
               ``push0_comparison,
               ``push0_message_comparison,
               ``frame_pair_exists] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        Lean.throwError m!"{name} uses unapproved axiom {ax}"
    Lean.logInfo m!"{name}  {deps.toList}"

end FrameComparison
