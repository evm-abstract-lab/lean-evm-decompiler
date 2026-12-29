import EthLibFrames
import EthLibMemory
import DecompilerBase.Osaka
import EthLib.Execution.Proofs.Evm.Instructions.LogData
import EthLib.Execution.Proofs.Evm.Interpreter
import EthLib.Execution.Evm.Call.MessageCall

/-!
What happens when LOG0 through LOG4 are forbidden by a static frame
and gas may also run out? Both engines reject the operation. One checks
for a static frame after just the base price, the other after the whole
price. This file identifies the exact interval and compares a caller's
failure flag, return bytes and remaining gas.
-/
namespace LogComparison
open EvmSemantics EvmSemantics.EVM
open EthLib.Execution.Evm
open EthLib.Base (U256)

def opcode (n : Fin 5) := UInt8.ofNat (0xa0 + n.val)

theorem decode_log : ∀ n : Fin 5, Decode.opcodeOf (opcode n) = some (.Log ⟨n⟩) ∧
    Op.ofByte .fusaka (opcode n) = some (.log n) ∧ Decompiler.pushWidth (opcode n) = 0 := by
  decide +kernel

def word (v : U256) := UInt256.ofNat v.toNat

theorem word_nat (v : U256) : (word v).toNat = v.toNat :=
  Nat.mod_eq_of_lt v.isLt

/-- The operands are present. The memory premise concerns the price of
expansion. Its contents cannot be emitted by a static instruction. -/
structure Matching (s : State) (e : Evm .fusaka Nat) (n : Fin 5)
    (start size : U256) (topics rest : List U256) : Prop where
  osaka : s.fork = .Osaka
  running : s.halt = .Running
  bytecode : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig
    s.executionEnv.fork s.executionEnv.codeAddr = false
  inside : s.pc.toNat < s.executionEnv.code.size
  op : s.executionEnv.code[s.pc.toNat]'inside = opcode n
  readOnly : s.executionEnv.permitStateMutation = false
  ethRunning : e.running = true
  clean : e.error = none
  ethStatic : e.message.isStatic = true
  code : e.code = s.executionEnv.code
  pc : e.pc = s.pc.toNat
  sameGas : e.gas = s.gasAvailable
  memory : e.memory.size = 32 * s.activeWords.toNat
  sameStack : s.stack = e.stack.val.map word
  operands : e.stack.val = start :: size :: (topics ++ rest)
  arity : topics.length = n.val

variable {s : State} {e : Evm .fusaka Nat} {n : Fin 5}
  {start size : U256} {topics rest : List U256}

def base (n : Fin 5) := 375 * (n.val + 1)

def total (s : State) (n : Fin 5) (start size : U256) :=
  Gas.logTotal s n (word start) (word size)

theorem base_le_total : base n ≤ total s n start size := by
  unfold total Gas.logTotal
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem Matching.price (h : Matching s e n start size topics rest) :
    logCost topics.length size + (extendMemory e.memory.size [(start, size)]).cost =
      total s n start size := by
  have charge : Gas.baseCost s.executionEnv.fork (.Log ⟨n⟩) = base n := rfl
  rw [h.memory, MemoryAgreement.expansion, h.arity, total, Gas.logTotal, charge]
  simp only [MemoryAgreement.touched, MachineState.memExpansionDelta, Gas.logDataCost, word_nat,
    logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
    GasCosts.OPCODE_LOG_TOPIC, base]
  omega

def rawFault (g : Nat) (n : Fin 5) : ExecutionException :=
  if base n ≤ g then .StaticModeViolation else .OutOfGas

def ethFault (s : State) (n : Fin 5) (start size : U256) : EvmError :=
  if s.gasAvailable < total s n start size then .outOfGas else .writeInStaticContext

theorem Matching.osaka_step (h : Matching s e n start size topics rest) :
    Decompiler.Osaka.next s =
      {s with halt := .Exception (rawFault s.gasAvailable n)} := by
  have decoded : s.decoded = some (.Log ⟨n⟩, none) := by
    unfold State.decoded Decode.decodeAt
    rw [dite_eq_left h.inside, h.op, (decode_log n).1, h.osaka]
    rfl
  have enoughSpace : ¬ (s.stack.length + (Operation.Log ⟨n⟩).pushArity >
      1024 + (Operation.Log ⟨n⟩).popArity) := by
    rw [h.sameStack, List.length_map]
    exact Nat.not_lt.mpr (Nat.le_trans e.stack.property (Nat.le_add_right _ _))
  have cost : Gas.baseCost s.fork (.Log ⟨n⟩) = base n := rfl
  have halted : stepFE s = .error (rawFault s.gasAvailable n) := by
    simp only [stepFE, Id.run, h.running]
    split
    · rename_i active
      rw [h.bytecode] at active
      contradiction
    · simp only [decoded, ite_eq_right enoughSpace, cost, rawFault]
      split <;> simp [stepF.log, EvmSemantics.EVM.static, h.readOnly]
  have op : s.executionEnv.code[s.pc.toNat]? = some (opcode n) := by
    rw [getElem?_pos s.executionEnv.code s.pc.toNat h.inside, h.op]
  simp [Decompiler.Osaka.next, stepF, halted, Decompiler.Osaka.padFinalPush, op,
    (decode_log n).2.2]

theorem Matching.eth_step (h : Matching s e n start size topics rest) :
    step .fusaka e = .error (ethFault s n start size) := by
  have decoded : ∃ i : e.pc < e.code.size, Op.ofByte .fusaka (e.code[e.pc]'i) = some (.log n) := by
    rw [h.code, h.pc]
    refine ⟨h.inside, ?_⟩
    rw [h.op, (decode_log n).2.1]
  obtain ⟨inside, op⟩ := decoded
  have runs : instruction (Meter := Nat) .fusaka (.log n) = some (logStep n.val) := rfl
  rw [step_of_instruction inside op runs, ← h.arity, logStep_cons h.operands]
  by_cases short : s.gasAvailable < total s n start size <;>
    simp only [h.price, h.sameGas, h.ethStatic, ethFault, GasMeter.charge, short, ite_true,
      ite_false, bind, Except.bind] <;> rfl

/-- The two complete dispatchers differ on the reason for failure in
exactly this half-open interval, including its lower endpoint. -/
theorem Matching.different (h : Matching s e n start size topics rest) :
    ((Decompiler.Osaka.next s).halt = .Exception .StaticModeViolation ∧
      step .fusaka e = .error .outOfGas) ↔
    base n ≤ s.gasAvailable ∧ s.gasAvailable < total s n start size := by
  rw [h.osaka_step, h.eth_step]
  unfold rawFault ethFault
  split <;> split <;> simp_all

theorem Matching.agree (h : Matching s e n start size topics rest) :
    ((Decompiler.Osaka.next s).halt = .Exception .OutOfGas ↔
      step .fusaka e = .error .outOfGas) ↔
    s.gasAvailable < base n ∨ total s n start size ≤ s.gasAvailable := by
  have le : base n ≤ total s n start size := base_le_total
  rw [h.osaka_step, h.eth_step]
  unfold rawFault ethFault
  split <;> split <;> simp <;> omega

/-- After a write has paid for this whole range, the only price above
the LOG base is eight units per byte. This also covers the empty range
at any offset, even beyond paid memory. -/
theorem paid_total (s : State) (n : Fin 5) (start size : U256)
    (covered : size.toNat = 0 ∨ start.toNat + size.toNat ≤ 32 * s.activeWords.toNat) :
    total s n start size = base n + 8 * size.toNat := by
  have fits : MachineState.activeWordsAfter s.activeWords.toNat start.toNat size.toNat =
      s.activeWords.toNat := by
    unfold MachineState.activeWordsAfter
    split
    · rfl
    · apply Nat.max_eq_left
      omega
  have charge : Gas.baseCost s.executionEnv.fork (.Log ⟨n⟩) = base n := rfl
  simp only [total, Gas.logTotal, charge, MachineState.memExpansionDelta, Gas.logDataCost,
    word_nat, fits, Nat.sub_self, Nat.add_zero]

/-- In particular this gives a gap of 8 for a paid MSTORE8 range and
256 for a paid MSTORE range. The topic charge moves both endpoints. -/
theorem Matching.paid_gap (h : Matching s e n start size topics rest)
    (covered : size.toNat = 0 ∨ start.toNat + size.toNat ≤ 32 * s.activeWords.toNat) :
    ((Decompiler.Osaka.next s).halt = .Exception .StaticModeViolation ∧
      step .fusaka e = .error .outOfGas) ↔
    base n ≤ s.gasAvailable ∧ s.gasAvailable < base n + 8 * size.toNat := by
  rw [h.different, paid_total _ _ _ _ covered]

theorem Matching.eth_frame (h : Matching s e n start size topics rest)
    {bound : Nat} (runner : MessageRunner .fusaka Nat bound) (within : e.gas ≤ bound) :
    runFrame (step .fusaka) (step_decreases .fusaka) bound runner e within =
      .ok (exceptionalHalt e (ethFault s n start size)) := by
  apply runFrame_of_step_eq_error h.ethRunning h.eth_step
  unfold ethFault
  split <;> rfl

private theorem return_error (e caller : Evm .fusaka Nat) (fault : EvmError)
    (room : caller.stack.val.length < STACK_LIMIT) (newAccount : Nat) (offset count : U256) :
    ∃ after, resumeCall .fusaka caller newAccount offset count
        (rollbackOnError caller.state (exceptionalHalt e fault)) = .ok after ∧
      after.stack.val = 0 :: caller.stack.val ∧
      after.returnData = ByteArray.empty ∧ after.gas = caller.gas := by
  have space := Nat.ne_of_lt room
  simp [resumeCall, incorporateChild, rollbackOnError, exceptionalHalt, refillStateGas, GasMeter.refill,
    GasMeter.absorb, GasMeter.exhaust, GasMeter.rollback, pushWord, Stack.push, space, advance,
    bind, Except.bind, pure, Except.pure]

/-- Both ordinary CALL continuations receive a zero success flag, no
return bytes and no gas from the child, even in the disagreement interval.
No equality of caller heaps or accounts is needed for these fields. -/
theorem Matching.resume (h : Matching s e n start size topics rest)
    {bound : Nat} (runner : MessageRunner .fusaka Nat bound) (within : e.gas ≤ bound)
    {parent : Frame} {frames : List Frame} (calls : s.callStack = parent :: frames)
    (ordinary : parent.createAddr = none)
    (caller : Evm .fusaka Nat) (room : caller.stack.val.length < STACK_LIMIT)
    (newAccount : Nat) (offset count : U256) :
    ∃ child after, runFrame (step .fusaka) (step_decreases .fusaka) bound runner e within =
        .ok child ∧
      child.error = some (ethFault s n start size) ∧ child.gas = 0 ∧
      (Decompiler.Osaka.next s).gasAvailable = s.gasAvailable ∧
      resumeCall .fusaka caller newAccount offset count (rollbackOnError caller.state child) =
        .ok after ∧
      (Decompiler.Osaka.next (Decompiler.Osaka.next s)).stack = 0 :: parent.stack ∧
      after.stack.val = 0 :: caller.stack.val ∧
      (Decompiler.Osaka.next (Decompiler.Osaka.next s)).returnData = ByteArray.empty ∧
      after.returnData = ByteArray.empty ∧
      (Decompiler.Osaka.next (Decompiler.Osaka.next s)).gasAvailable = parent.gasAvailable ∧
      after.gas = caller.gas := by
  obtain ⟨after, returned, flag, empty, gas⟩ :=
    return_error e caller (ethFault s n start size) room newAccount offset count
  refine ⟨_, after, h.eth_frame runner within, rfl, rfl, ?_, returned, ?_, flag, ?_, empty, ?_, gas⟩
  · rw [h.osaka_step]
  all_goals
    have op : s.executionEnv.code[s.pc.toNat]? = some (opcode n) := by
      rw [getElem?_pos s.executionEnv.code s.pc.toNat h.inside, h.op]
    rw [h.osaka_step]
    simp [Decompiler.Osaka.next, stepF, stepFE, calls, State.resumeByHalt, ordinary,
      Decompiler.Osaka.padFinalPush, State.isRunning, Id.run, op] <;> rfl

/-- The premises have witnesses at every gas balance and for every LOG
arity, stack suffix and paid memory image fitting the two representations.
This constructs aligned in-frame states, with no transaction reachability
claim. -/
theorem framePair (n : Fin 5) (start size : U256) (topics rest : List U256)
    (arity : topics.length = n.val) (space : (start :: size :: (topics ++ rest)).length ≤ STACK_LIMIT)
    (gas kept : Nat) (mem : ByteArray) (w : UInt256) (paid : mem.size = 32 * w.toNat) :
    ∃ (s : State) (e : Evm .fusaka Nat) (parent : Frame) (caller : Evm .fusaka Nat),
      Matching s e n start size topics rest ∧ s.gasAvailable = gas ∧
      s.callStack = [parent] ∧ parent.createAddr = none ∧ parent.gasAvailable = kept ∧
      caller.gas = kept ∧ caller.stack.val.length < STACK_LIMIT ∧
      s.activeWords = w ∧ s.memory = mem ∧ e.memory = mem := by
  obtain ⟨_, raw, _, outer, _⟩ := FrameComparison.frame_pair_exists kept
  let code : ByteArray := ⟨#[opcode n]⟩
  let args : Stack := ⟨start :: size :: (topics ++ rest), space⟩
  let parent : Frame := { (default : Frame) with
    gasAvailable := kept, stack := [], createAddr := none }
  let s : State := { (default : State) with
    executionEnv := { (default : ExecutionEnv) with
      address := 90, codeAddr := 90, code, depth := 1, fork := .Osaka,
      precompileConfig := {}, permitStateMutation := false }
    gasAvailable := gas, halt := .Running, pc := 0, activeWords := w, memory := mem,
    stack := args.val.map word, callStack := [parent] }
  let e := {raw with
    code, pc := 0, stack := args, gas, memory := mem, running := true, error := none,
    message := {raw.message with isStatic := true, code, gas} }
  let caller := {outer with stack := .empty, gas := kept}
  refine ⟨s, e, parent, caller, ?_, rfl, rfl, rfl, rfl, rfl, Nat.zero_lt_succ 1023, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, Nat.zero_lt_succ 0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, paid,
    rfl, rfl, arity⟩

/-- A byte range at 97 of length 32 fits in five paid words. At LOG0
entry the two cutoffs are 375 and 631. A preceding code prefix costing
29 gas puts these at 404 and 660 at message entry. -/
theorem log0_gap (g : Nat) :
    ∃ (s : State) (e : Evm .fusaka Nat),
      Matching s e 0 97 32 [] [] ∧ s.gasAvailable = g ∧ s.activeWords = 5 ∧
      ((Decompiler.Osaka.next s).halt = .Exception .StaticModeViolation ∧
        step .fusaka e = .error .outOfGas ↔ 375 ≤ g ∧ g < 631) := by
  let bytes : ByteArray := ⟨Array.replicate 160 0⟩
  obtain ⟨s, e, _, _, h, gas, _, _, _, _, _, words, _, _⟩ :=
    framePair 0 97 32 [] [] rfl (by decide) g 0 bytes 5 (by decide +kernel)
  refine ⟨s, e, h, gas, words, ?_⟩
  have fits : (97 : U256).toNat + (32 : U256).toNat ≤ 32 * s.activeWords.toNat := by
    rw [words]
    decide +kernel
  rw [h.paid_gap (.inr fits), gas]
  rfl

run_cmd do
  for name in [``decode_log, ``Matching.price, ``Matching.osaka_step, ``Matching.eth_step,
               ``Matching.different, ``Matching.agree, ``paid_total, ``Matching.paid_gap,
               ``Matching.eth_frame, ``Matching.resume,
               ``framePair, ``log0_gap] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        Lean.throwError m!"{name} uses unapproved axiom {ax}"
    Lean.logInfo m!"{name}  {deps.toList}"

end LogComparison
