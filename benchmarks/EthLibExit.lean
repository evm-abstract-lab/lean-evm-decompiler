import EthLibResume
import EthLibFrames
import EthLib.Execution.Proofs.Evm.Interpreter
import Decompiler.Proof.Bytes

/-!
Ordinary RETURN and REVERT child executions. Compare actual instruction
decoding, memory expansion, output and the step back to the caller.
-/
namespace CallAgreement
open EvmSemantics EvmSemantics.EVM
open EthLib.Execution.Evm
open EthLib.Base (U256)

/-- The reference reads padded bytes from the original array. EthLib first
    extends the paid buffer, then slices. Both may initially have different
    amounts of trailing zero padding. -/
theorem outputBytes (left right : ByteArray) (p n : U256) (w : Nat)
    (bytes : SameMemory left right) (aligned : right.size = 32 * w) :
    let extra := (extendMemory right.size [(p,n)]).expandBy
    MachineState.readPadded left p.toNat n.toNat =
      memoryReadBytes (memoryExtend right extra) p.toNat n.toNat := by
  dsimp only
  let extra := (extendMemory right.size [(p,n)]).expandBy
  rw [memoryReadBytes]
  split
  · rename_i empty
    exact Decompiler.Proof.Memory.bytes_ext (by simp [empty]) fun i bound => by
      simp [empty] at bound
  rename_i nonempty
  have room : p.toNat + n.toNat ≤ (memoryExtend right extra).size :=
    MemoryAgreement.windowCovered right p n w aligned nonempty
  have width : ((memoryExtend right extra).extract p.toNat (p.toNat + n.toNat)).size =
      n.toNat := by rw [ByteArray.size_extract]; omega
  apply Decompiler.Proof.Memory.bytes_ext ((Decompiler.Proof.Memory.read_size ..).trans width.symm)
  intro i bound
  rw [Decompiler.Proof.Memory.read_size] at bound
  rw [Decompiler.Proof.Memory.read_byte _ _ _ _ bound, bytes,
    ← MemoryAgreement.zeroGrowth _ extra, getElem?_pos _ _ (by omega),
    getElem?_pos _ _ (by rw [width]; exact bound), Option.getD_some, Option.getD_some,
    ByteArray.getElem_extract]

private theorem memoryCost (p n : U256) (w : Nat) :
    (extendMemory (32 * w) [(p,n)]).cost =
      MachineState.memExpansionDelta w p.toNat n.toNat := by
  rw [MemoryAgreement.expansion]
  rfl

private theorem ethHalt (e : Evm .fusaka Nat) (p n : U256)
    (xs : List U256) (stack : e.stack.val = p :: n :: xs) :
    let growth := extendMemory e.memory.size [(p,n)]
    if growth.cost ≤ e.gas then
      ∃ after, haltWithOutput e = .ok after ∧ after.running = false ∧
        after.error = e.error ∧ after.gas = e.gas - growth.cost ∧
        after.output = memoryReadBytes (memoryExtend e.memory growth.expandBy) p.toNat n.toNat
    else haltWithOutput e = .error .outOfGas := by
  cases e with
  | mk pc stk =>
    rcases stk with ⟨list, bound⟩
    change list = _ at stack
    subst list
    dsimp only
    split
    · rename_i paid
      simp [haltWithOutput, popWord, Stack.pop, chargeGasAndMemory, chargeGas, GasMeter.charge,
        Nat.not_lt.mpr paid, bind, Except.bind, pure, Except.pure]
    · rename_i short
      simp [haltWithOutput, popWord, Stack.pop, chargeGasAndMemory, chargeGas, GasMeter.charge,
        Nat.lt_of_not_ge short, bind, Except.bind, pure, Except.pure]

/-- Matching frames just before an ordinary RETURN or REVERT, with a
    common stack. This includes underflow at depths zero and one. -/
structure AtExit (s : State) (e : Evm .fusaka Nat) (undo : Bool) : Prop where
  osaka : s.fork = .Osaka
  live : s.halt = .Running
  bytecode : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig
    s.executionEnv.fork s.executionEnv.codeAddr = false
  inside : s.pc.toNat < s.executionEnv.code.size
  op : s.executionEnv.code[s.pc.toNat]'inside = (if undo then 0xfd else 0xf3)
  stack : s.stack.map UInt256.toNat = e.stack.val.map (·.toNat)
  liveEth : e.running = true
  validEth : e.error = none
  code : e.code = s.executionEnv.code
  pc : e.pc = s.pc.toNat
  gas : e.gas = s.gasAvailable
  memory : SameMemory s.memory e.memory
  words : e.memory.size = 32 * s.activeWords.toNat

variable {s : State} {e : Evm .fusaka Nat} {undo : Bool} {p n : U256}

private theorem AtExit.height (h : AtExit s e undo) : s.stack.length ≤ 1024 := by
  have len := congrArg List.length h.stack
  simp only [List.length_map] at len
  rw [len]
  exact e.stack.property

private theorem AtExit.lift (h : AtExit s e undo) :
    s.decoded = some (.System (if undo then .REVERT else .RETURN), none) := by
  unfold State.decoded Decode.decodeAt
  rw [dite_eq_left h.inside, h.op, h.osaka]
  cases undo <;> rfl

private theorem AtExit.opcode (h : AtExit s e undo) :
    step .fusaka e = .next <$> (if undo then revertStep e else returnStep e) := by
  have input : ∃ i : e.pc < e.code.size,
      Op.ofByte .fusaka (e.code[e.pc]'i) = some (if undo then .revert else .«return») := by
    rw [h.code, h.pc]
    refine ⟨h.inside, ?_⟩
    rw [h.op]
    cases undo <;> rfl
  obtain ⟨i, r⟩ := input
  cases undo
  · exact step_of_instruction i r (run := returnStep) rfl
  · exact step_of_instruction i r (run := revertStep) rfl

private theorem AtExit.eth (h : AtExit s e undo)
    (operands : ∃ rest, e.stack.val = p :: n :: rest) {bound : Nat}
    (runner : MessageRunner .fusaka Nat bound) (within : e.gas ≤ bound) :
    let fee := MachineState.memExpansionDelta s.activeWords.toNat p.toNat n.toNat
    ∃ child, runFrame (step .fusaka) (step_decreases .fusaka) bound runner e within =
      .ok child ∧ child.running = false ∧
      if fee ≤ s.gasAvailable then
        child.gas = s.gasAvailable - fee ∧
        child.output = MachineState.readPadded s.memory p.toNat n.toNat ∧
        child.error = (if undo then some .revert else none)
      else child = exceptionalHalt e .outOfGas := by
  obtain ⟨xs, stack⟩ := operands
  have result := ethHalt e p n xs stack
  have price : (extendMemory e.memory.size [(p,n)]).cost =
      MachineState.memExpansionDelta s.activeWords.toNat p.toNat n.toNat := by
    rw [h.words, memoryCost]
  dsimp only at result ⊢
  rw [price, h.gas] at result
  split at result
  · rename_i paid
    obtain ⟨z, executed, stop, status, gas, output⟩ := result
    let child := if undo then {z with error := some EvmError.revert} else z
    have next : step .fusaka e = .ok (.next child) := by
      rw [h.opcode]
      cases undo <;> simp [child, revertStep, returnStep, executed] <;> rfl
    have done : child.running = false := by cases undo <;> exact stop
    refine ⟨child, ?_, done, ?_⟩
    · rw [runFrame_of_step_eq_next h.liveEth next, runFrame_of_running_eq_false done]
    · rw [ite_eq_left paid, outputBytes _ _ _ _ _ h.memory h.words]
      exact ⟨by cases undo <;> exact gas, by cases undo <;> exact output,
        by cases undo; exact status.trans h.validEth; rfl⟩
  · rename_i short
    have failed : step .fusaka e = .error .outOfGas := by
      rw [h.opcode]
      cases undo <;> simp [revertStep, returnStep, result] <;> rfl
    exact ⟨_, runFrame_of_step_eq_error h.liveEth failed rfl, rfl, by rw [ite_eq_right short]⟩

private theorem AtExit.system (h : AtExit s e undo) :
    stepFE s = stepF.system s s (if undo then .REVERT else .RETURN) := by
  let op := Operation.System (if undo then .REVERT else .RETURN)
  have space : ¬ (s.stack.length + op.pushArity > 1024 + op.popArity) := by
    have cap := h.height
    cases undo <;> change ¬ (s.stack.length + 0 > 1024 + 2) <;> omega
  have cost : Gas.baseCost s.fork op = 0 := by
    rw [h.osaka]
    cases undo <;> rfl
  have paid : Gas.baseCost s.fork op ≤ s.gasAvailable := by rw [cost]; exact Nat.zero_le _
  have same : s.consumeGas _ paid = s := by simp [State.consumeGas, cost]
  simp only [stepFE, Id.run, h.live]
  split
  · rename_i active
    rw [h.bytecode] at active
    contradiction
  · simp only [h.lift]
    rw [ite_eq_right space, dite_eq_left paid, same]

private theorem AtExit.pad (h : AtExit s e undo) (z : State) : Decompiler.Osaka.padFinalPush s z = z := by
  have read := getElem?_pos s.executionEnv.code s.pc.toNat h.inside
  rw [h.op] at read
  cases undo <;> simp [Decompiler.Osaka.padFinalPush, read, Decompiler.pushWidth]

private theorem AtExit.osakaExit (h : AtExit s e undo)
    (operands : ∃ a b rest, s.stack = a :: b :: rest ∧ a.toNat = p.toNat ∧ b.toNat = n.toNat) :
    let fee := MachineState.memExpansionDelta s.activeWords.toNat p.toNat n.toNat
    let a := Decompiler.Osaka.next s
    a.callStack = s.callStack ∧
    if fee ≤ s.gasAvailable then
      a.gasAvailable = s.gasAvailable - fee ∧
      a.hReturn = MachineState.readPadded s.memory p.toNat n.toNat ∧
      a.halt = (if undo then .Reverted else .Returned)
    else a.halt = .Exception .OutOfGas ∧ a.gasAvailable = s.gasAvailable := by
  obtain ⟨a, b, rest, stack, off, len⟩ := operands
  dsimp only
  rw [Decompiler.Osaka.next, h.pad, stepF, h.system, ← off, ← len]
  by_cases paid : s.canExpandMemory a.toNat b.toNat
  · rw [ite_eq_left paid]
    cases undo <;> simp only [Bool.false_eq_true, ite_false, ite_true, stepF.system, stack, chargeMem,
      dite_eq_left paid] <;> exact ⟨rfl, rfl, trivial, trivial⟩
  · rw [ite_eq_right paid]
    cases undo <;> simp only [Bool.false_eq_true, ite_false, ite_true, stepF.system, stack, chargeMem,
      dite_eq_right paid] <;> exact ⟨trivial, trivial, trivial⟩

/-- Distinguish REVERT from a fault while executing it. The raw child gas
    readings on a fault intentionally differ when any gas was left. -/
def ExitKind (s a : State) (child : Evm .fusaka Nat) (undo : Bool) : Prop :=
  match a.halt with
  | .Returned => undo = false ∧ child.error = none
  | .Reverted => undo = true ∧ child.error = some .revert
  | .Exception .OutOfGas =>
    child.error = some .outOfGas ∧ a.gasAvailable = s.gasAvailable ∧ child.gas = 0
  | .Exception .StackUnderflow =>
    child.error = some .stackUnderflow ∧ a.gasAvailable = s.gasAvailable ∧ child.gas = 0
  | _ => False

private theorem AtExit.twoWords (h : AtExit s e undo)
    (left : ∃ a b rest, s.stack = a :: b :: rest ∧ a.toNat = p.toNat ∧ b.toNat = n.toNat)
    (right : ∃ rest, e.stack.val = p :: n :: rest) {bound : Nat}
    (runner : MessageRunner .fusaka Nat bound) (within : e.gas ≤ bound) :
    let a := Decompiler.Osaka.next s
    a.callStack = s.callStack ∧
    ∃ child, runFrame (step .fusaka) (step_decreases .fusaka) bound runner e within =
      .ok child ∧ child.running = false ∧ Children a child ∧ ExitKind s a child undo := by
  obtain ⟨child, run, stopped, result⟩ := h.eth right runner within
  obtain ⟨stack, halt⟩ := h.osakaExit left
  refine ⟨stack, child, run, stopped, ?_⟩
  split at result
  · rename_i paid
    rw [ite_eq_left paid] at halt
    obtain ⟨cg, cd, cr⟩ := result
    obtain ⟨sg, sd, sr⟩ := halt
    rw [Children, ExitKind, sr]
    cases undo <;> exact ⟨⟨cr, sg.trans cg.symm, sd.trans cd.symm⟩, rfl, cr⟩
  · rename_i short
    rw [ite_eq_right short] at halt
    rw [Children, ExitKind, halt.1, result]
    exact ⟨⟨e, .outOfGas, by decide, rfl⟩, rfl, halt.2, rfl⟩

private theorem shortHalt (e : Evm .fusaka Nat) (short : e.stack.val.length < 2) :
    haltWithOutput e = .error .stackUnderflow := by
  cases e with
  | mk pc stk =>
    rcases stk with ⟨list, bound⟩
    change list.length < 2 at short
    rcases list with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rfl
    · rfl
    · simp only [List.length_cons] at short
      omega

private theorem AtExit.underflow (h : AtExit s e undo) (short : e.stack.val.length < 2)
    {bound : Nat} (runner : MessageRunner .fusaka Nat bound) (within : e.gas ≤ bound) :
    let a := Decompiler.Osaka.next s
    a.callStack = s.callStack ∧
    ∃ child, runFrame (step .fusaka) (step_decreases .fusaka) bound runner e within =
      .ok child ∧ child.running = false ∧ Children a child ∧ ExitKind s a child undo := by
  have left : stepFE s = .error .StackUnderflow := by
    have len := congrArg List.length h.stack
    simp only [List.length_map] at len
    rw [h.system]
    rcases stk : s.stack with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · cases undo <;> simp [stepF.system, stk, underflow]
    · cases undo <;> simp [stepF.system, stk, underflow]
    · rw [stk, List.length_cons, List.length_cons] at len
      omega
  have right : step .fusaka e = .error .stackUnderflow := by
    rw [h.opcode]
    cases undo <;> simp [revertStep, returnStep, shortHalt e short] <;> rfl
  dsimp only
  rw [Decompiler.Osaka.next, h.pad, stepF, left]
  exact ⟨rfl, _, runFrame_of_step_eq_error h.liveEth right rfl, rfl,
    ⟨e, .stackUnderflow, by decide, rfl⟩, rfl, rfl, rfl⟩

/-- Produce the child relation from the executions themselves for RETURN
    and REVERT. A failed memory charge is an exceptional halt even if the
    decoded instruction was REVERT. -/
theorem AtExit.close (h : AtExit s e undo) {bound : Nat}
    (runner : MessageRunner .fusaka Nat bound) (within : e.gas ≤ bound) :
    let a := Decompiler.Osaka.next s
    a.callStack = s.callStack ∧
    ∃ child, runFrame (step .fusaka) (step_decreases .fusaka) bound runner e within =
      .ok child ∧ child.running = false ∧ Children a child ∧ ExitKind s a child undo := by
  rcases right : e.stack.val with _ | ⟨p, _ | ⟨n, xs⟩⟩
  · exact h.underflow (by simp [right]) runner within
  · exact h.underflow (by simp [right]) runner within
  · have same := h.stack
    rcases left : s.stack with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [left, right] at same
    · simp [left, right] at same
    · simp [left, right] at same
      exact h.twoWords (p := p) (n := n) ⟨a, b, rest, left, same.1, same.2.1⟩
        ⟨xs, right⟩ runner within

/-- From the two running child states to observations of their resumed
    parents. Neither output equality nor successful payment is assumed.
    The parent window need not have the child's offset or size. -/
theorem AtExit.returnToParent (h : AtExit s e undo) {bound : Nat}
    (runner : MessageRunner .fusaka Nat bound) (within : e.gas ≤ bound)
    {caller : Evm .fusaka Nat} {f : Frame} {rest : List Frame}
    {offset size : U256} (newAccount : Nat)
    (frame : s.callStack = f :: rest) (before : Suspended f caller offset size) :
    let a := Decompiler.Osaka.next (Decompiler.Osaka.next s)
    ∃ child b, runFrame (step .fusaka) (step_decreases .fusaka) bound runner e within =
        .ok child ∧ child.running = false ∧ ExitKind s (Decompiler.Osaka.next s) child undo ∧
      resumeCall .fusaka caller newAccount offset size
        (rollbackOnError caller.state child) = .ok b ∧
      a.stack.map UInt256.toNat = b.stack.val.map (·.toNat) ∧
      a.returnData = b.returnData ∧ a.gasAvailable = b.gas ∧ a.pc.toNat = b.pc ∧
      32 * a.activeWords.toNat = b.memory.size ∧ SameMemory a.memory b.memory := by
  obtain ⟨stack, child, run, stopped, matched, kind⟩ := h.close runner within
  obtain ⟨b, agreement⟩ := resume newAccount (stack.trans frame) before matched
  exact ⟨child, b, run, stopped, kind, agreement⟩

/-- Joint consistency of the hypotheses, including arbitrary child stacks,
    gas budgets and paid windows. A one-byte child starts at PC zero. The
    construction does not assert reachability from a block or transaction. -/
theorem framePair (undo : Bool) (g kept : Nat) (args : Stack) (offset size : U256)
    (inside outside : ByteArray) (w v : UInt256)
    (inner : inside.size = 32 * w.toNat) (outer : outside.size = 32 * v.toNat)
    (paid : size.toNat = 0 ∨ offset.toNat + size.toNat ≤ outside.size) :
    ∃ (s : State) (e : Evm .fusaka Nat) (f : Frame) (caller : Evm .fusaka Nat),
      AtExit s e undo ∧ s.callStack = [f] ∧ Suspended f caller offset size ∧
      e.stack = args ∧ e.gas = g ∧ caller.gas = kept ∧
      e.memory = inside ∧ caller.memory = outside := by
  obtain ⟨_, raw, _, base, _⟩ := FrameComparison.frame_pair_exists kept
  let code : ByteArray := ⟨#[if undo then 0xfd else 0xf3]⟩
  let f : Frame := { (default : Frame) with
    pc := 1, gasAvailable := kept, stack := [], memory := outside, activeWords := v,
    createAddr := none, retOffset := offset.toNat, retSize := size.toNat }
  let s : State := { (default : State) with
    executionEnv := { (default : ExecutionEnv) with
      address := 90, codeAddr := 90, code, depth := 1, fork := .Osaka, precompileConfig := {} }
    gasAvailable := g, halt := .Running, pc := 0, activeWords := w, memory := inside,
    stack := args.val.map (fun x => UInt256.ofNat x.toNat), callStack := [f] }
  let e := {raw with
    code, pc := 0, stack := args, gas := g, memory := inside,
    running := true, output := .empty, error := none}
  let caller := {base with pc := 0, stack := .empty, gas := kept, memory := outside}
  have words : s.stack.map UInt256.toNat = e.stack.val.map (·.toNat) := by
    have small (x : U256) : (UInt256.ofNat x.toNat).toNat = x.toNat :=
      Nat.mod_eq_of_lt x.isLt
    simp [s, e, List.map_map, Function.comp_def, small]
  refine ⟨s, e, f, caller, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, Nat.zero_lt_succ 0, rfl, words, rfl, rfl, rfl, rfl, rfl,
      fun _ => rfl, inner⟩
  · exact ⟨rfl, rfl, rfl, Nat.zero_lt_succ 1023, rfl, fun _ => rfl, outer.symm, rfl, rfl, paid⟩

run_cmd do
  for name in [``outputBytes, ``AtExit.close, ``AtExit.returnToParent, ``framePair] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        Lean.throwError m!"{name} uses unexpected axiom {ax}"
    Lean.logInfo m!"{name}  {deps}"

end CallAgreement
