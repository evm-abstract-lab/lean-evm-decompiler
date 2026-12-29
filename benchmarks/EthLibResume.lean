import EthLibMemory
import DecompilerBase.Osaka
import EthLib.Execution.Evm.Call.MessageCall

/-!
Ordinary CALL-family continuations. The models may store different trailing
zero bytes and different remaining gas on an exceptional child. The hypotheses
concern the suspended parent and the unresumed child. The conclusion compares
the actual parent step of each model. It does not cover account or substate
changes, creation, execution inside the child or transaction settlement.
-/
namespace CallAgreement
open EvmSemantics EvmSemantics.EVM
open EthLib.Execution.Evm
open EthLib.Base (U256)

/-- The same byte read at every offset, allowing different trailing zero padding. -/
def SameMemory (m n : ByteArray) : Prop := ∀ i : Nat, m[i]?.getD 0 = n[i]?.getD 0

/-- The caller reserves a window before the call. Only the part of the output
    that fits is written. Empty windows admit arbitrary offsets. -/
theorem copyReturn (left right out : ByteArray) (p n : Nat)
    (old : SameMemory left right) (paid : n = 0 ∨ p + n ≤ right.size) :
    let a := State.writeReturn left out p n
    let b := memoryWrite right p (out.extract 0 (min n out.size))
    SameMemory a b ∧ b.size = right.size := by
  dsimp only [State.writeReturn]
  rw [Nat.min_comm out.size n]
  let v := out.extract 0 (min n out.size)
  change SameMemory (if v.size = 0 then left else MachineState.writeBytes left v p)
      (memoryWrite right p v) ∧ (memoryWrite right p v).size = _
  by_cases empty : v.size = 0
  · simp only [memoryWrite, ite_eq_left empty]
    exact ⟨old, trivial⟩
  have room : p + v.size ≤ right.size := by
    have sz : v.size ≤ n := by
      simp only [v, ByteArray.size_extract]
      omega
    omega
  rw [ite_eq_right empty, ← MemoryAgreement.writeInside _ _ _ room]
  constructor
  · intro i
    rw [MachineState.writeBytes_getElem?_getD, MachineState.writeBytes_getElem?_getD, old i]
  · rw [MachineState.writeBytes_size, ite_eq_right empty]
    omega

private theorem continuation (caller child : Evm .fusaka Nat)
    (room : caller.stack.val.length < STACK_LIMIT)
    (newAccount : Nat) (offset size : U256) :
    ∃ after, resumeCall .fusaka caller newAccount offset size
        (rollbackOnError caller.state child) = .ok after ∧
      after.stack.val = (if child.error.isNone then 1 else 0) :: caller.stack.val ∧
      after.returnData = child.output ∧ after.gas = caller.gas + child.gas ∧
      after.pc = caller.pc + 1 ∧
      after.memory = memoryWrite caller.memory offset.toNat
        (child.output.extract 0 (min size.toNat child.output.size)) := by
  have space := Nat.ne_of_lt room
  cases h : child.error <;>
    simp [resumeCall, incorporateChild, rollbackOnError, h, refillStateGas, GasMeter.refill,
      GasMeter.absorb, GasMeter.rollback, pushWord, Stack.push, space, advance,
      bind, Except.bind, pure, Except.pure]

private theorem parentStep {s : State} {f : Frame} {rest : List Frame}
    (frame : s.callStack = f :: rest) (halted : s.isRunning = false) :
    Decompiler.Osaka.next s = s.resumeByHalt f rest := by
  have pad : ∀ z, Decompiler.Osaka.padFinalPush s z = z := by
    intro z
    unfold Decompiler.Osaka.padFinalPush
    cases atPC : s.executionEnv.code[s.pc.toNat]? <;> simp [atPC, halted]
  rw [Decompiler.Osaka.next, pad]
  cases h : s.halt with
  | Running => simp [State.isRunning, h] at halted
  | Success | Returned | Reverted | Exception =>
    simp only [stepF, stepFE, h, Id.run, frame]

/-- The left frame stores the PC after the call. The right frame advances
    on return. No equality of their physical backing arrays is assumed. -/
structure Suspended (f : Frame) (caller : Evm .fusaka Nat) (offset size : U256) : Prop where
  ordinary : f.createAddr = none
  gas : f.gasAvailable = caller.gas
  pc : f.pc.toNat = caller.pc + 1
  room : caller.stack.val.length < STACK_LIMIT
  stack : f.stack.map UInt256.toNat = caller.stack.val.map (·.toNat)
  bytes : SameMemory f.memory caller.memory
  paidWords : 32 * f.activeWords.toNat = caller.memory.size
  start : f.retOffset = offset.toNat
  length : f.retSize = size.toNat
  reserved : size.toNat = 0 ∨ offset.toNat + size.toNat ≤ caller.memory.size

/-- Match the result class at child exit. On success and on REVERT the
    two children supply the same remaining gas and data. For a fault, the
    right frame is an exceptional halt. The left frame's gas and return
    buffer are unrestricted, as is the cause of the fault on either side. -/
def Children (s : State) (child : Evm .fusaka Nat) : Prop :=
  match s.halt with
  | .Running => False
  | .Success | .Returned =>
    child.error = none ∧ s.gasAvailable = child.gas ∧ s.hReturn = child.output
  | .Reverted =>
    child.error = some .revert ∧ s.gasAvailable = child.gas ∧ s.hReturn = child.output
  | .Exception _ =>
    ∃ raw : Evm .fusaka Nat, ∃ cause, cause ≠ .revert ∧ child = exceptionalHalt raw cause

private theorem returned {s : State} {child : Evm .fusaka Nat} (same : Children s child)
    {f : Frame} {rest : List Frame} (frame : s.callStack = f :: rest) (call : f.createAddr = none) :
    let a := Decompiler.Osaka.next s
    a.stack = (if child.error.isNone then UInt256.ofNat 1 else UInt256.ofNat 0) :: f.stack ∧
    a.returnData = child.output ∧ a.gasAvailable = f.gasAvailable + child.gas ∧
    a.pc = f.pc ∧ a.activeWords = f.activeWords ∧
    a.memory = State.writeReturn f.memory child.output f.retOffset f.retSize := by
  have stopped : s.isRunning = false := by
    cases h : s.halt <;> simp [State.isRunning, Children, h] at same ⊢
  dsimp only
  rw [parentStep frame stopped]
  cases h : s.halt with
  | Running => simp [State.isRunning, h] at stopped
  | Success | Returned | Reverted =>
    simp only [Children, h] at same
    obtain ⟨status, gas, data⟩ := same
    rw [State.resumeByHalt, call, h, status, ← gas, ← data]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Exception =>
    simp only [Children, h] at same
    obtain ⟨raw, cause, _, rfl⟩ := same
    rw [State.resumeByHalt, call, h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Resume a completed child on both machines. All stack words, the
    program counter, gas, the full return buffer, the active memory size
    and each caller memory byte agree, including the untouched suffix. -/
theorem resume {s : State} {child caller : Evm .fusaka Nat}
    {f : Frame} {rest : List Frame} {offset size : U256} (newAccount : Nat)
    (frame : s.callStack = f :: rest) (before : Suspended f caller offset size)
    (same : Children s child) :
    let a := Decompiler.Osaka.next s
    ∃ b, resumeCall .fusaka caller newAccount offset size
        (rollbackOnError caller.state child) = .ok b ∧
      a.stack.map UInt256.toNat = b.stack.val.map (·.toNat) ∧
      a.returnData = b.returnData ∧ a.gasAvailable = b.gas ∧ a.pc.toNat = b.pc ∧
      32 * a.activeWords.toNat = b.memory.size ∧ SameMemory a.memory b.memory := by
  obtain ⟨b, run, stack, data, gas, pc, mem⟩ :=
    continuation caller child before.room newAccount offset size
  obtain ⟨stk, ret, refund, addr, words, buf⟩ := returned same frame before.ordinary
  have copied := copyReturn f.memory caller.memory child.output offset.toNat size.toNat
    before.bytes before.reserved
  refine ⟨b, run, ?_, ret.trans data.symm, ?_, ?_, ?_, ?_⟩
  · rw [stk, stack, List.map_cons, List.map_cons, before.stack]
    cases child.error <;> rfl
  · rw [refund, gas, before.gas]
  · rw [addr, pc, before.pc]
  · rw [words, before.paidWords, mem, copied.2]
  · rw [buf, mem, before.start, before.length]
    exact copied.1

run_cmd do
  for name in [``copyReturn, ``resume] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        Lean.throwError m!"{name} uses unexpected axiom {ax}"
    Lean.logInfo m!"{name}  {deps}"

end CallAgreement
