import Decompiler.Reading.Profile
import EvmIR.Invocation
import EvmSemantics.EVM.Equiv

namespace Decompiler.Reading.Resources

open EvmSemantics EVM

/-- Already-paid memory expansion is part of the resource account. Keeping
    it here prevents a sequence of individually affordable expansions from
    manufacturing an unbounded high-water mark. -/
def frameFootprint (frame : Frame) : Nat :=
  frame.gasAvailable + MachineState.memCost frame.activeWords.toNat

/-- The whole suspended call stack is included: resuming a caller can increase
    the active frame's gas, but does not create a fresh execution budget. -/
def footprint (state : State) : Nat :=
  state.gasAvailable + MachineState.memCost state.activeWords.toNat +
    (state.callStack.map frameFootprint).sum

theorem memCost_mono {a b : Nat} (bound : a ≤ b) :
    MachineState.memCost a ≤ MachineState.memCost b := by
  unfold MachineState.memCost
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left 3 bound
  · apply Nat.div_le_div_right
    simpa [Nat.pow_succ] using Nat.mul_le_mul bound bound

theorem activeWordsAfter_ge (current offset size : Nat) :
    current ≤ MachineState.activeWordsAfter current offset size := by
  unfold MachineState.activeWordsAfter
  split
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

theorem ofNat_memCost_le (words : Nat) :
    MachineState.memCost (UInt256.ofNat words).toNat ≤ MachineState.memCost words := by
  apply memCost_mono
  exact Nat.mod_le _ _

/-- This is the accounting inequality for the actual reference-model memory
    update, including its UInt256 high-water-mark representation. -/
theorem chargedExpansion (current offset size gas fee : Nat)
    (paid : fee ≤ gas)
    (covered : MachineState.memExpansionDelta current offset size ≤ fee) :
    gas - fee + MachineState.memCost
        (UInt256.ofNat (MachineState.activeWordsAfter current offset size)).toNat ≤
      gas + MachineState.memCost current := by
  have grows := memCost_mono (activeWordsAfter_ge current offset size)
  have wraps := ofNat_memCost_le (MachineState.activeWordsAfter current offset size)
  unfold MachineState.memExpansionDelta at covered
  omega

theorem chargedExpansion2 (current off1 size1 off2 size2 gas fee : Nat)
    (paid : fee ≤ gas)
    (covered : MachineState.memExpansionDelta2 current off1 size1 off2 size2 ≤ fee) :
    gas - fee + MachineState.memCost
        (UInt256.ofNat (MachineState.activeWordsAfter
          (MachineState.activeWordsAfter current off1 size1) off2 size2)).toNat ≤
      gas + MachineState.memCost current := by
  have grows := memCost_mono (Nat.le_trans (activeWordsAfter_ge current off1 size1)
    (activeWordsAfter_ge (MachineState.activeWordsAfter current off1 size1) off2 size2))
  have wraps := ofNat_memCost_le (MachineState.activeWordsAfter
    (MachineState.activeWordsAfter current off1 size1) off2 size2)
  unfold MachineState.memExpansionDelta2 at covered
  omega

/-- CALL's stipend is funded by its value surcharge. The inequality requires
    both the expansion and the returned stipend to be covered by the fee. -/
theorem chargedExpansion2Refund (current off1 size1 off2 size2 gas fee refund : Nat)
    (paid : fee ≤ gas)
    (covered : MachineState.memExpansionDelta2 current off1 size1 off2 size2 + refund ≤ fee) :
    gas - fee + refund + MachineState.memCost
        (UInt256.ofNat (MachineState.activeWordsAfter
          (MachineState.activeWordsAfter current off1 size1) off2 size2)).toNat ≤
      gas + MachineState.memCost current := by
  have grows := memCost_mono (Nat.le_trans (activeWordsAfter_ge current off1 size1)
    (activeWordsAfter_ge (MachineState.activeWordsAfter current off1 size1) off2 size2))
  have wraps := ofNat_memCost_le (MachineState.activeWordsAfter
    (MachineState.activeWordsAfter current off1 size1) off2 size2)
  unfold MachineState.memExpansionDelta2 at covered
  omega

private theorem memCost_zero : MachineState.memCost (UInt256.ofNat 0).toNat = 0 := by decide

theorem footprint_enterCall (state : State) (rest : List UInt256)
    (target codeAddress : AccountAddress) (value : UInt256) (data code : ByteArray)
    (childGas returnOffset returnSize : Nat) :
    footprint (state.enterCall rest target codeAddress value data code childGas returnOffset returnSize) =
      childGas + footprint state := by
  simp only [footprint, State.enterCall, List.map_cons, List.sum_cons, frameFootprint, memCost_zero]
  omega

theorem footprint_enterCallFor (state : State) (kind : CallKind) (rest : List UInt256)
    (target : AccountAddress) (value : UInt256) (data code : ByteArray)
    (childGas returnOffset returnSize : Nat) :
    footprint (state.enterCallFor kind rest target value data code childGas returnOffset returnSize) =
      childGas + footprint state := by
  simp only [footprint, State.enterCallFor, List.map_cons, List.sum_cons, frameFootprint, memCost_zero]
  omega

theorem footprint_enterCreate (state : State) (rest : List UInt256)
    (target : AccountAddress) (value : UInt256) (code : ByteArray) (childGas : Nat) :
    footprint (state.enterCreate rest target value code childGas) = childGas + footprint state := by
  simp only [footprint, State.enterCreate, List.map_cons, List.sum_cons, frameFootprint, memCost_zero]
  omega

theorem footprint_selfDestruct (state : State) (beneficiary : AccountAddress) :
    footprint (state.selfDestructTo beneficiary) = footprint state := by
  rfl

private theorem stipend_le_surcharge (fork : Fork) (nonzero fresh : Bool) :
    (bif nonzero then Gas.callStipend else 0) ≤ Gas.callSurcharge fork nonzero fresh := by
  cases nonzero <;> cases fresh <;> simp [Gas.callSurcharge, Gas.callStipend]

private theorem callBudget (state : State) (value argsOff argsLen retOff retLen toArg : UInt256)
    (paid : Gas.callCommitted state value argsOff argsLen retOff retLen toArg ≤ state.gasAvailable) :
    state.gasAvailable - Gas.callCommitted state value argsOff argsLen retOff retLen toArg +
        (bif value.toNat != 0 then Gas.callStipend else 0) +
        MachineState.memCost (state.activeWordsAfterUInt256_2
          argsOff.toNat argsLen.toNat retOff.toNat retLen.toNat).toNat ≤
      state.gasAvailable + MachineState.memCost state.activeWords.toNat := by
  apply chargedExpansion2Refund _ _ _ _ _ _ _ _ paid
  have funded := stipend_le_surcharge state.executionEnv.fork (value.toNat != 0)
    (Gas.callTargetIsNew state.executionEnv.fork state.accountMap (AccountAddress.ofUInt256 toArg))
  unfold Gas.callCommitted
  omega

private theorem callcodeBudget (state : State) (value argsOff argsLen retOff retLen toArg : UInt256)
    (paid : Gas.callcodeCommitted state value argsOff argsLen retOff retLen toArg ≤ state.gasAvailable) :
    state.gasAvailable - Gas.callcodeCommitted state value argsOff argsLen retOff retLen toArg +
        (bif value.toNat != 0 then Gas.callStipend else 0) +
        MachineState.memCost (state.activeWordsAfterUInt256_2
          argsOff.toNat argsLen.toNat retOff.toNat retLen.toNat).toNat ≤
      state.gasAvailable + MachineState.memCost state.activeWords.toNat := by
  apply chargedExpansion2Refund _ _ _ _ _ _ _ _ paid
  have funded := stipend_le_surcharge state.executionEnv.fork (value.toNat != 0) false
  unfold Gas.callcodeCommitted
  omega

private theorem forwarded_le (fork : Fork) (gas : Nat) :
    Gas.allButOneSixtyFourth fork gas ≤ gas := by
  unfold Gas.allButOneSixtyFourth
  split <;> omega

theorem footprint_start (entry : Invocation) (source : ByteArray) :
    footprint (entry.start source) = entry.gas := by
  simp only [footprint, Invocation.start, List.map_nil, List.sum_nil, Nat.add_zero]
  have zero : MachineState.memCost (0 : UInt256).toNat = 0 := by decide
  rw [zero, Nat.add_zero]

theorem stepRunning_footprint {before after : State} (step : StepRunning before after) :
    footprint after ≤ footprint before := by
  cases step
  all_goals try (simp only [footprint]; omega)
  all_goals try
    simp only [footprint, Nat.sub_sub, State.activeWordsAfterUInt256, State.activeWordsAfterUInt256_2]
    apply Nat.add_le_add_right
    first
    | apply chargedExpansion
    | apply chargedExpansion2
    · omega
    · simp only [Gas.keccakTotal, Gas.calldatacopyTotal, Gas.codecopyTotal,
        Gas.extcodecopyTotal, Gas.returndatacopyTotal, Gas.mloadTotal,
        Gas.mstoreTotal, Gas.mstore8Total, Gas.mcopyTotal, Gas.returnTotal,
        Gas.revertTotal, Gas.delegatecallCommitted, Gas.staticcallCommitted,
        Gas.createCommitted, Gas.create2Committed, Gas.logTotal]
      omega
  all_goals try simp only [footprint, State.enterCall, State.enterCallFor, State.enterCreate,
    State.selfDestructTo, List.map_cons, List.sum_cons, frameFootprint, memCost_zero]
  all_goals try omega
  case call gasArg toArg value argsOff argsLen retOff retLen rest forwarded h_op h_stack
      h_static h_gas h_take h_fwd h_afford h_cap =>
    have bound := callBudget before value argsOff argsLen retOff retLen toArg h_gas
    omega
  case callFail gasArg toArg value argsOff argsLen retOff retLen rest h_op h_stack
      h_static h_gas h_afford h_fail h_cap =>
    have bound := callBudget before value argsOff argsLen retOff retLen toArg h_gas
    omega
  case callcode gasArg toArg value argsOff argsLen retOff retLen rest forwarded h_op h_stack
      h_gas h_take h_fwd h_afford h_cap =>
    have bound := callcodeBudget before value argsOff argsLen retOff retLen toArg h_gas
    omega
  case callcodeFail gasArg toArg value argsOff argsLen retOff retLen rest h_op h_stack
      h_gas h_afford h_fail h_cap =>
    have bound := callcodeBudget before value argsOff argsLen retOff retLen toArg h_gas
    omega
  case delegatecall gasArg toArg argsOff argsLen retOff retLen rest forwarded h_op h_stack
      h_gas h_take h_fwd h_afford h_cap =>
    have bound := chargedExpansion2 before.activeWords.toNat
      argsOff.toNat argsLen.toNat retOff.toNat retLen.toNat _ _ h_gas
      (by simp only [Gas.delegatecallCommitted]; omega)
    change before.gasAvailable - Gas.delegatecallCommitted before argsOff argsLen retOff retLen toArg +
      MachineState.memCost (before.activeWordsAfterUInt256_2
        argsOff.toNat argsLen.toNat retOff.toNat retLen.toNat).toNat ≤ _ at bound
    omega
  case staticcall gasArg toArg argsOff argsLen retOff retLen rest forwarded h_op h_stack
      h_gas h_take h_fwd h_afford h_cap =>
    have bound := chargedExpansion2 before.activeWords.toNat
      argsOff.toNat argsLen.toNat retOff.toNat retLen.toNat _ _ h_gas
      (by simp only [Gas.staticcallCommitted]; omega)
    change before.gasAvailable - Gas.staticcallCommitted before argsOff argsLen retOff retLen toArg +
      MachineState.memCost (before.activeWordsAfterUInt256_2
        argsOff.toNat argsLen.toNat retOff.toNat retLen.toNat).toNat ≤ _ at bound
    omega
  case createCollision value offset size rest forwarded h_op h_stack h_perm h_gas h_take h_fwd
      h_coll h_size h_cap =>
    have bound := chargedExpansion before.activeWords.toNat offset.toNat size.toNat _ _ h_gas
      (by simp only [Gas.createCommitted]; omega)
    change before.gasAvailable - Gas.createCommitted before offset size +
      MachineState.memCost (before.activeWordsAfterUInt256 offset.toNat size.toNat).toNat ≤ _ at bound
    omega
  case create value offset size rest forwarded h_op h_stack h_perm h_gas h_take h_fwd
      h_coll h_size h_cap =>
    have bound := chargedExpansion before.activeWords.toNat offset.toNat size.toNat _ _ h_gas
      (by simp only [Gas.createCommitted]; omega)
    change before.gasAvailable - Gas.createCommitted before offset size +
      MachineState.memCost (before.activeWordsAfterUInt256 offset.toNat size.toNat).toNat ≤ _ at bound
    have afford := forwarded_le before.executionEnv.fork (before.gasAvailable - Gas.createCommitted before offset size)
    omega
  case create2Collision value offset size salt rest forwarded h_op h_stack h_perm h_gas h_take h_fwd
      h_coll h_size h_cap =>
    have bound := chargedExpansion before.activeWords.toNat offset.toNat size.toNat _ _ h_gas
      (by simp only [Gas.create2Committed]; omega)
    change before.gasAvailable - Gas.create2Committed before offset size +
      MachineState.memCost (before.activeWordsAfterUInt256 offset.toNat size.toNat).toNat ≤ _ at bound
    omega
  case create2 value offset size salt rest forwarded h_op h_stack h_perm h_gas h_take h_fwd
      h_coll h_size h_cap =>
    have bound := chargedExpansion before.activeWords.toNat offset.toNat size.toNat _ _ h_gas
      (by simp only [Gas.create2Committed]; omega)
    change before.gasAvailable - Gas.create2Committed before offset size +
      MachineState.memCost (before.activeWordsAfterUInt256 offset.toNat size.toNat).toNat ≤ _ at bound
    have afford := forwarded_le before.executionEnv.fork (before.gasAvailable - Gas.create2Committed before offset size)
    omega

/-- A returning child may refund unused gas, but never its spent memory
    budget. The saved caller frame is already included in `footprint`. -/
theorem footprint_resumeWith (child : State) (frame : Frame) (rest : List Frame)
    (flag : UInt256) (output : ByteArray) (refund : Nat)
    (accounts : AccountMap) (substate : Substate)
    (saved : child.callStack = frame :: rest) (within : refund ≤ child.gasAvailable) :
    footprint (child.resumeWith frame rest flag output refund accounts substate) ≤
      footprint child := by
  simp only [footprint, State.resumeWith, saved, List.map_cons, List.sum_cons,
    frameFootprint]
  omega

theorem stepReturn_footprint {before after : State} (step : StepReturn before after) :
    footprint after ≤ footprint before := by
  cases step with
  | callReturnSuccess frame rest halted saved kind =>
    exact footprint_resumeWith _ _ _ _ _ _ _ _ saved (Nat.le_refl _)
  | callReturnRevert frame rest halted saved kind =>
    exact footprint_resumeWith _ _ _ _ _ _ _ _ saved (Nat.le_refl _)
  | callReturnException frame rest exception halted saved kind =>
    exact footprint_resumeWith _ _ _ _ _ _ _ _ saved (Nat.zero_le _)
  | createReturnSuccess frame rest address halted saved kind =>
    unfold State.resumeCreateSuccess
    dsimp only
    split
    · exact footprint_resumeWith _ _ _ _ _ _ _ _ saved (Nat.sub_le _ _)
    · split
      · exact footprint_resumeWith _ _ _ _ _ _ _ _ saved (Nat.le_refl _)
      · exact footprint_resumeWith _ _ _ _ _ _ _ _ saved (Nat.zero_le _)
  | createReturnRevert frame rest address halted saved kind =>
    exact footprint_resumeWith _ _ _ _ _ _ _ _ saved (Nat.le_refl _)
  | createReturnException frame rest address exception halted saved kind =>
    exact footprint_resumeWith _ _ _ _ _ _ _ _ saved (Nat.zero_le _)

/-- Resource conservation for the *fixed reference model's actual transition*
    relation, including bytecode, precompile execution, and call return. -/
theorem step_footprint {before after : State} (step : Step before after) :
    footprint after ≤ footprint before := by
  cases step with
  | running running ordinary machine => exact stepRunning_footprint machine
  | precompileSuccess => simp only [footprint]; omega
  | precompileOog => simp only [footprint]; omega
  | returning returning => exact stepReturn_footprint returning

theorem stepF_footprint (state : State) (active : ¬state.isDone) :
    footprint (stepF state) ≤ footprint state :=
  step_footprint (stepF_sound state active)

theorem steps_footprint {before after : State} (steps : Steps before after) :
    footprint after ≤ footprint before := by
  induction steps with
  | refl => exact Nat.le_refl _
  | trans first rest ih => exact Nat.le_trans ih (step_footprint first)

/-- Reachability is the reference model's `Steps`, not a producer-chosen
    resource invariant or a synthetic execution relation. -/
theorem reachable_footprint (entry : Invocation) (source : ByteArray) (state : State)
    (reachable : Steps (entry.start source) state) :
    footprint state ≤ entry.gas := by
  simpa only [footprint_start] using steps_footprint reachable

/-- A deliberately coarse, inexpensive interval bound. It is derived from
    quadratic memory charging; it is not a restriction on EVM word values. -/
def memoryLimit : Nat := 2^42

theorem memoryLimit_lt_wordSize : memoryLimit < UInt256.size := by decide

private theorem large_memory_cost : 2^64 ≤ MachineState.memCost (2^37) := by decide

theorem affordableAccess_cost (state : State) (offset size : Nat)
    (affordable : state.canExpandMemory offset size) :
    MachineState.memCost (MachineState.activeWordsAfter state.activeWords.toNat offset size) ≤
      footprint state := by
  have grows := memCost_mono (activeWordsAfter_ge state.activeWords.toNat offset size)
  unfold State.canExpandMemory MachineState.memExpansionDelta at affordable
  unfold footprint
  omega

/-- A successful, nonempty access has a small *natural-number extent*.
    Zero-length windows intentionally yield no offset bound, and offsets
    already reduced modulo 2^256 are treated as those actual low addresses. -/
theorem affordableAccess_extent (entry : Invocation) (source : ByteArray) (state : State)
    (offset size : Nat) (reachable : Steps (entry.start source) state)
    (bounded : Profile.evm64.Holds entry.gas)
    (nonempty : 0 < size) (affordable : state.canExpandMemory offset size) :
    offset + size < memoryLimit := by
  have budget := reachable_footprint entry source state reachable
  have cost := affordableAccess_cost state offset size affordable
  have words : MachineState.activeWordsAfter state.activeWords.toNat offset size < 2^37 := by
    by_contra huge
    have lower := memCost_mono (Nat.le_of_not_gt huge)
    have enough := large_memory_cost
    change entry.gas < 2^64 at bounded
    omega
  have extent : offset + size ≤
      32 * MachineState.activeWordsAfter state.activeWords.toNat offset size := by
    unfold MachineState.activeWordsAfter
    rw [ite_eq_right (by omega)]
    change offset + size ≤ 32 * max state.activeWords.toNat ((offset + size - 1) / 32 + 1)
    have rounded := Nat.le_max_right state.activeWords.toNat ((offset + size - 1) / 32 + 1)
    omega
  unfold memoryLimit
  omega

/-- Inversion of a real successful MSTORE transition. Merely recognizing an
    opcode in bytecode does not establish this premise: exceptional execution
    has no continuing checkpoint and cannot contribute a range fact. -/
theorem mstore_affordable_of_step {before after : State} {offset value : UInt256}
    {rest : List UInt256} (running : before.halt = .Running)
    (operation : before.decodedOp = some .MSTORE)
    (stack : before.stack = offset :: value :: rest)
    (step : Step before after) (success : after.halt = .Running) :
    before.canExpandMemory offset.toNat 32 := by
  cases step with
  | running active ordinary machine =>
    cases machine <;> simp_all [State.canExpandMemory, Gas.mstoreTotal]
    omega
  | precompileSuccess => simp_all
  | precompileOog => simp_all
  | returning returning => cases returning <;> simp_all

/-- The address certificate consumed by reading analyses. Its source is an
    actually reached instruction and its successfully executed memory write;
    the gas profile alone is insufficient to construct the certificate. -/
theorem successfulMstore (entry : Invocation) (source : ByteArray)
    {before after : State} {offset value : UInt256} {rest : List UInt256}
    (reachable : Steps (entry.start source) before)
    (bounded : Profile.evm64.Holds entry.gas)
    (running : before.halt = .Running)
    (operation : before.decodedOp = some .MSTORE)
    (stack : before.stack = offset :: value :: rest)
    (step : Step before after) (success : after.halt = .Running) :
    offset.toNat + 32 < memoryLimit :=
  affordableAccess_extent entry source before offset.toNat 32 reachable bounded
    (by decide) (mstore_affordable_of_step running operation stack step success)

end Decompiler.Reading.Resources
