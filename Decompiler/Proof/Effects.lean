import Decompiler.Proof.World
import Decompiler.Proof.Guards

namespace Decompiler.Proof

open EvmSemantics EVM IR

set_option linter.unusedSimpArgs false in
private theorem topics_eq (n : Nat) (xs acc : List UInt256) :
    stepF.popN.go xs n acc =
    (if n ≤ xs.length then some (acc.reverse ++ xs.take n, xs.drop n) else none) := by
  induction n generalizing xs acc with
  | zero => simp [stepF.popN.go]
  | succ n ih =>
    cases xs with
    | nil => simp [stepF.popN.go]
    | cons x xs =>
      simp only [stepF.popN.go, Nat.add_one_sub_one, ih, List.length_cons, Nat.succ_le_succ_iff,
        List.take_succ_cons, List.take_succ_cons, List.take_zero, List.take_nil, List.drop_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- The parameter tuple and the source stack have identical leading arguments.
    Check the independent effects against the pinned opcode equations. -/
theorem context_eq (s : State) (o : Operation.BlockOps) (fee : Nat) (paid : fee ≤ s.gasAvailable) :
    effectFrame s (Operation.Block o).popArity (contextWord o (s.consumeGas fee paid).toSharedState (s.stack.take (Operation.Block o).popArity)) =
    stepF.block s (s.consumeGas fee paid) o := by
  obtain ⟨w,pc,inputs,n,h,frames⟩ := s
  cases o <;> first | rfl | cases inputs <;> rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem env_eq (s : State) (o : Operation.EnvOps) (fee : Nat) (paid : fee ≤ s.gasAvailable) :
    effectFrame s (Operation.Env o).popArity
      (environment o s.toSharedState (s.consumeGas fee paid).toSharedState (s.stack.take (Operation.Env o).popArity)) =
    stepF.env s (s.consumeGas fee paid) o := by
  obtain ⟨w,pc,inputs,n,h,frames⟩ := s
  cases o <;> try rfl
  all_goals rcases inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> try rfl
  all_goals simp only [effectFrame, environment, readBuffer, World.touch, World.expandTo, World.charge,
    balanceTotal_world, extcodesizeTotal_world, extcodehashTotal_world, accountColdSurcharge_world, succ_as_add,
    World.carrier, State.consumeGas, State.replaceStackAndIncrPC, chargeMem, State.consumeMemExp,
    State.canExpandMemory, MachineState.memExpansionDelta, stepF.env, Operation.popArity, State.fork,
    Bind.bind, Except.bind, Pure.pure, Except.pure, List.take_succ_cons, List.take_zero, List.take_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil]
  all_goals repeat' first | (with_reducible rfl) | contradiction | (effect_guard choice <;> simp_all only [↓reduceDIte, ↓reduceIte, Except.bind, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, Classical.not_not])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem memory_eq (s : State) (o : Operation.StackMemFlowOps) (fee : Nat) (paid : fee ≤ s.gasAvailable)
    (noJump : o ≠ .JUMP) (noBranch : o ≠ .JUMPI) :
    effectFrame s (Operation.StackMemFlow o).popArity
      (memoryStorage o s.pc s.toSharedState (s.consumeGas fee paid).toSharedState (s.stack.take (Operation.StackMemFlow o).popArity)) =
    stepF.stackMemFlow s (s.consumeGas fee paid) o := by
  obtain ⟨w,pc,inputs,n,h,frames⟩ := s
  cases o <;> try contradiction <;> try rfl
  all_goals rcases inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;> try rfl
  all_goals simp only [effectFrame, memoryStorage, storageWrite, World.touchTwo, World.touch,
    World.expandTo, World.charge, transient_ne, word32, word1, sloadTotal_world, slotCold_eq, World.carrier,
    State.consumeGas, State.replaceStackAndIncrPC, State.incrPC, chargeMem, chargeMem2,
    State.consumeMemExp, State.consumeMemExp2, State.canExpandMemory, State.canExpandMemory2,
    MachineState.memExpansionDelta, MachineState.memExpansionDelta2, stepF.stackMemFlow,
    Operation.popArity, State.fork, Bind.bind, Except.bind, Pure.pure, Except.pure, static, underflow,
    List.take_succ_cons, List.take_zero, List.take_nil, List.drop_succ_cons, List.drop_zero, succ_as_add, Bool.not_eq_true', Bool.true_and, Bool.false_and,
    beq_self_eq_true, decide_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first | (with_reducible rfl) | contradiction | (effect_guard choice <;> simp_all only [↓reduceDIte, ↓reduceIte, Except.bind, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, Classical.not_not])

set_option linter.unusedSimpArgs false in
theorem keccak_eq (s : State) (fee : Nat) (paid : fee ≤ s.gasAvailable) :
    effectFrame s 2 (IR.keccak (s.consumeGas fee paid).toSharedState (s.stack.take 2)) =
    stepF.keccak s (s.consumeGas fee paid) .KECCAK256 := by
  obtain ⟨w,pc,inputs,n,h,frames⟩ := s
  rcases inputs with _ | ⟨a,_ | ⟨b,rest⟩⟩ <;> try rfl
  simp only [effectFrame, IR.keccak, World.touch, World.expandTo, World.charge, State.consumeGas,
    State.replaceStackAndIncrPC, chargeMem, State.consumeMemExp, State.canExpandMemory,
    MachineState.memExpansionDelta, stepF.keccak, Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.take_succ_cons, List.take_zero, List.take_nil, List.drop_succ_cons, List.drop_zero, succ_as_add]
  repeat' first | (with_reducible rfl) | contradiction | (effect_guard choice <;> simp_all only [↓reduceDIte, ↓reduceIte, Except.bind])

set_option linter.unusedSimpArgs false in
theorem log_eq (s : State) (op : Operation.LogOp) (fee : Nat) (paid : fee ≤ s.gasAvailable) :
    effectFrame s (Operation.Log op).popArity (emitLog op.topics.val (s.consumeGas fee paid).toSharedState (s.stack.take (op.topics.val+2))) =
    stepF.log s (s.consumeGas fee paid) op := by
  obtain ⟨w,pc,inputs,n,h,frames⟩ := s
  rcases inputs with _ | ⟨a,_ | ⟨b,fields⟩⟩
  all_goals simp only [effectFrame, emitLog, World.touch, World.expandTo, World.charge, State.consumeGas,
    State.replaceStackAndIncrPC, chargeMem, State.consumeMemExp, State.canExpandMemory, static, underflow,
    MachineState.memExpansionDelta, stepF.log, stepF.popN, topics_eq, List.nil_append, List.reverse_nil,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Operation.popArity, Bool.not_eq_true',
    List.take_succ_cons, List.take_zero, List.take_nil, List.drop_succ_cons, List.length_take, Nat.le_min, Nat.le_refl, true_and, List.take_take, Nat.min_self, succ_as_add, Nat.not_lt, throw, throwThe, MonadExceptOf.throw]
  all_goals repeat' first | (with_reducible rfl) | contradiction | (effect_guard choice <;> simp_all only [↓reduceDIte, ↓reduceIte, Except.bind, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, Classical.not_not])

end Decompiler.Proof
