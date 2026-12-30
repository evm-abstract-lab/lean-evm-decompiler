import Decompiler.Proof.World
import Decompiler.Proof.Guards

namespace Decompiler.Proof

open EvmSemantics EVM IR

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem system_eq (s : State) (o : Operation.SystemOps) (fee : Nat) (paid : fee ≤ s.gasAvailable) :
    systemFrame s (Operation.System o).popArity
      (system o s.toSharedState (s.consumeGas fee paid).toSharedState (s.stack.take (Operation.System o).popArity)) =
    stepF.system s (s.consumeGas fee paid) o := by
  obtain ⟨w,pc,inputs,n,h,frames⟩ := s
  cases o <;> try (with_reducible rfl)
  case' RETURN | REVERT => rcases inputs with _ | ⟨a,_ | ⟨b,rest⟩⟩ <;> try (with_reducible rfl)
  case' SELFDESTRUCT => rcases inputs with _ | ⟨a,rest⟩ <;> try (with_reducible rfl)
  case' CREATE => rcases inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;> try (with_reducible rfl)
  case' CREATE2 => rcases inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> try (with_reducible rfl)
  case' CALL | CALLCODE =>
    rcases inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,rest⟩⟩⟩⟩⟩⟩⟩ <;> try (with_reducible rfl)
  case' STATICCALL | DELEGATECALL =>
    rcases inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,rest⟩⟩⟩⟩⟩⟩ <;> try (with_reducible rfl)
  all_goals simp only [systemFrame, system,systemReading, stepF.system, Operation.popArity, List.take_succ_cons,
    List.take_nil, List.take_zero, List.drop_succ_cons, List.drop_zero, List.drop_nil]
  all_goals try dsimp only [invokeCall, create]
  all_goals try dsimp only [World.touchTwo, World.touch, World.expandTo, World.charge]
  all_goals try dsimp only [chargeMem, chargeMem2, State.canExpandMemory, State.canExpandMemory2, State.consumeMemExp,
    State.consumeMemExp2, MachineState.memExpansionDelta, MachineState.memExpansionDelta2]
  all_goals simp only [State.consumeGas, State.replaceStackAndIncrPC, Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, underflow, static]
  all_goals simp only [CallRequest.launch, accountColdSurcharge_world, delegationAccessCost_world,
    selfDestructColdSurcharge_world, warmTarget_world, targetCode_world, World.carrier, State.fork, succ_as_add,
    Option.isSome, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
    Bool.false_or, Bool.or_false, Bool.or_true, Nat.zero_add, Nat.add_zero, ↓reduceDIte, ↓reduceIte,
    Bool.true_eq_false, Bool.false_eq_true, true_and, false_and, and_false, and_true, or_false,
    not_true_eq_false, not_false_eq_true, Bool.cond_true, Bool.cond_false]
  all_goals repeat' first | (with_reducible rfl) | contradiction |
    (effect_guard choice <;> simp_all only [↓reduceDIte, ↓reduceIte, Except.bind,
      Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true,
      Bool.false_and, Bool.true_and, Nat.add_zero, Nat.zero_add, Bool.cond_true, Bool.cond_false, Classical.not_not, Bool.not_eq_true, false_and, true_and, or_false, true_or])

  all_goals try rfl
  all_goals obtain ⟨permission,nonzero⟩ := ‹_ ∧ _›
  all_goals simp_all only [permission, nonzero, Bool.false_eq_true, not_false_eq_true,
    true_and, and_true, ↓reduceIte, Except.bind]
  all_goals simp only [ite_eq_left nonzero, dite_eq_left nonzero, Except.bind]

end Decompiler.Proof
