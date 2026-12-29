import Decompiler.IR.Activation

namespace Decompiler.Proof.WorldOp
open EvmSemantics EVM Decompiler.IR

set_option linter.unusedSimpArgs false

private def empty (w : World) : World := {w with memory := .empty}
private def paid (w : World) (g : Nat) : World := {w with gasAvailable := g}

private def finish (w : World) (x : World × Option UInt256) : Update :=
  .advance {x.1 with memory := w.memory} x.2

private theorem effect_eq (i : Instruction) (op : IR.WorldOp) (sel : IR.WorldOp.ofAction i.action = some op)
    (pc : UInt256) (w : World) (g n : Nat) (args : List UInt256) :
    i.paid pc w (paid w g) n args =
      (op.effect pc (empty w) (paid (empty w) g) args).map (finish w) := by
  obtain ⟨action,fee,need,push,span⟩ := i
  cases action <;> try cases sel
  all_goals try cases ‹Operation.EnvOps› <;> try cases sel
  all_goals try cases ‹Operation.BlockOps› <;> try cases sel
  all_goals try cases ‹StateOp› <;> try cases sel
  all_goals try rfl
  all_goals try (cases args <;> rfl)
  case state.storageStore.refl =>
    by_cases perm : w.executionEnv.permitStateMutation = true
    · by_cases sentry : Gas.sstoreSentry w.executionEnv.fork g = true
      · simp [Instruction.paid, IR.WorldOp.effect, StateOp.operation,memoryStorage,paid,empty,
          perm,sentry,Update.effect,Except.map] <;> rfl
      · cases args with
        | nil => simp [Instruction.paid,IR.WorldOp.effect,StateOp.operation,memoryStorage,paid,empty,
                       perm,sentry,Update.effect,Except.map] <;> rfl
        | cons key args => cases args with
          | nil => simp [Instruction.paid,IR.WorldOp.effect,StateOp.operation,memoryStorage,paid,empty,
                         perm,sentry,Update.effect,Except.map] <;> rfl
          | cons val tail =>
            let cost := Gas.sstoreCost w.executionEnv.fork (w.substate.originalStorage w.executionEnv.address key)
              ((w.accountMap w.executionEnv.address).storage key) val + Gas.sstoreColdSurcharge w.carrier key
            by_cases ok : cost ≤ g <;>
              simp [cost,Gas.sstoreColdSurcharge,World.carrier] at ok <;>
              simp [Instruction.paid,IR.WorldOp.effect,StateOp.operation,memoryStorage,paid,empty,perm,sentry,
                storageWrite,World.charge,Gas.sstoreColdSurcharge,World.carrier,ok,Update.effect,finish,
                Bind.bind,Except.bind,Functor.map,Except.map,Pure.pure,Except.pure] <;> first | rfl | (simp [Nat.not_le.mpr ok] <;> rfl)
    · have no : w.executionEnv.permitStateMutation = false := Bool.eq_false_iff.mpr perm
      simp [Instruction.paid,IR.WorldOp.effect,StateOp.operation,memoryStorage,paid,empty,no,Update.effect,Except.map] <;> rfl
  case state.transientStore.refl =>
    cases h : w.executionEnv.permitStateMutation <;> cases args <;>
      simp [Instruction.paid,IR.WorldOp.effect,StateOp.operation,memoryStorage,paid,empty,h,Update.effect,Except.map] <;>
      first | rfl | (rename_i k tail; cases tail <;> rfl)
  all_goals cases args <;> try rfl
  all_goals rename_i k tail
  all_goals simp only [Instruction.paid, IR.WorldOp.effect, environment,contextWord,memoryStorage,StateOp.operation,
    Update.effect,paid,empty,World.charge,Except.map,Bind.bind,Except.bind,Functor.map,
    Pure.pure,Except.pure,finish] <;> try rfl
  case environment.BALANCE.refl.cons =>
    by_cases enough : Gas.balanceTotal w.carrier k ≤ w.gasAvailable <;>
      simp [Gas.balanceTotal,Gas.accountColdSurcharge,Gas.sloadColdSurcharge,World.carrier] at enough ⊢ <;>
      first | rfl | (simp [enough] <;> rfl) | (simp [Nat.not_le.mpr enough] <;> rfl)
  case environment.EXTCODESIZE.refl.cons =>
    by_cases enough : Gas.extcodesizeTotal w.carrier k ≤ w.gasAvailable <;>
      simp [Gas.extcodesizeTotal,Gas.accountColdSurcharge,Gas.sloadColdSurcharge,World.carrier] at enough ⊢ <;>
      first | rfl | (simp [enough] <;> rfl) | (simp [Nat.not_le.mpr enough] <;> rfl)
  case environment.EXTCODEHASH.refl.cons =>
    by_cases enough : Gas.extcodehashTotal w.carrier k ≤ w.gasAvailable <;>
      simp [Gas.extcodehashTotal,Gas.accountColdSurcharge,Gas.sloadColdSurcharge,World.carrier] at enough ⊢ <;>
      first | rfl | (simp [enough] <;> rfl) | (simp [Nat.not_le.mpr enough] <;> rfl)
  case state.storageLoad.refl.cons =>
    by_cases enough : Gas.sloadTotal w.carrier k ≤ w.gasAvailable <;>
      simp [Gas.sloadTotal,Gas.accountColdSurcharge,Gas.sloadColdSurcharge,World.carrier] at enough ⊢ <;>
      first | rfl | (simp [enough] <;> rfl) | (simp [Nat.not_le.mpr enough] <;> rfl)

theorem command_eq (i : Instruction) (op : IR.WorldOp) (sel : IR.WorldOp.ofAction i.action = some op)
    (labels : Targets) (pc : UInt256) (w : World) (n : Nat) (args : List UInt256) :
    i.eval labels pc w n args =
      (op.command i pc (empty w) n args).map (fun x => x.2.eager x.1 w) := by
  have ordinary : i.eval labels pc w n args = i.localEval pc w n args := by
    obtain ⟨a,fee,need,push,span⟩ := i
    cases a <;> first | rfl | cases sel
  rw [ordinary]
  by_cases overflow : n+i.produced > 1024+i.required
  · simp [Instruction.localEval,IR.WorldOp.command,overflow,Except.map] <;> rfl
  · by_cases gas : i.fee ≤ w.gasAvailable
    · simp only [Instruction.localEval,IR.WorldOp.command,overflow,gas,ite_true,ite_false,World.charge]
      change i.paid pc w (paid w (w.gasAvailable-i.fee)) n args = _
      rw [effect_eq _ _ sel]
      have eq : (empty w).gasAvailable = w.gasAvailable := rfl
      simp only [eq,gas,↓reduceIte,Bind.bind,Except.bind]
      cases he : op.effect pc (empty w) (paid (empty w) (w.gasAvailable-i.fee)) args <;>
        simp only [paid] at he <;> rw [he] <;> rfl
    · simp [Instruction.localEval,IR.WorldOp.command,overflow,World.charge,empty,gas,Except.map] <;> rfl

end Decompiler.Proof.WorldOp
