import Decompiler.IR.Activation
import Decompiler.Proof.Memory

namespace Decompiler.Proof.Memory
open EvmSemantics EVM Decompiler.IR

set_option linter.unusedSimpArgs false

private theorem paid_agrees (i : Instruction) (op : LocalOp) (h : LocalOp.ofAction i.action = some op)
    (pc : UInt256) (w : World) (s : Meter) (arity : Nat) (args : List UInt256) :
    i.paid pc w (s.install w w.memory) arity args =
      (op.paid pc w.executionEnv s arity i.required args).map (fun x => x.2.eager x.1 w) := by
  obtain ⟨act,fee,need,produced,span⟩ := i
  cases act <;> try cases h
  all_goals try rfl
  all_goals try cases ‹Operation.EnvOps› <;> try cases h
  all_goals try cases ‹StateOp› <;> try cases h
  all_goals try rfl
  case checkpoint.refl =>
    by_cases small : arity < need <;> simp [Instruction.paid, LocalOp.paid,small,MemoryCommand.eager] <;> rfl
  case expression.refl f =>
    cases hval : f.eval args w.executionEnv.fork s.gas with
    | error => simp [Instruction.paid,LocalOp.paid,hval,Meter.install] <;> rfl
    | ok pair => cases pair; simp [Instruction.paid,LocalOp.paid,hval,MemoryCommand.eager,Meter.install] <;> rfl
  case state.memoryLoad.refl =>
    cases args with
    | nil => rfl
    | cons a tail =>
      by_cases expand : MachineState.memCost (MachineState.activeWordsAfter s.words.toNat a.toNat (32 : UInt256).toNat) -
        MachineState.memCost s.words.toNat ≤ s.gas <;>
        simp [Instruction.paid,LocalOp.paid,Update.effect,memoryStorage,StateOp.operation,World.touch,
          World.expandTo,World.charge,Meter.touch,Meter.charge,Meter.install,expand,Except.map] <;> rfl
  case state.memoryStore.refl =>
    cases args with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => rfl
      | cons b rest =>
        by_cases expand : MachineState.memCost (MachineState.activeWordsAfter s.words.toNat a.toNat (32 : UInt256).toNat) -
          MachineState.memCost s.words.toNat ≤ s.gas <;>
          simp [Instruction.paid,LocalOp.paid,Update.effect,memoryStorage,StateOp.operation,World.touch,
            World.expandTo,World.charge,Meter.touch,Meter.charge,Meter.install,expand,Except.map] <;> rfl
  case hash.refl =>
    cases args with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => rfl
      | cons b rest =>
        by_cases expand : MachineState.memCost (MachineState.activeWordsAfter s.words.toNat a.toNat b.toNat) -
          MachineState.memCost s.words.toNat ≤ s.gas <;>
          by_cases hashGas : Gas.keccakWordCost b ≤ s.gas - (MachineState.memCost
            (MachineState.activeWordsAfter s.words.toNat a.toNat b.toNat) - MachineState.memCost s.words.toNat) <;>
          simp [Instruction.paid,LocalOp.paid,Update.effect,keccak,World.touch,World.expandTo,
            World.charge,Meter.touch,Meter.charge,Meter.install,expand,hashGas,Bind.bind,Except.bind,Functor.map,Except.map,Pure.pure,Except.pure] <;> rfl
  all_goals cases args <;> rfl

theorem eval_agrees (i : Instruction) (op : LocalOp) (h : LocalOp.ofAction i.action = some op)
    (labels : Targets) (pc : UInt256) (w : World) (n : Nat) (args : List UInt256) :
    i.eval labels pc w n args =
      (op.eval i labels pc w.executionEnv (.ofWorld w) n args).map (fun x => x.2.eager x.1 w) := by
  let paid := fun s : Meter => op.paid pc w.executionEnv s n i.required args
  have normal : i.localEval pc w n args =
      (if n+i.produced > 1024+i.required then .error .StackOverflow
       else (Meter.ofWorld w |>.charge i.fee).bind paid : Except ExecutionException (Meter × MemoryCommand)).map
        (fun x => x.2.eager x.1 w) := by
    by_cases overflow : n+i.produced > 1024+i.required
    · simp [Instruction.localEval,overflow,Except.map]
    · by_cases fee : i.fee ≤ w.gasAvailable
      · simpa [Instruction.localEval,overflow,Meter.charge,Meter.ofWorld,fee,Except.bind,paid,Meter.install] using
          paid_agrees i op h pc w ⟨w.gasAvailable-i.fee,w.activeWords⟩ n args
      · simp [Instruction.localEval,overflow,Meter.charge,Meter.ofWorld,fee,Except.bind,Except.map]
  obtain ⟨act,fee,needed,produced,span⟩ := i
  cases act <;> try cases h
  all_goals try cases ‹Operation.EnvOps› <;> try cases h
  all_goals try cases ‹StateOp› <;> try cases h
  all_goals try exact normal
  case branch.refl c =>
    let edge : Branch := ⟨c,(pc+UInt256.ofNat span).toNat⟩
    cases result : edge.run labels ⟨args[0]?,args[1]?,n⟩ w.gasAvailable with
    | error e => simp [edge] at result; simp [Instruction.eval,LocalOp.eval,Meter.ofWorld,result,Except.map] <;> rfl
    | ok dest => simp [edge] at result; simp [Instruction.eval,LocalOp.eval,Meter.ofWorld,result,Except.map,MemoryCommand.eager,Meter.install] <;> rfl

end Decompiler.Proof.Memory
