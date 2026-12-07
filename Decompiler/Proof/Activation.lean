import Decompiler.Proof.ValueExecution
import Decompiler.Proof.BufferOp
import Decompiler.Proof.WorldOp
import Decompiler.Proof.ReturnMemory

namespace Decompiler.Proof.Memory
open EvmSemantics EVM Decompiler.IR

@[simp] theorem erase_pack (mode : MemoryMode) (r : Optimized.Runtime) : (Activation.pack mode r).erase = r := by
  rfl

private theorem executeWith_eq (a : Activation) (i : Instruction)
    (compute : Nat → List UInt256 → Except ExecutionException (Meter × MemoryCommand))
    (agrees : ∀ n args, i.eval a.erase.body.image.targets a.erase.pc a.erase.world n args =
      (compute n args).map fun x => x.2.eager x.1 a.erase.world) :
    (a.executeWith i compute).erase = a.erase.execute i := by
  unfold Activation.executeWith Optimized.Runtime.execute
  dsimp only
  rw [agrees]
  let r := a.shell
  let pick := Optimized.select r.body r.flow r.pc i r.values.names r.scheduled
  let result := compute r.values.names.length (r.values.read pick.ports.inputs)
  change Activation.erase (match result with | .error e => _ | .ok (s,c) => _) =
    match result.map (fun x => x.2.eager x.1 a.erase.world) with | .error e => _ | .ok u => _
  cases result with
  | error e => rfl
  | ok pair =>
    obtain ⟨s,c⟩ := pair
    exact commit_eq a.mode {r with scheduled := pick.rest} a.memory s _ pick.ports c _ _

theorem execute_eq (a : Activation) (i : Instruction) (op : LocalOp) (h : LocalOp.ofAction i.action = some op) :
    (a.execute i op).erase = a.erase.execute i := by
  unfold Activation.execute
  dsimp only
  split
  · exact executeFlow_eq a i _ _ (ValueInputs.local_uses op a.shell.world.executionEnv.caller) (eval_agrees i op h _ _ a.erase.world)
      (ValueCommand.local_eq op i _ _ _ _)
  · exact executeWith_eq a i _ (eval_agrees i op h _ _ a.erase.world)

theorem buffer_eq (a : Activation) (i : Instruction) (op : BufferOp) (h : BufferOp.ofAction i.action = some op) :
    (a.buffer i op).erase = a.erase.execute i := by
  unfold Activation.buffer
  dsimp only
  split
  · exact executeFlow_eq a i _ _ (ValueInputs.buffer_uses op) (Buffer.eval_eq i op h _ _ a.erase.world)
      (ValueCommand.buffer_eq op i _ _ _ _ _)
  · exact executeWith_eq a i _ (Buffer.eval_eq i op h _ _ a.erase.world)

theorem world_eq (a : Activation) (i : Instruction) (op : IR.WorldOp) (h : IR.WorldOp.ofAction i.action = some op) :
    (a.worldOp i op).erase = a.erase.execute i := by
  unfold Activation.worldOp
  dsimp only
  split
  · exact executeFlow_eq a i _ (fun _ c => Flow.Event.native c) (by intros; trivial) (WorldOp.command_eq i op h _ _ a.erase.world) (by intros; rfl)
  · exact executeWith_eq a i _ (WorldOp.command_eq i op h _ _ a.erase.world)

private theorem message_eq (a : Activation) (i : Instruction) (op : Operation.SystemOps)
    (at_ : i.action = .system op) : (a.message i op).erase = a.erase.execute i := by
  have reader : (fun p n => a.memory.heap.slice p n (a.mode.useAt a.erase.pc.toNat)) =
      MachineState.readPadded a.erase.world.memory := by
    funext p n; exact slice_eq ..
  have eval (arity) (args : List UInt256) :
      i.message op a.erase.world arity args (MachineState.readPadded a.erase.world.memory) =
        i.eval a.erase.body.image.targets a.erase.pc a.erase.world arity args := by
    obtain ⟨act,fee,need,produced,span⟩ := i
    obtain rfl := at_
    cases op <;> rfl
  unfold Activation.message Optimized.Runtime.execute
  dsimp only
  split <;> rename_i x step
  all_goals
    have selected := step
    rw [reader,eval] at selected
    rw [selected]
    first | rfl | (split <;> rfl)

private theorem normal_step (r : Optimized.Runtime) (running : r.running = true)
    (pre : Precompile.isPrecompileWithConfig r.world.executionEnv.precompileConfig r.world.executionEnv.fork
      r.world.executionEnv.codeAddr = false) (pad : r.active.image.padding[r.pc.toNat]?.getD 0 = 0) :
    r.step = ({r with body := r.active, flow := r.activeFlow} : Optimized.Runtime).execute (r.active.atPC r.pc) := by
  simp [Optimized.Runtime.step, Optimized.Runtime.pad,Optimized.Runtime.rawStep, running,pre,pad]

/-- Reification commutes with every checkpoint for any editable body, including
    exceptional exits and transitions between activations. -/
theorem step_eq (a : Activation) : a.step.erase = a.erase.step := by
  unfold Activation.step
  dsimp only [Id.run,pure]
  split
  · rename_i n h; exact resume_sound a n h
  · split
    · rename_i eligible
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at eligible
      obtain ⟨⟨⟨_,running⟩,normal⟩,padding⟩ := eligible
      split
      · rename_i op found
        rw [execute_eq _ _ _ found,normal_step a.erase running normal padding]; rfl
      · split
        · rename_i op found
          rw [buffer_eq _ _ _ found,normal_step a.erase running normal padding]; rfl
        · split
          · rename_i op found
            rw [world_eq _ _ _ found,normal_step a.erase running normal padding]; rfl
          · split
            · rename_i op found
              rw [message_eq _ _ _ found,normal_step a.erase running normal padding]; rfl
            · rfl
    · rfl

end Decompiler.Proof.Memory
