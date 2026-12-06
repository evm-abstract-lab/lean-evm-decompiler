import Decompiler.Proof.Registers
import Decompiler.Proof.MemoryOp
import Decompiler.Proof.BufferOp
import Decompiler.Proof.WorldOp
import Decompiler.Proof.ReturnMemory

namespace Decompiler.Proof.Memory
open EvmSemantics EVM Decompiler.IR

@[simp] theorem erase_pack (mode : MemoryMode) (r : Runtime) : (Activation.pack mode r).erase = r := by
  rfl

private theorem commit_eq (mode : MemoryMode) (r : Runtime) (m : MemoryRegisters) (s : Meter)
    (next : UInt256) (ports : Plan (Fin r.values.definitions.size)) (cmd : MemoryCommand) (use : MemoryUse) (hint : MemoryHint) :
    (Activation.mk (r.commit next ports (cmd.virtual s r.world m r.pc.toNat use hint).1) (cmd.virtual s r.world m r.pc.toNat use hint).2 mode []).erase =
      (r.withBytes m.bytes).commit next ports (cmd.eager s (r.withBytes m.bytes).world) := by
  have write (p : Nat) (f : Fragment) : (m.define p f r.pc.toNat).heap.bytes =
      MachineState.writeBytes m.heap.bytes f.bytes p := MemoryRegisters.define_bytes ..
  have store (p : Nat) (v : UInt256) : (m.store p v r.pc.toNat).heap.bytes =
      MachineState.writeBytes m.heap.bytes (be32 v) p := MemoryRegisters.store_bytes ..
  cases cmd <;> simp only [MemoryCommand.virtual, MemoryCommand.eager, slice_eq, range_eq, MemoryRegisters.remember_heap,
    MemoryRegisters.bytes,write,store, (m.resolve _ _ _).correct,
    Activation.erase, Runtime.commit, Runtime.follow, Runtime.withBytes, Meter.install] <;> rfl

private theorem executeWith_eq (a : Activation) (i : Instruction)
    (compute : Nat → List UInt256 → Except ExecutionException (Meter × MemoryCommand))
    (agrees : ∀ n args, i.eval a.erase.body.image.targets a.erase.pc a.erase.world n args =
      (compute n args).map fun x => x.2.eager x.1 a.erase.world) :
    (a.executeWith i compute).erase = a.erase.execute i := by
  unfold Activation.executeWith Runtime.execute
  dsimp only
  rw [agrees]
  let r := a.shell
  let pick := r.body.select r.pc i r.values.names r.scheduled
  let result := compute r.values.names.length (r.values.read pick.ports.inputs)
  change Activation.erase (match result with | .error e => _ | .ok (s,c) => _) =
    match result.map (fun x => x.2.eager x.1 a.erase.world) with | .error e => _ | .ok u => _
  cases result with
  | error e => rfl
  | ok pair =>
    obtain ⟨s,c⟩ := pair
    exact commit_eq a.mode {r with scheduled := pick.rest} a.memory s _ pick.ports c _ _

theorem execute_eq (a : Activation) (i : Instruction) (op : LocalOp) (h : LocalOp.ofAction i.action = some op) :
    (a.execute i op).erase = a.erase.execute i :=
  executeWith_eq a i _ (eval_agrees i op h _ _ a.erase.world)

theorem buffer_eq (a : Activation) (i : Instruction) (op : BufferOp) (h : BufferOp.ofAction i.action = some op) :
    (a.buffer i op).erase = a.erase.execute i :=
  executeWith_eq a i _ (Buffer.eval_eq i op h _ _ a.erase.world)

theorem world_eq (a : Activation) (i : Instruction) (op : IR.WorldOp) (h : IR.WorldOp.ofAction i.action = some op) :
    (a.worldOp i op).erase = a.erase.execute i :=
  executeWith_eq a i _ (WorldOp.command_eq i op h _ _ a.erase.world)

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
  unfold Activation.message Runtime.execute
  dsimp only
  rw [reader,eval]
  split <;> rename_i x eq <;> rw [eq] <;> rfl

private theorem normal_step (r : Runtime) (running : r.running = true)
    (pre : Precompile.isPrecompileWithConfig r.world.executionEnv.precompileConfig r.world.executionEnv.fork
      r.world.executionEnv.codeAddr = false) (pad : r.active.image.padding[r.pc.toNat]?.getD 0 = 0) :
    r.step = ({r with body := r.active} : Runtime).execute (r.active.atPC r.pc) := by
  simp [Runtime.step, Runtime.pad,Runtime.rawStep, running,pre,pad]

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
