import Decompiler.Proof.MemoryOp

namespace Decompiler.Proof.Memory
open EvmSemantics EVM Decompiler.IR

@[simp] theorem erase_pack (mode : MemoryMode) (r : Runtime) : (Activation.pack mode r).erase = r := by
  rfl

private theorem commit_eq (mode : MemoryMode) (r : Runtime) (m : IR.Memory) (s : Meter)
    (next : UInt256) (ports : Plan (Fin r.values.definitions.size)) (cmd : MemoryCommand) (use : MemoryUse) :
    (Activation.mk (r.commit next ports (cmd.virtual s r.world m r.pc.toNat use).1) (cmd.virtual s r.world m r.pc.toNat use).2 mode).erase =
      (r.withBytes m.bytes).commit next ports (cmd.eager s (r.withBytes m.bytes).world) := by
  cases cmd <;> simp only [MemoryCommand.virtual, MemoryCommand.eager, load_eq, slice_eq, store_eq,
    Activation.erase, Runtime.commit, Runtime.follow, Runtime.withBytes, Meter.install] <;> rfl

theorem execute_eq (a : Activation) (i : Instruction) (op : LocalOp) (h : LocalOp.ofAction i.action = some op) :
    (a.execute i op).erase = a.erase.execute i := by
  unfold Activation.execute Runtime.execute
  dsimp only
  rw [eval_agrees i op h]
  let r := a.shell
  let pick := r.body.select r.pc i r.values.names r.scheduled
  let result := op.eval i r.body.image.targets r.pc r.world.executionEnv (.ofWorld r.world)
    r.values.names.length (r.values.read pick.ports.inputs)
  change Activation.erase (match result with | .error e => _ | .ok (s,c) => _) =
    match result.map (fun x => x.2.eager x.1 a.erase.world) with | .error e => _ | .ok u => _
  cases result with
  | error e => rfl
  | ok pair =>
    obtain ⟨s,c⟩ := pair
    exact commit_eq a.mode {r with scheduled := pick.rest} a.memory s _ pick.ports c _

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
  · rename_i eligible
    split
    · rename_i op found
      rw [execute_eq _ _ _ found]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at eligible
      obtain ⟨⟨⟨_,running⟩,normal⟩,padding⟩ := eligible
      rw [normal_step a.erase running normal padding]
      rfl
    · exact erase_pack ..
  · exact erase_pack ..

end Decompiler.Proof.Memory
