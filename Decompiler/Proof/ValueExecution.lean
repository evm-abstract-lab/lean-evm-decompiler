import Decompiler.Proof.ValueCommand
import Decompiler.Proof.MemoryOp

namespace Decompiler.Proof.Memory
open EvmSemantics EVM IR

theorem commit_eq (mode : MemoryMode) (r : Optimized.Runtime) (m : MemoryRegisters) (s : Meter)
    (next : UInt256) (ports : Plan (Optimized.ValueId r.values.definitions.size)) (cmd : MemoryCommand) (use : MemoryUse) (hint : MemoryHint) :
    (Activation.mk (r.commit next ports (cmd.virtual s r.world m r.pc.toNat use hint).1) (cmd.virtual s r.world m r.pc.toNat use hint).2 mode [] none).erase =
      (r.withBytes m.bytes).commit next ports (cmd.eager s (r.withBytes m.bytes).world) := by
  have write (p : Nat) (f : Fragment) : (m.define p f r.pc.toNat).heap.bytes =
      MachineState.writeBytes m.heap.bytes f.bytes p := MemoryRegisters.define_bytes ..
  have store (p : Nat) (v : UInt256) : (m.store p v r.pc.toNat).heap.bytes =
      MachineState.writeBytes m.heap.bytes (be32 v) p := MemoryRegisters.store_bytes ..
  cases cmd <;> simp only [MemoryCommand.virtual, MemoryCommand.eager, slice_eq, range_eq, MemoryRegisters.remember_heap,
    MemoryRegisters.bytes,write,store, (m.resolve _ _ _).correct,
    Activation.erase, Optimized.Runtime.commit, Optimized.Runtime.follow, Optimized.Runtime.withBytes, Meter.install] <;> rfl

set_option linter.unusedSimpArgs false in
private theorem event_commit (r : Optimized.Runtime) (m : MemoryRegisters) (s : Meter) (pc : UInt256)
    (ports : Plan (Optimized.ValueId r.values.definitions.size)) (e : Flow.Event) (use : MemoryUse) (hint : MemoryHint)
    (cs : Flow.Cells UInt256 AccountAddress) (valid : ValueCells.Holds cs m.bytes) (bound : e.Operands m.bytes) :
    let out := e.run s r.world m r.pc.toNat use hint cs valid bound
    (r.commit pc ports out.motion.toUpdate).withBytes out.memory.bytes =
      (r.withBytes m.bytes).commit pc ports (e.erase.eager s (r.withBytes m.bytes).world) := by
  have residual (c : MemoryCommand) :
      let out := Flow.ordinary c s r.world m r.pc.toNat use hint cs valid
      (r.commit pc ports out.motion.toUpdate).withBytes out.memory.bytes =
        (r.withBytes m.bytes).commit pc ports (c.eager s (r.withBytes m.bytes).world) := by
    have ref := commit_eq .concrete r m s pc ports c use hint
    unfold Flow.ordinary
    dsimp only
    split <;> simpa only [Flow.Motion.roundtrip,Activation.erase] using ref
  cases e with
  | native => exact residual _
  | store p v => exact commit_eq .concrete r m s pc ports (.store p.raw.toNat v.raw) use hint
  | bind => rfl
  | load p =>
    cases bound with
    | none => exact residual _
    | some binding =>
      have eq := binding.property
      simp only [Flow.Event.run,Flow.Event.erase,Flow.Motion.toUpdate,Option.map_some,Optimized.Runtime.commit,
        Optimized.Runtime.withBytes,Optimized.Runtime.follow,MemoryRegisters.bytes,MemoryRegisters.remember_heap,MemoryCommand.eager,
        Meter.install,eq] <;> rfl
  | hash p n =>
    cases bound with
    | none => exact residual _
    | some b =>
      simp only [Flow.Event.run,Flow.Event.erase,Flow.Motion.toUpdate,Option.map_some,Flow.Word.raw,Optimized.Runtime.commit,
        Optimized.Runtime.withBytes,Optimized.Runtime.follow,MemoryCommand.eager,Meter.install,b.property] <;> rfl
  | log p n fields =>
    cases bound with
    | none => exact residual _
    | some b =>
      simp only [Flow.Event.run,Flow.Event.erase,Flow.Motion.toUpdate,Option.map_none,Optimized.Runtime.commit,Optimized.Runtime.withBytes,
        Optimized.Runtime.follow,MemoryCommand.eager,Meter.install,b.property] <;> rfl
  | finish kind p n =>
    cases bound with
    | none => exact residual _
    | some b =>
      simp only [Flow.Event.run,Flow.Event.erase,Flow.Motion.toUpdate,Optimized.Runtime.commit,Optimized.Runtime.withBytes,
        Optimized.Runtime.follow,MemoryCommand.eager,Meter.install,b.property] <;> rfl

theorem executeFlow_eq (a : Activation) (i : Instruction)
    (compute : Nat → List UInt256 → Except ExecutionException (Meter × MemoryCommand))
    (decorate : List Flow.BoundWord → MemoryCommand → Flow.Event)
    (uses : ∀ xs c, (decorate xs c).uses xs)
    (agrees : ∀ n args, i.eval a.erase.body.image.targets a.erase.pc a.erase.world n args =
      (compute n args).map fun x => x.2.eager x.1 a.erase.world)
    (marks : ∀ n args meter c, compute n (args.map Flow.Word.raw) = .ok (meter,c) →
      (decorate args c).erase = c) :
    (a.executeFlow i compute decorate uses).erase = a.erase.execute i := by
  let r := a.shell
  let f := a.bindings
  let tags := (i.specialize f.frame.stack).inputs
  let pick := Optimized.select r.body r.flow r.pc i r.values.names r.scheduled
  have inputs : tags.map Flow.Word.raw = r.values.read pick.ports.inputs := by
    have h : Proof.mapPlan Flow.Word.raw (i.specialize f.frame.stack) =
        Proof.mapPlan (r.values.word) pick.ports := by
      rw [← Proof.specialize_map,f.stack_ok,pick.agrees]
      exact Proof.specialize_map i _ _
    exact congrArg (·.inputs) h
  unfold Activation.executeFlow Optimized.Runtime.execute
  dsimp only
  rw [agrees]
  change Activation.erase (match compute r.values.names.length (tags.map Flow.Word.raw) with
    | .error e => _ | .ok (s,c) => _) =
    match (compute r.values.names.length (r.values.read pick.ports.inputs)).map (fun x => x.2.eager x.1 a.erase.world) with
    | .error e => _ | .ok u => _
  rw [← inputs]
  cases run : compute r.values.names.length (tags.map Flow.Word.raw) with
  | error => rfl
  | ok pair =>
    obtain ⟨s,c⟩ := pair
    have eq := event_commit {r with scheduled := pick.rest} a.memory s (r.pc+UInt256.ofNat i.span) pick.ports
      (decorate tags c) (a.mode.useAt r.pc.toNat) (a.mode.hintAt r.pc.toNat)
      f.frame.cells f.cells_ok (f.next.operands _ (ValueInputs.uses_stack (uses tags c)))
    rw [marks _ _ _ _ run] at eq
    exact eq

end Decompiler.Proof.Memory
