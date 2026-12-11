import Decompiler.IR.Optimized.Run
import Decompiler.IR.ValueExecution

namespace Decompiler.Proof.ValueStack
open EvmSemantics EVM IR Flow

private theorem follow (r : Optimized.Runtime) (pc : UInt256) (v : Optimized.Values) (edge : Bool) :
    (r.follow pc v edge).values.observe = v.observe := by
  by_cases h : edge || r.body.image.targets.accepts pc.toNat <;> simp [Optimized.Runtime.follow,h]

theorem next_eq (r : Optimized.Runtime) (pc : UInt256) (i : Instruction) (ports : Plan (Optimized.ValueId r.values.definitions.size))
    (wires : ports = i.specialize r.values.names) (xs : List BoundWord) (input : xs.map Word.raw = r.values.observe)
    (mv : Motion) (simple : ¬(mv matches .invoke ..)) :
    (nextStack mv i xs).map Word.raw = (r.commit pc ports mv.toUpdate).values.observe := by
  have agree : Proof.mapPlan Word.raw (i.specialize xs) = Proof.mapPlan (r.values.word) ports := by
    rw [← Proof.specialize_map, input, wires]
    exact Proof.specialize_map i (r.values.word) r.values.names
  have rest := congrArg (·.remaining) agree
  change (i.specialize xs).remaining.map Word.raw = r.values.read ports.remaining at rest
  have move := congrArg (·.parallel) agree
  change ((i.specialize xs).parallel.map (List.map Word.raw)) = ports.parallel.map (List.map (r.values.word)) at move
  cases mv with
  | advance w v =>
    cases v <;> simp [nextStack,Motion.toUpdate,Optimized.Runtime.commit,follow,rest]
  | enter => simp [nextStack,Motion.toUpdate,Optimized.Runtime.commit,follow,rest]
  | parallel =>
    simp only [nextStack,Motion.toUpdate,Optimized.Runtime.commit,follow,Optimized.Values.observe_pass]
    cases left : (i.specialize xs).parallel <;> cases right : ports.parallel <;> simp_all [Optimized.Values.read]
  | halt w k keep => cases keep <;> simp [nextStack,Motion.toUpdate,Optimized.Runtime.commit,rest,input]
  | invoke => contradiction

/-- Rebinding uses the very same parallel edge move as the register kernel.
    A foreign frame starts with its own memory and formal parameters. -/
def committed (r : Optimized.Runtime) (pc : UInt256) (i : Instruction) (ports : Plan (Optimized.ValueId r.values.definitions.size))
    (wires : ports = i.specialize r.values.names) {bytes} (previous : Evidence r.values.observe bytes)
    (out : Outcome) : Option (Evidence (r.commit pc ports out.motion.toUpdate).values.observe out.memory.bytes) :=
  if h : out.motion matches .invoke .. then none else
    some ⟨⟨nextStack out.motion i previous.frame.stack,out.cells⟩,
      next_eq r pc i ports wires _ previous.stack_ok out.motion h,out.valid,{}⟩

def afterMessage (r : Optimized.Runtime) (pc : UInt256) (i : Instruction) (ports : Plan (Optimized.ValueId r.values.definitions.size))
    (wires : ports = i.specialize r.values.names) {bytes} (incoming : Evidence r.values.observe bytes)
    (update : Update) (m : MemoryRegisters) (cs : Cells UInt256 AccountAddress) (ok : ValueCells.Holds cs m.bytes) :
    Option (Evidence (r.commit pc ports update).values.observe m.bytes) := by
  let out : Outcome := ⟨.ofUpdate update,m,cs,ok⟩
  simpa only [out,Motion.roundtrip] using committed r pc i ports wires incoming out

end Decompiler.Proof.ValueStack
