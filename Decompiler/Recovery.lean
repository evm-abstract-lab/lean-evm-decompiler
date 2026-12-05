import Decompiler.DSL
import Decompiler.Structure

namespace Decompiler

/-- Total fallback independent of graph discovery, its budgets and the region
    checker. The checked bindings retain every physical operation in source order. -/
private def baseline (runtime : ByteArray) : Program :=
  let ops := decode runtime.data.toList
  [⟨.verbatim ops,(SSA.fragment 0 ⟨0,0,[]⟩ ops).lines⟩]

private theorem assemble_baseline (runtime : ByteArray) : assemble (baseline runtime) = some runtime := by
  simp [assemble, baseline, lowerFrom, Form.lower, decode_encode, guard]

/-- The proposal and its admission are separate: candidates can change freely,
    but the executable entry only adopts a well-formed, source-faithful tree. -/
private def propose (runtime : ByteArray) (strategy : Structure.Strategy) : Program :=
  let ops := decode runtime.data.toList
  let image := Graph.index runtime ops
  let tree := Structure.recover (Graph.analyze image) strategy
  [⟨.control tree,(SSA.fragment 0 ⟨0,0,[]⟩ ops).lines⟩]

def recoverProgram (runtime : ByteArray) (strategy : Structure.Strategy := .dispatcher) : Program :=
  let p := propose runtime strategy
  if assemble p = some runtime then p else baseline runtime

theorem assemble_recoverProgram (runtime : ByteArray) (strategy : Structure.Strategy := .dispatcher) :
    assemble (recoverProgram runtime strategy) = some runtime := by
  by_cases h : assemble (propose runtime strategy) = some runtime
  · simpa only [recoverProgram, if_pos h] using h
  · simpa only [recoverProgram, if_neg h] using assemble_baseline runtime

end Decompiler
