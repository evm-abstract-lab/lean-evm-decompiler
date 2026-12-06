import Decompiler.DSL
import Decompiler.Structure

namespace Decompiler

def Recovery.baseline (source : ByteArray) : Program :=
  let ops := decode source.toList
  {executable := IR.Body.ofBytes source, layout := .ops ops.toArray,
   sourceSSA := (SSA.fragment 0 ⟨0,0,[]⟩ ops).lines, layoutRecovered := false}

def recoverProgram (source : ByteArray) (strategy : Structure.Strategy := .dispatcher) : Program :=
  let ops := decode source.toList
  let analysis := Graph.analyze (Graph.index source ops)
  let candidate : Program := {
    executable := IR.Body.ofBytes source, layout := Structure.recover analysis strategy
    sourceSSA := (SSA.fragment 0 ⟨0,0,[]⟩ ops).lines, memoryHints := analysis.memoryHints}
  if assemble candidate = some source then candidate else Recovery.baseline source

end Decompiler
