import Decompiler.DSL
import Decompiler.Structure

namespace Decompiler

def Recovery.baseline (source : ByteArray) : Program :=
  let ops := decode source.toList
  ⟨IR.Body.ofBytes source, .ops ops.toArray, (SSA.fragment 0 ⟨0,0,[]⟩ ops).lines,false,.concrete,{}⟩

def recoverProgram (source : ByteArray) (strategy : Structure.Strategy := .dispatcher) : Program :=
  let ops := decode source.toList
  let analysis := Graph.analyze (Graph.index source ops)
  let candidate : Program := ⟨IR.Body.ofBytes source, Structure.recover analysis strategy, (SSA.fragment 0 ⟨0,0,[]⟩ ops).lines,true,.concrete,analysis.memoryHints⟩
  if assemble candidate = some source then candidate else Recovery.baseline source

end Decompiler
