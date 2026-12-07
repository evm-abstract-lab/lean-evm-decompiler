import EvmIR.DSL
import Decompiler.IR.Memory
import Decompiler.IR.DefUse
import Decompiler.Memory.RangeFlow

namespace Decompiler

/-- The exact HIR object interpreted by the fixed language. Optimization and
    analysis metadata stay in this implementation wrapper; they cannot redefine
    the inherited program's reference meaning. -/
structure Program extends toHIR : HIR.Program where
  memoryMode : IR.MemoryMode := .concrete
  memoryHints : Std.HashMap Nat IR.MemoryHint := {}
  memoryReport : Option MemoryValue.Report := none
  /-- A value-representation plan for the implementation executor and reading
      projection. The inherited HIR contains only the fixed language object. -/
  valueFlow : IR.DefUse := {}
  /-- Source-bound range/provenance analysis for the reading projection.
      This is separate from the executable memory operand certificate:
      neither its success nor its precision changes the stored HIR.
      Default decompilation leaves it empty; reading preparation fills it. -/
  memoryRanges : Option MemoryRangeFlow.Plan := none
  memoryRangeReport : Option MemoryRangeFlow.Report := none

def Program.code (p : Program) := p.executable.image

def Program.source (p : Program) := p.code.source

def Program.successors (p : Program) (pc : EvmSemantics.UInt256) := p.executable.successors pc

def Program.withValueFlow (p : Program) (flow : IR.DefUse) : Program :=
  {p with valueFlow := flow}

/-- Admission ties the layout and the SSA operands to this exact image. -/
def assemble (p : Program) : Option ByteArray := do
  let ops ← p.layout.lower 0
  guard (p.sourceSSA = (SSA.fragment 0 ⟨0,0,[]⟩ ops).lines)
  let raw := ops.flatMap Instr.encode
  guard (decode raw = ops)
  guard (raw = p.source.toList)
  return p.source

end Decompiler
