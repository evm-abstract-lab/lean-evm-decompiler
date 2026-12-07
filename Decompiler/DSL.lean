import Decompiler.Region
import Decompiler.IR.Body
import Decompiler.IR.Memory

namespace Decompiler

/-- One code image, its structured control regions and the SSA definitions
    used by those regions. Source bytes remain available to CODESIZE/CODECOPY. -/
structure Program where
  executable : IR.Body
  layout : Region
  sourceSSA : Array SSA.Line
  layoutRecovered : Bool := true
  memoryMode : IR.MemoryMode := .concrete
  memoryHints : Std.HashMap Nat IR.MemoryHint := {}
  memoryReport : Option MemoryValue.Report := none

def Program.code (p : Program) := p.executable.image

def Program.source (p : Program) := p.code.source

def Program.successors (p : Program) (pc : EvmSemantics.UInt256) := p.executable.successors pc

def Program.withValueFlow (p : Program) (flow : IR.DefUse) : Program :=
  {p with executable := {p.executable with valueFlow := flow}}

/-- Admission ties the layout and the SSA operands to this exact image. -/
def assemble (p : Program) : Option ByteArray := do
  let ops ← p.layout.lower 0
  guard (p.sourceSSA = (SSA.fragment 0 ⟨0,0,[]⟩ ops).lines)
  let raw := ops.flatMap Instr.encode
  guard (decode raw = ops)
  guard (raw = p.source.toList)
  return p.source

end Decompiler
