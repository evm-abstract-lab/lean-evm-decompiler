import Decompiler.Recovery

namespace Decompiler.IR

open EvmSemantics EVM

/-- The unoptimized translator specializes every physical site. Later passes
    may replace executable statements and prove their own preservation. -/
def Body.Canonical (b : Body) : Prop :=
  ∀ pc, b.atPC pc = Instruction.lower b.fork (b.image.operationAt pc b.fork)

theorem Body.compile_canonical (image : Code) (fork : Fork := .Osaka) : (compile image fork).Canonical := by
  intro pc
  unfold atPC compile
  by_cases h : pc.toNat < image.source.size
  · simp [Code.operationAt, h]
  · have past : image.sourceInstruction pc.toNat = some (.STOP,none) := by
      simp [Code.sourceInstruction, Decode.decodeAt, h]
    simp [h,Code.operationAt,past]
    rfl

end Decompiler.IR

namespace Decompiler

private theorem assemble_baseline (source : ByteArray) : assemble (Recovery.baseline source) = some source := by
  simp [assemble, Recovery.baseline, Region.lower_decoded, decode_encode, guard, Program.source, Program.code, IR.Body.ofBytes, IR.Body.compile, IR.Code.compile]

theorem assemble_recoverProgram (source : ByteArray) (strategy : Structure.Strategy := .dispatcher) :
    assemble (recoverProgram source strategy) = some source := by
  unfold recoverProgram
  dsimp only
  split
  · assumption
  · exact assemble_baseline source

theorem recover_executable (source : ByteArray) (strategy : Structure.Strategy) :
    (recoverProgram source strategy).executable = IR.Body.ofBytes source := by
  unfold recoverProgram
  dsimp only
  split <;> rfl

end Decompiler
