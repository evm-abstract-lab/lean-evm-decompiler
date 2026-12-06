import Decompiler.Proof.MemoryPass
import Decompiler.Recovery
import Decompiler.Memory.Analysis

namespace Decompiler

open EvmSemantics.EVM

/-- Every pass preserves admission, the chosen finite observations and CFG coverage. -/
structure Pass {α : Type} (observe : List State → Option α) where
  run : ByteArray → Program → Program
  preserves : ∀ code ir, SoundFor observe code ir → SoundFor observe code (run code ir)

def Pass.promoteMemory {α : Type} (observe : List State → Option α) : Pass observe where
  run := fun _ p => {p with memoryMode := .words (MemoryAnalysis.analyze p.source p.sourceSSA)}
  preserves := fun _ p h => Proof.Memory.preserves h (.words (MemoryAnalysis.analyze p.source p.sourceSSA))

/-- Indexed word registers and segmented byte projections use numeric facts
    only as guarded specializations; all remaining inputs execute exactly. -/
def Pass.specializeMemory {α : Type} (observe : List State → Option α) : Pass observe where
  run := fun _ p => {p with memoryMode := MemoryAnalysis.specialize p.source p.sourceSSA p.memoryHints}
  preserves := fun _ _ h => Proof.Memory.preserves h _

def decompile {α : Type} (observe : List State → Option α) (runtime : ByteArray)
    (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher) : Program :=
  passes.foldl (fun ir pass => pass.run runtime ir) ((Pass.specializeMemory observe).run runtime (recoverProgram runtime strategy))

end Decompiler
