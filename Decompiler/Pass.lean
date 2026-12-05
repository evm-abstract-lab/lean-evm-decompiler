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

def decompile {α : Type} (observe : List State → Option α) (runtime : ByteArray)
    (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher) : Program :=
  passes.foldl (fun ir pass => pass.run runtime ir) ((Pass.promoteMemory observe).run runtime (recoverProgram runtime strategy))

end Decompiler
