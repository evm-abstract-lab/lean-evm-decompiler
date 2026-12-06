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

/-- Publish must-values only after closing every successor. Stale/partial
    numeric hints cannot be used to construct this table. -/
def Pass.propagateValues {α : Type} (observe : List State → Option α) : Pass observe where
  run := fun _ p =>
    let plan := MemoryValue.Plan.build p.executable
    let mode := if plan.rows.isEmpty then p.memoryMode else match p.memoryMode with
      | .concrete => .checked #[] #[] plan
      | .words uses => .checked uses #[] plan
      | .regions uses hints | .checked uses hints _ => .checked uses hints plan
    {p with memoryMode := mode}
  preserves := fun _ _ h => Proof.Memory.preserves h _

def Pass.pipeline {α : Type} (observe : List State → Option α) (additional : List (Pass observe)) :=
  Pass.specializeMemory observe :: Pass.propagateValues observe :: additional

def decompile {α : Type} (observe : List State → Option α) (runtime : ByteArray)
    (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher) : Program :=
  (Pass.pipeline observe passes).foldl
    (fun ir pass => pass.run runtime ir) (recoverProgram runtime strategy)

end Decompiler
