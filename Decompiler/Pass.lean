import Decompiler.Proof.ValueFlow
import Decompiler.Recovery
import Decompiler.Memory.Analysis
import Decompiler.Memory.Text
import Decompiler.IR.EntryFlow

namespace Decompiler

open EvmSemantics.EVM

/-- Every pass preserves admission, the chosen finite observations and CFG coverage. -/
structure Pass {α : Type} (observe : List State → Option α) where
  run : ByteArray → Program → Program
  preserves : ∀ code ir, SoundFor observe code ir → SoundFor observe code (run code ir)

theorem Pass.fold_sound {α : Type} {observe : List State → Option α} {code : ByteArray}
    {ir : Program} (sound : SoundFor observe code ir) (passes : List (Pass observe)) :
    SoundFor observe code (passes.foldl (fun p pass => pass.run code p) ir) := by
  apply List.foldlRecOn (motive := SoundFor observe code) passes
  · exact sound
  · intro p ih pass _
    exact pass.preserves code p ih


def Pass.promoteMemory {α : Type} (observe : List State → Option α) : Pass observe where
  run := fun _ p => {p with memoryMode := .words (MemoryAnalysis.analyze p.source p.sourceSSA), memoryReport := none}
  preserves := fun _ p h => Proof.Memory.preserves h (.words (MemoryAnalysis.analyze p.source p.sourceSSA)) none

/-- Indexed word registers and segmented byte projections use numeric facts
    only as guarded specializations; all remaining inputs execute exactly. -/
def Pass.specializeMemory {α : Type} (observe : List State → Option α) : Pass observe where
  run := fun _ p => {p with memoryMode := MemoryAnalysis.specialize p.source p.sourceSSA p.memoryHints, memoryReport := none}
  preserves := fun _ _ h => Proof.Memory.preserves h _ none

/-- Publish must-values only after closing every successor. Stale/partial
    numeric hints cannot be used to construct this table. -/
def Pass.propagateValues {α : Type} (observe : List State → Option α) (contextLimit : Option Nat := none) : Pass observe where
  run := fun _ p =>
    let (plan,report) := MemoryValue.Plan.withReport p.executable contextLimit
    let mode := if plan.rows.isEmpty then match p.memoryMode with
      | .checked uses hints _ => .regions uses hints
      | other => other
    else match p.memoryMode with
      | .concrete => .checked #[] #[] plan
      | .words uses => .checked uses #[] plan
      | .regions uses hints | .checked uses hints _ => .checked uses hints plan
    {p with memoryMode := mode, memoryReport := some report}
  preserves := fun _ _ h => Proof.Memory.preserves h _ _

/-- Wire consumers to their reaching definitions after the byte operands
    have been certified. An edited body keeps its existing wiring. -/
def Pass.simplifyValues {α : Type} (observe : List State → Option α) : Pass observe where
  run := fun _ p =>
    if p.executable.statements = (IR.Body.compile p.code p.executable.fork).statements then
      let mode := p.memoryMode.forBody p.executable
      let writers := mode.writers
      let at_ := fun pc =>
        let r := mode.ruleAt pc
        let parts := r.bytes.map fun xs => xs.zipIdx.map fun (op,k) =>
          (r.byteSources[k]?.join,match op with | .input n => some n | _ => none)
        let stable := r.bytes.any fun xs => xs.zipIdx.all fun (op,k) => match op with
          | .argument _ => (r.byteSources[k]?.join).isSome
          | _ => true
        {word := r.wordSource, bytes := parts, immutableBytes := stable
         inputWrite := r.stored.bind (fun op => match op with | .input n => some n | _ => none)
         hiddenStore := r.internalStore && !writers.contains pc : IR.MemoryUses}
      let code := p.sourceSSA.toList.map (·.instruction)
      let entries := IR.EntryFlow.analyze (Graph.index p.source code)
      let flow := IR.DefUse.compile p.source code entries at_
      p.withValueFlow flow
    else p
  preserves := by
    intro code p sound
    dsimp only
    split
    · exact Proof.valueFlow_preserves sound _
    · exact sound

/-- Range and reaching-definition facts are implementation-owned reading
    metadata. A closed certificate may improve the presentation; a failed
    analysis keeps explicit memory operations. The actual stored language
    object and the executable operand certificate stay the same. -/
def Pass.propagateMemoryRanges {α : Type} (observe : List State → Option α) : Pass observe where
  run := fun _ p =>
    let (plan,report) := MemoryRangeFlow.analyze p.executable
    {p with memoryRanges := plan, memoryRangeReport := some report}
  preserves := by
    intro code p sound
    apply (Proof.LanguageBoundary.soundFor_iff _ _ _).mpr
    exact (Proof.LanguageBoundary.soundFor_iff observe code p).mp sound

def Pass.pipeline {α : Type} (observe : List State → Option α) (additional : List (Pass observe)) (contextLimit : Option Nat := none) :=
  Pass.specializeMemory observe :: Pass.propagateValues observe contextLimit :: Pass.simplifyValues observe ::
    Pass.propagateMemoryRanges observe :: additional

def decompile {α : Type} (observe : List State → Option α) (runtime : ByteArray)
    (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher)
    (memoryContexts : Option Nat := none) : Program :=
  (Pass.pipeline observe passes memoryContexts).foldl
    (fun ir pass => pass.run runtime ir) (recoverProgram runtime strategy)


end Decompiler
