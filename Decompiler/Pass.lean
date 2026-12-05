import Decompiler.Semantics
import Decompiler.Recovery

namespace Decompiler

open EvmSemantics.EVM

/-- A pass may remove a spurious behavior. It must preserve every source
    behavior required by the pipeline's chosen observation. -/
structure Pass {α : Type} (observe : List State → Option α) where
  run : ByteArray → Program → Program
  preserves : ∀ code ir, SoundFor observe code ir → SoundFor observe code (run code ir)

def decompile {α : Type} (observe : List State → Option α) (runtime : ByteArray)
    (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher) : Program :=
  passes.foldl (fun ir pass => pass.run runtime ir) (recoverProgram runtime strategy)

theorem Pass.fold_sound {α : Type} {observe : List State → Option α} {code : ByteArray}
    {ir : Program} (sound : SoundFor observe code ir) (passes : List (Pass observe)) :
    SoundFor observe code (passes.foldl (fun p pass => pass.run code p) ir) := by
  apply List.foldlRecOn (motive := SoundFor observe code) passes
  · exact sound
  · intro p ih pass _
    exact pass.preserves code p ih

end Decompiler
