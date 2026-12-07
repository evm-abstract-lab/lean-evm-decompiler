import Decompiler.Pass
import Decompiler.Proof.Program
import Decompiler.Proof.LanguageBoundary

namespace Decompiler

/-- Every Osaka invocation from PC zero has exactly the same finite observations
    in the optimized program. Its frame-local CFG covers every reachable normal transfer. -/
theorem decompile_sound {α : Type} (observe : List EvmSemantics.EVM.State → Option α)
    (source : ByteArray) (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher)
    (memoryContexts : Option Nat := none) :
    SoundFor observe source (decompile observe source passes strategy memoryContexts) :=
  Pass.fold_sound (Proof.recovered source strategy observe) (Pass.pipeline observe passes memoryContexts)

/-- The inherited HIR object is the actual semantic output of the public
    decompiler. Its meaning comes from the independent language package and its
    source-relative obligations from the independent base. -/
theorem decompile_hir_sound {α : Type} (observe : List EvmSemantics.EVM.State → Option α)
    (source : ByteArray) (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher)
    (memoryContexts : Option Nat := none) :
    HIR.SoundFor observe source (decompile observe source passes strategy memoryContexts).toHIR :=
  (Proof.LanguageBoundary.soundFor_iff observe source _).mp
    (decompile_sound observe source passes strategy memoryContexts)

end Decompiler
