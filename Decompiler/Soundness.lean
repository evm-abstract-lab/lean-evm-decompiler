import Decompiler.Pass
import Decompiler.Proof.Program

namespace Decompiler

/-- Every Osaka invocation from PC zero has exactly the same finite observations
    in the optimized program. Its frame-local CFG covers every reachable normal transfer. -/
theorem decompile_sound {α : Type} (observe : List EvmSemantics.EVM.State → Option α)
    (source : ByteArray) (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher)
    (memoryContexts : Option Nat := none) :
    SoundFor observe source (decompile observe source passes strategy memoryContexts) :=
  Pass.fold_sound (Proof.recovered source strategy observe) (Pass.pipeline observe passes memoryContexts)

end Decompiler
