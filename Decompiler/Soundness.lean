import Decompiler.Pass
import Decompiler.Proof.Program

namespace Decompiler

/-- Every Osaka invocation from PC zero has exactly the same finite observations
    in the optimized program. Its frame-local CFG covers every reachable normal transfer. -/
theorem decompile_sound {α : Type} (observe : List EvmSemantics.EVM.State → Option α)
    (source : ByteArray) (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher) :
    SoundFor observe source (decompile observe source passes strategy) :=
  Pass.fold_sound ((Pass.specializeMemory observe).preserves _ _ (Proof.recovered source strategy observe)) passes

end Decompiler
