import Decompiler.Semantics
import Decompiler.Recovery

namespace Decompiler

open EvmSemantics.EVM

/-- Every pass preserves admission, the chosen finite observations and CFG coverage. -/
structure Pass {α : Type} (observe : List State → Option α) where
  run : ByteArray → Program → Program
  preserves : ∀ code ir, SoundFor observe code ir → SoundFor observe code (run code ir)

def decompile {α : Type} (observe : List State → Option α) (runtime : ByteArray)
    (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher) : Program :=
  passes.foldl (fun ir pass => pass.run runtime ir) (recoverProgram runtime strategy)

end Decompiler
