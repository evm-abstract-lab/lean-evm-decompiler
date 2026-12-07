import Decompiler.Soundness
import DecompilerBase.Contract

namespace Decompiler

/-- The public implementation satisfies the independently versioned full-trace
contract for every bytecode and every supported optimization configuration. -/
theorem decompile_correct (passes : List (Pass fullTrace) := [])
    (strategy : Structure.Strategy := .dispatcher) (memoryContexts : Option Nat := none) :
    DecompilerBase.Correct (fun source => decompile fullTrace source passes strategy memoryContexts) :=
  fun source => decompile_sound fullTrace source passes strategy memoryContexts

/-- Bundle the actual public implementation with its fixed-base proof. The
configuration changes the implementation, never the observation contract. -/
def certifiedDecompiler (passes : List (Pass fullTrace) := [])
    (strategy : Structure.Strategy := .dispatcher) (memoryContexts : Option Nat := none) :
    DecompilerBase.CertifiedDecompiler where
  compile := fun source => decompile fullTrace source passes strategy memoryContexts
  correct := decompile_correct passes strategy memoryContexts

end Decompiler
