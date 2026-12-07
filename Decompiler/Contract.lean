import Decompiler.Soundness
import DecompilerBase.Contract

namespace Decompiler

/-- The public implementation satisfies the independently versioned full-trace
contract for every bytecode and every supported optimization configuration. -/
theorem decompile_correct (passes : List (Pass fullTrace) := [])
    (strategy : Structure.Strategy := .dispatcher) (memoryContexts : Option Nat := none) :
    DecompilerBase.Correct (fun source => (decompile fullTrace source passes strategy memoryContexts).toHIR) :=
  fun source => decompile_hir_sound fullTrace source passes strategy memoryContexts

/-- The actual optimized preparation path accepts this output and remains
    bound to the source. Execution correspondence alone must not bypass the
    public runner's admission step. -/
theorem decompile_admitted (source : ByteArray)
    (passes : List (Pass fullTrace) := []) (strategy : Structure.Strategy := .dispatcher)
    (memoryContexts : Option Nat := none) :
    prepare (decompile fullTrace source passes strategy memoryContexts) =
      some (machine (decompile fullTrace source passes strategy memoryContexts)) ∧
    (machine (decompile fullTrace source passes strategy memoryContexts)).runtime = source := by
  obtain ⟨m, ready, code⟩ := (decompile_sound fullTrace source passes strategy memoryContexts).installed
  have same : machine (decompile fullTrace source passes strategy memoryContexts) = m := by
    unfold prepare at ready
    obtain ⟨_, _, body⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp body
    exact Option.some.inj result
  rw [same]
  exact ⟨ready, code⟩

/-- The public optimized runner must implement that exact inherited language
    object. The base fixes the trace relation and independently binds these
    transition, stopping and observation constants during acceptance. -/
theorem decompile_execution_correct (source : ByteArray)
    (passes : List (Pass fullTrace) := []) (strategy : Structure.Strategy := .dispatcher)
    (memoryContexts : Option Nat := none) (entry : Invocation) :
    DecompilerBase.ExecutionCorrect
      ((machine (decompile fullTrace source passes strategy memoryContexts)).start entry)
      IR.Activation.step IR.Activation.done IR.Activation.observe
      ((HIR.machine (decompile fullTrace source passes strategy memoryContexts).toHIR).start entry) :=
  Proof.LanguageBoundary.execution_correct _ entry

/-- Bundle the actual public implementation with its fixed-base proof. The
configuration changes the implementation, never the observation contract. -/
def certifiedDecompiler (passes : List (Pass fullTrace) := [])
    (strategy : Structure.Strategy := .dispatcher) (memoryContexts : Option Nat := none) :
    DecompilerBase.CertifiedDecompiler where
  compile := fun source => (decompile fullTrace source passes strategy memoryContexts).toHIR
  correct := decompile_correct passes strategy memoryContexts

end Decompiler
