import Decompiler.Semantics
import Decompiler.Proof.Native

namespace Decompiler

open EvmSemantics EVM IR

private theorem resolve_ok (b : Body) (ok : b.Canonical) (env : ExecutionEnv) : (b.resolve env).Canonical := by
  unfold Body.resolve
  split
  · exact ok
  · apply Body.compile_canonical

private theorem frame_roundtrip (resolve : ExecutionEnv → Body) (f : Frame) :
    (ReturnPoint.ofFrame resolve f).observe = f := by
  cases f; simp [ReturnPoint.ofFrame,ReturnPoint.observe]

private theorem import_roundtrip (b : Body) (s : State) : (Runtime.ofState b s).observe = s := by
  cases s
  simp [Runtime.ofState, Runtime.observe, List.map_map, Function.comp_def, frame_roundtrip]

/-- A debugger can rebind a supplied physical checkpoint as SSA parameters.
    The root-invocation theorem uses the persistent activation directly. -/
theorem Machine.step_eq_reference (m : Machine) (canonical : m.body.Canonical) (s : State) :
    m.step s = Osaka.next s := by
  have ready : Proof.Compiled (Runtime.ofState m.body s) := by
    constructor
    · apply resolve_ok _ canonical
    · intro p mem
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp mem
      exact resolve_ok _ canonical f.executionEnv
  exact (Proof.native_step ready).trans (congrArg Osaka.next (import_roundtrip _ _))

end Decompiler
