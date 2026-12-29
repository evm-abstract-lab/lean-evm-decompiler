import Decompiler.Osaka
import Decompiler.Proof.Readback
import Decompiler.Proof.Checkpoint

namespace Decompiler.Proof

open EvmSemantics EVM IR

set_option linter.unusedSimpArgs false

theorem active_image (r : Runtime) :
    r.active.image.source = r.world.executionEnv.code ∧ r.active.fork = r.world.executionEnv.fork := by
  unfold Runtime.active Body.resolve
  split
  · assumption
  · exact ⟨rfl,rfl⟩

theorem pad_eq (r next : Runtime) : (r.pad next).observe = Osaka.padFinalPush r.observe next.observe := by
  have code := (active_image r).1
  have sourcePC : r.observe.pc = r.pc := rfl
  have env (x : Runtime) : x.observe.executionEnv = x.world.executionEnv := rfl
  have running (x : Runtime) : x.observe.isRunning = x.running := rfl
  unfold Runtime.pad Osaka.padFinalPush
  simp only [r.active.image.padding_ok, code, missingAt, sourcePC, env, running, Id.run, pure]
  cases byte : r.world.executionEnv.code[r.pc.toNat]? with
  | none => rfl
  | some b =>
    dsimp only
    by_cases skipPad : (pushWidth b - (r.world.executionEnv.code.size-(r.pc.toNat+1)) == 0 ||
        !r.running || !next.running) = true
    · simp only [ite_eq_left skipPad]
    · simp only [ite_eq_right skipPad]
      by_cases pre : Precompile.isPrecompileWithConfig r.world.executionEnv.precompileConfig
          r.world.executionEnv.fork r.world.executionEnv.codeAddr = true
      · simp only [ite_eq_left pre, show r.observe.fork = r.world.executionEnv.fork from rfl]
      · simp only [show r.observe.fork = r.world.executionEnv.fork from rfl, ite_eq_right pre]
        cases names : next.values.names with
        | nil => simp [Runtime.observe,Values.observe,Values.read,names]
        | cons id rest =>
          have stack : next.observe.stack = next.values.definitions[id] :: next.values.read rest := by
            simp [Runtime.observe, Values.observe, Values.read, names]
          rw [stack]
          simp only [Runtime.observe,Values.observe_bind]

theorem raw_step (r : Runtime)
    (normal : (({r with body := r.active} : Runtime).execute (r.active.atPC r.pc)).observe =
       modelExecute r.active.image r.observe) :
    r.rawStep.observe = modelStep r.active.image r.observe := by
  have halts : r.observe.halt = r.halt := rfl
  have env : r.observe.executionEnv = r.world.executionEnv := rfl
  have fork : r.observe.fork = r.world.executionEnv.fork := rfl
  have gas : r.observe.gasAvailable = r.world.gasAvailable := rfl
  cases mode : r.halt with
  | Running =>
    simp only [Runtime.rawStep, Runtime.running, modelStep, halts, mode, env, fork, gas, Id.run, pure,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases pre : Precompile.isPrecompileWithConfig r.world.executionEnv.precompileConfig
        r.world.executionEnv.fork r.world.executionEnv.codeAddr = true
    · simp only [dite_eq_left pre]
      cases Precompile.runWithConfig r.world.executionEnv.precompileConfig r.world.executionEnv.fork
          r.world.executionEnv.codeAddr r.world.executionEnv.calldata r.world.gasAvailable pre <;> rfl
    · simp only [dite_eq_right pre]
      simpa only [mode] using normal
  | _ =>
    cases callers : r.callers <;>
      simp only [Runtime.rawStep, Runtime.running, modelStep, halts, mode, callers, Id.run, pure,
        Bool.not_false, beq_iff_eq, bne_iff_ne, reduceCtorEq, not_false_eq_true, ↓reduceIte, resume_eq,
        show r.observe.callStack = r.callers.map ReturnPoint.observe from rfl,
        List.map_nil, List.map_cons] <;> rfl

end Decompiler.Proof
