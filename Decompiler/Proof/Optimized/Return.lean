import Decompiler.Proof.Optimized.Relation
import Decompiler.Proof.Frame

namespace Decompiler.Proof.Optimized

open EvmSemantics EVM IR

set_option linter.unusedSimpArgs false

theorem active_image (r : IR.Optimized.Runtime) :
    r.active.image.source = r.world.executionEnv.code ∧ r.active.fork = r.world.executionEnv.fork := by
  unfold IR.Optimized.Runtime.active Body.resolve
  split
  · assumption
  · exact ⟨rfl,rfl⟩

theorem pad_eq (r next : IR.Optimized.Runtime) : (r.pad next).observe = Osaka.padFinalPush r.observe next.observe := by
  have code := (active_image r).1
  have sourcePC : r.observe.pc = r.pc := rfl
  have env (x : IR.Optimized.Runtime) : x.observe.executionEnv = x.world.executionEnv := rfl
  have running (x : IR.Optimized.Runtime) : x.observe.isRunning = x.running := rfl
  unfold IR.Optimized.Runtime.pad Osaka.padFinalPush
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
        | nil => simp [IR.Optimized.Runtime.observe,IR.Optimized.Values.observe,IR.Optimized.Values.read,names]
        | cons id rest =>
          have stack : next.observe.stack = (next.values.word id) :: next.values.read rest := by
            simp [IR.Optimized.Runtime.observe, IR.Optimized.Values.observe, IR.Optimized.Values.read, names]
          rw [stack]
          simp only [IR.Optimized.Runtime.observe,IR.Optimized.Values.observe_bind]

private theorem opt_pad_body (r next : IR.Optimized.Runtime) :
    (r.pad next).body = next.body := by
  unfold IR.Optimized.Runtime.pad
  dsimp only [Id.run, pure]
  repeat' first | rfl | split

private theorem ref_pad_body (r next : IR.Runtime) :
    (r.pad next).body = next.body := by
  unfold IR.Runtime.pad
  dsimp only [Id.run, pure]
  repeat' first | rfl | split

private theorem opt_pad_callers (r next : IR.Optimized.Runtime) :
    (r.pad next).callers = next.callers := by
  unfold IR.Optimized.Runtime.pad
  dsimp only [Id.run, pure]
  repeat' first | rfl | split

private theorem ref_pad_callers (r next : IR.Runtime) :
    (r.pad next).callers = next.callers := by
  unfold IR.Runtime.pad
  dsimp only [Id.run, pure]
  repeat' first | rfl | split

/-- Truncated PUSH padding changes only its produced word. Both representations
    preserve the same full observation, active body and suspended callers. -/
theorem pad_related {a an : IR.Optimized.Runtime} {b bn : IR.Runtime}
    (h : Related a b) (hn : Related an bn) : Related (a.pad an) (b.pad bn) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [opt_pad_body, ref_pad_body]; exact hn.body
  · rw [pad_eq, Decompiler.Proof.pad_eq, h.state, hn.state]
  · rw [opt_pad_callers, ref_pad_callers]; exact hn.frames

private theorem opt_resume_body (r : IR.Optimized.Runtime) (p : IR.Optimized.ReturnPoint) (outer : List IR.Optimized.ReturnPoint) :
    (r.resume p outer).body = if r.running then r.body else p.body := by
  cases halt : r.halt <;> cases addr : p.createAddress <;>
    simp [IR.Optimized.Runtime.resume, IR.Optimized.Runtime.resumeWith, IR.Optimized.Runtime.restore,
      IR.Optimized.Runtime.restoreBytes, IR.Optimized.Runtime.follow, IR.Optimized.Runtime.running, halt, addr]
  all_goals repeat' first | rfl | split

private theorem opt_resume_callers (r : IR.Optimized.Runtime) (p : IR.Optimized.ReturnPoint) (outer : List IR.Optimized.ReturnPoint) :
    (r.resume p outer).callers = if r.running then r.callers else outer := by
  cases halt : r.halt <;> cases addr : p.createAddress <;>
    simp [IR.Optimized.Runtime.resume, IR.Optimized.Runtime.resumeWith, IR.Optimized.Runtime.restore,
      IR.Optimized.Runtime.restoreBytes, IR.Optimized.Runtime.follow, IR.Optimized.Runtime.running, halt, addr]
  all_goals repeat' first | rfl | split

private theorem ref_resume_body (r : IR.Runtime) (p : IR.ReturnPoint) (outer : List IR.ReturnPoint) :
    (r.resume p outer).body = if r.running then r.body else p.body := by
  cases halt : r.halt <;> cases addr : p.createAddress <;>
    simp [IR.Runtime.resume, IR.Runtime.resumeWith, IR.Runtime.restore,
      IR.Runtime.restoreBytes, IR.Runtime.follow, IR.Runtime.running, halt, addr]
  all_goals repeat' first | rfl | split

private theorem ref_resume_callers (r : IR.Runtime) (p : IR.ReturnPoint) (outer : List IR.ReturnPoint) :
    (r.resume p outer).callers = if r.running then r.callers else outer := by
  cases halt : r.halt <;> cases addr : p.createAddress <;>
    simp [IR.Runtime.resume, IR.Runtime.resumeWith, IR.Runtime.restore,
      IR.Runtime.restoreBytes, IR.Runtime.follow, IR.Runtime.running, halt, addr]
  all_goals repeat' first | rfl | split

/-- Return handling chooses the same caller snapshot and result for CALL and
    CREATE, including revert, exception, deposit failure and the idle case. -/
theorem resume_related {a : IR.Optimized.Runtime} {b : IR.Runtime}
    (h : Related a b) {pa : IR.Optimized.ReturnPoint} {as : List IR.Optimized.ReturnPoint}
    {pb : IR.ReturnPoint} {bs : List IR.ReturnPoint}
    (ha : a.callers = pa :: as) (hb : b.callers = pb :: bs) :
    Related (a.resume pa as) (b.resume pb bs) := by
  have frame : pa.observe = pb.observe ∧
      as.map IR.Optimized.ReturnPoint.observe = bs.map IR.ReturnPoint.observe := by
    have same := h.callers
    simpa only [ha, hb, List.map_cons, List.cons.injEq] using same
  have bodies : pa.body = pb.body ∧ as.map (·.body) = bs.map (·.body) := by
    have same := h.frames
    simpa only [ha, hb, List.map_cons, List.cons.injEq] using same
  refine ⟨?_, ?_, ?_⟩
  · rw [opt_resume_body, ref_resume_body, h.running, h.body, bodies.1]
  · rw [Decompiler.Proof.Optimized.resume_eq, Decompiler.Proof.resume_eq,
      h.state, frame.1, frame.2]
  · rw [opt_resume_callers, ref_resume_callers, h.running]
    split
    · exact h.frames
    · exact bodies.2

end Decompiler.Proof.Optimized
