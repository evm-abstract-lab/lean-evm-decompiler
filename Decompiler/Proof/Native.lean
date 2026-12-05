import Decompiler.Proof.Frame
import Decompiler.Proof.Instruction
import Decompiler.Proof.Execution
import Decompiler.Proof.CFG
import Decompiler.Proof.Translation

namespace Decompiler.Proof

open EvmSemantics EVM IR

/-- Only straight translation needs this invariant. Optimizations can prove
    preservation for different executable statements. -/
def Compiled (r : Runtime) : Prop :=
  r.body.Canonical ∧ ∀ p ∈ r.callers, p.body.Canonical

theorem compiled_start (b : Body) (input : Invocation) (ok : b.Canonical) : Compiled (Runtime.start b input) :=
  ⟨ok, by simp [Runtime.start]⟩

theorem active_ok {r : Runtime} (ok : Compiled r) : r.active.Canonical := by
  unfold Runtime.active Body.resolve
  split
  · exact ok.1
  · apply Body.compile_canonical

private theorem invoke_keeps {r : Runtime} (ok : Compiled r) (v : Values) (w : World) (req : CallRequest) :
    Compiled (r.invoke v w req) := by
  unfold Runtime.invoke
  dsimp only
  split
  · constructor
    · apply Body.compile_canonical
    · intro p h
      rcases List.mem_cons.mp h with h | h
      · subst p; exact ok.1
      · exact ok.2 _ h
  · exact ok

private theorem execute_keeps {r : Runtime} (ok : Compiled r) (i : Instruction) :
    Compiled (r.execute i) := by
  unfold Runtime.execute
  dsimp only
  split
  · exact ok
  · rename_i result _
    cases result <;> first | exact ok | (apply invoke_keeps; exact ok)

private theorem resume_keeps {r : Runtime} (ok : Compiled r) {p : ReturnPoint} {rest : List ReturnPoint}
    (parents : r.callers = p :: rest) : Compiled (r.resume p rest) := by
  have tail : ∀ f ∈ rest, f.body.Canonical := fun f h => ok.2 f (parents ▸ List.mem_cons_of_mem p h)
  have head : p.body.Canonical := ok.2 p (parents ▸ List.mem_cons_self ..)
  have restore (v out refund accounts sub) : Compiled (r.restore p rest v out refund accounts sub) := ⟨head,tail⟩
  unfold Runtime.resume Runtime.resumeWith
  dsimp only [Id.run, pure]
  repeat' first | exact ok | apply restore | split

theorem step_keeps {r : Runtime} (ok : Compiled r) : Compiled r.step := by
  have raw : Compiled r.rawStep := by
    unfold Runtime.rawStep
    dsimp only [Id.run, pure]
    split
    · cases parents : r.callers with
      | nil => exact ok
      | cons p rest => exact resume_keeps ok parents
    · split
      · split <;> exact ok
      · exact execute_keeps (r := {r with body := r.active}) ⟨active_ok ok,ok.2⟩ _
  unfold Runtime.step Runtime.pad
  dsimp only [Id.run, pure]
  repeat' first | exact raw | split

theorem native_step {r : Runtime} (ok : Compiled r) : r.step.observe = Osaka.next r.observe := by
  have image := active_image r
  have regular : (({r with body := r.active} : Runtime).execute (r.active.atPC r.pc)).observe =
      modelExecute r.active.image r.observe := by
    rw [execute_observe, active_ok ok r.pc, image.2]
    unfold modelExecute
    exact checkpoint_lower r.active.image r.observe (r.active.image.operationAt r.pc r.world.executionEnv.fork)
  rw [Runtime.step, pad_eq, raw_step r regular, step_eq r.active.image r.observe image.1]
  rfl

end Decompiler.Proof
