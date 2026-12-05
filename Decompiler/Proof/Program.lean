import Decompiler.Semantics
import Decompiler.Pass
import Decompiler.Proof.Successors

namespace Decompiler.Proof

open EvmSemantics EVM IR

private theorem notDone {s t : State} (step : EVM.Step s t) : ¬s.isDone := by
  intro done
  by_cases hr : s.halt = .Running
  · simp [State.isDone, State.isRunning, State.isHalted, hr] at done
  · have empty : s.callStack = [] := by
      cases hs : s.callStack <;> simp_all [State.isDone]
    exact step.not_from_done hr empty

private theorem done_eq (r : Runtime) : r.observe.isDone = r.done := by
  change (!r.running && (r.callers.map ReturnPoint.observe).isEmpty) = (!r.running && r.callers.isEmpty)
  cases r.callers <;> rfl

private theorem source_step_iff (r : Runtime) (ok : Compiled r) (t : State) :
    Osaka.Step r.observe t ↔ ¬r.done ∧ r.step.observe = t := by
  constructor
  · rintro ⟨raw,step,rfl⟩
    refine ⟨done_eq r ▸ notDone step,?_⟩
    exact (native_step ok).trans (congrArg (Osaka.padFinalPush r.observe) (step_complete step))
  · rintro ⟨active,rfl⟩
    exact ⟨stepF r.observe, stepF_sound _ (done_eq r ▸ active), native_step ok⟩

private theorem traces (r : Runtime) (ok : Compiled r) (states : List State) :
    Prefix Osaka.Step r.observe states ↔ r.Trace states := by
  induction states generalizing r with
  | nil => exact ⟨fun _ => .nil _, fun _ => .nil _⟩
  | cons t tail ih =>
    constructor
    · intro source
      cases source with
      | step head rest =>
        obtain ⟨active,eq⟩ := (source_step_iff r ok t).mp head
        subst t
        exact .step active ((ih r.step (step_keeps ok)).mp rest)
    · intro ir
      cases ir with
      | step active rest =>
        exact .step ((source_step_iff r ok _).mpr ⟨active,rfl⟩)
          ((ih r.step (step_keeps ok)).mpr rest)

theorem recovered (source : ByteArray) (strategy : Structure.Strategy)
    {α : Type} (observe : List State → Option α) :
    SoundFor observe source (recoverProgram source strategy) := by
  let p := recoverProgram source strategy
  have encoded : assemble p = some source := assemble_recoverProgram source strategy
  have image : p.executable = Body.ofBytes source := recover_executable source strategy
  have fork : p.executable.fork = .Osaka := image ▸ rfl
  have prepared : ∃ m, prepare p = some m ∧ m.body = Body.ofBytes source := by
    simp [prepare, encoded, fork, guard]
    exact image
  obtain ⟨m,hm,body⟩ := prepared
  have code : m.runtime = source := by simp [Machine.runtime, Machine.code, body, Body.ofBytes, Body.compile, Code.compile]
  have start (entry : Invocation) : (m.start entry).observe = entry.start source := by
    change entry.start m.runtime = _
    rw [code]
  have ready (entry : Invocation) : Compiled (m.start entry) :=
    compiled_start _ _ (body ▸ Body.compile_canonical _)
  refine ⟨⟨m,hm,code⟩,?_,?_⟩
  · intro entry out
    constructor
    · rintro ⟨tail,path,h⟩
      rw [← start entry] at path h
      exact ⟨m,hm,tail,(traces _ (ready entry) tail).mp path,h⟩
    · rintro ⟨other,ho,tail,path,h⟩
      obtain rfl := Option.some.inj (hm.symm.trans ho)
      unfold Behaves runs
      rw [← start entry]
      exact ⟨tail,(traces _ (ready entry) tail).mpr path,h⟩
  · intro other ho entry r reachable running live depth
    obtain rfl := Option.some.inj (hm.symm.trans ho)
    have ok : Compiled r := by
      clear running live depth
      induction reachable with
      | initial => exact ready entry
      | step _ _ ih => exact step_keeps ih
    have active : ¬r.done := by simp [Runtime.done,Runtime.running,running]
    have edge := (source_step_iff r ok _).mpr ⟨active,rfl⟩
    rw [canonical_successors r.active (active_ok ok) r.pc, (active_image r).2]
    exact successor_mem _ r.observe r.step.observe (active_image r).1 edge running live (by simpa [Runtime.observe] using depth.symm)

end Decompiler.Proof

namespace Decompiler

open EvmSemantics.EVM

theorem Pass.fold_sound {α : Type} {observe : List State → Option α} {code : ByteArray}
    {ir : Program} (sound : SoundFor observe code ir) (passes : List (Pass observe)) :
    SoundFor observe code (passes.foldl (fun p pass => pass.run code p) ir) := by
  apply List.foldlRecOn (motive := SoundFor observe code) passes
  · exact sound
  · intro p ih pass _
    exact pass.preserves code p ih

end Decompiler
