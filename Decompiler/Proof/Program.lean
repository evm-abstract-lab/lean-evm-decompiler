import Decompiler.Semantics
import Decompiler.Proof.MemoryPass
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

private theorem reachable_compiled {a r : Runtime} (path : a.Reaches r) (ready : Compiled a) : Compiled r := by
  induction path with
  | initial => exact ready
  | step _ _ ih => exact step_keeps ih

private theorem canonicalMachine {p : Program} {source : ByteArray} {α : Type}
    (observe : List State → Option α) (m : Machine) (hm : prepare p = some m)
    (code : m.runtime = source) (canonical : m.body.Canonical) : SoundFor observe source p := by
  have start (entry : Invocation) : (m.start entry).observe = entry.start source := by
    change entry.start m.runtime = _
    rw [code]
  have ready (entry : Invocation) : Compiled (m.start entry).erase  := by
    change Compiled (Runtime.start m.body entry)
    exact compiled_start _ _ canonical
  refine ⟨⟨m,hm,code⟩,?_,?_⟩
  · intro entry out
    constructor
    · rintro ⟨tail,path,h⟩
      rw [← start entry] at path h
      exact ⟨m,hm,tail,(Memory.traces _ _).mpr ((traces _ (ready entry) tail).mp path),h⟩
    · rintro ⟨other,ho,tail,path,h⟩
      obtain rfl := Option.some.inj (hm.symm.trans ho)
      unfold Behaves runs
      rw [← start entry]
      exact ⟨tail,(traces _ (ready entry) tail).mpr ((Memory.traces _ _).mp path),h⟩
  · intro other ho entry r reachable running live depth
    obtain rfl := Option.some.inj (hm.symm.trans ho)
    have atRuntime := Memory.reaches reachable
    have ok := reachable_compiled atRuntime (ready entry)
    have active : ¬r.erase.done := by
      change ¬r.shell.done
      simp [Runtime.done,Runtime.running,show r.shell.halt = .Running from running]
    have edge := (source_step_iff r.erase ok _).mpr ⟨active,rfl⟩
    change r.step.erase.pc.toNat ∈ r.erase.active.successors r.erase.pc
    rw [Memory.step_eq,canonical_successors r.erase.active (active_ok ok) r.erase.pc, (active_image r.erase).2]
    have live' : r.erase.step.halt = .Running := Memory.step_eq r ▸ (show r.step.erase.halt = .Running from live)
    have depth' : r.erase.callers.length = r.erase.step.callers.length := Memory.step_eq r ▸ (show r.erase.callers.length = r.step.erase.callers.length from depth)
    exact successor_mem _ r.erase.observe r.erase.step.observe (active_image r.erase).1 edge running live' (by simpa [Runtime.observe] using depth'.symm)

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
  exact canonicalMachine observe m hm code (body ▸ Body.compile_canonical _)

/-- Install a register representation on an admitted canonical body. The
    register readback and frame simulation quantify over the entire use plan. -/
theorem valueFlow_preserves {α : Type} {observe : List State → Option α} {code : ByteArray} {p : Program}
    (sound : SoundFor observe code p) (flow : DefUse)
    (same : p.executable.statements = (Body.compile p.code p.executable.fork).statements) :
    SoundFor observe code (p.withValueFlow flow) := by
  obtain ⟨m,prepared,source⟩ := sound.installed
  have data : m = machine p ∧ prepare (p.withValueFlow flow) = some (machine (p.withValueFlow flow)) := by
    unfold prepare at prepared ⊢
    change _ ∧ (do
      guard (p.executable.fork = EvmSemantics.Fork.Osaka)
      let _ ← assemble p
      pure (machine (p.withValueFlow flow))) = _
    cases h : guard (p.executable.fork = EvmSemantics.Fork.Osaka) (f := Option) <;>
      cases a : assemble p <;> simp_all [Bind.bind,Option.bind]
  obtain ⟨rfl,hm⟩ := data
  apply canonicalMachine observe _ hm source
  intro pc
  change p.executable.statements[pc.toNat]?.getD _ = _
  rw [same]
  exact Body.compile_canonical _ _ pc

end Decompiler.Proof
