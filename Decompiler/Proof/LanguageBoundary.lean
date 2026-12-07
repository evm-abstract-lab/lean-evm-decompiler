import Decompiler.Proof.MemoryPass
import Decompiler.Proof.Optimized.Simulation
import DecompilerBase.Contract
import DecompilerBase.Execution

namespace Decompiler

open EvmSemantics EVM IR

/-- The implementation's machine carries optimization metadata; its language
    object is the same executable and structured layout accepted by the base. -/
def Machine.toHIR (m : Machine) : HIR.Machine :=
  ⟨m.body, m.suggestions, m.payloads⟩

namespace Proof.LanguageBoundary

@[simp] theorem assemble_toHIR (p : Program) : HIR.assemble p.toHIR = assemble p := rfl

@[simp] theorem machine_toHIR (p : Program) :
    (machine p).toHIR = HIR.machine p.toHIR := rfl

@[simp] theorem start_toHIR (m : Machine) (entry : Invocation) :
    Optimized.Related (m.start entry).erase (m.toHIR.start entry) := by
  unfold Machine.start
  rw [Memory.erase_pack]
  exact Optimized.start_related m.body entry m.valueFlow

/-- The compact value bank and the memory representation may differ from the
    reference registers. Their initial full-state observations and every
    subsequent checkpoint still agree. -/
theorem machine_traces (m : Machine) (entry : Invocation) (xs : List State) :
    (m.start entry).Trace xs ↔ (m.toHIR.start entry).Trace xs :=
  (Memory.traces _ _).trans (Optimized.traces (start_toHIR m entry) xs)

@[simp] theorem prepare_toHIR (p : Program) :
    HIR.prepare p.toHIR = (prepare p).map Machine.toHIR := by
  unfold HIR.prepare prepare
  rw [assemble_toHIR]
  cases guard (p.executable.fork = .Osaka) (f := Option) <;>
    cases assemble p <;>
    simp [machine_toHIR, Option.bind, Bind.bind, Pure.pure]

/-- Forgetting optimization metadata preserves every finite observation. This
    is proved for every editable program, not only the decompiler's output. -/
theorem allows_iff (p : Program) (entry : Invocation) {α : Type}
    (observe : List State → Option α) (out : α) :
    Allows p entry observe out ↔ HIR.Allows p.toHIR entry observe out := by
  unfold Allows HIR.Allows
  rw [prepare_toHIR]
  cases ready : prepare p with
  | none => simp
  | some m =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    constructor <;> rintro ⟨tail, path, output⟩
    · refine ⟨tail, (machine_traces m entry tail).mp path, ?_⟩
      have initial : (m.start entry).observe = (m.toHIR.start entry).observe :=
        (start_toHIR m entry).state
      simpa only [initial] using output
    · refine ⟨tail, (machine_traces m entry tail).mpr path, ?_⟩
      have initial : (m.start entry).observe = (m.toHIR.start entry).observe :=
        (start_toHIR m entry).state
      simpa only [initial] using output

/-- The architecture migration preserves all three former obligations:
    admission/source identity, bidirectional observations, and actual normal
    in-frame CFG coverage. No validity premise or reduced observer is added. -/
theorem soundFor_iff {α : Type} (observe : List State → Option α)
    (source : ByteArray) (p : Program) :
    SoundFor observe source p ↔ HIR.SoundFor observe source p.toHIR := by
  cases ready : prepare p with
  | none =>
    constructor
    · intro h
      obtain ⟨m, hm, _⟩ := h.installed
      simp [ready] at hm
    · intro h
      obtain ⟨m, hm, _⟩ := h.installed
      simp [prepare_toHIR, ready] at hm
  | some m =>
    have prepared : HIR.prepare p.toHIR = some m.toHIR := by
      simp [prepare_toHIR, ready]
    constructor
    · intro h
      obtain ⟨other, ho, code⟩ := h.installed
      obtain rfl := Option.some.inj (ready.symm.trans ho)
      refine ⟨⟨m.toHIR, prepared, code⟩, ?_, ?_⟩
      · intro entry out
        exact (h.behavior entry out).trans (allows_iff p entry observe out)
      · intro other ho entry r path running live depth
        obtain rfl := Option.some.inj (prepared.symm.trans ho)
        obtain ⟨a, apath, related⟩ := Optimized.lift_reaches (start_toHIR m entry) path
        obtain ⟨s, reachable, eq⟩ := Memory.lift_reaches apath
        have same : Optimized.Related s.erase r := by simpa only [eq] using related
        have next : Optimized.Related s.step.erase r.step := by
          rw [Memory.step_eq]
          exact same.step
        have edge := h.controlFlow m ready entry s reachable
          (same.halt.trans running) (next.halt.trans live)
          (same.callers_length.trans (depth.trans next.callers_length.symm))
        change s.step.erase.pc.toNat ∈ s.erase.active.successors s.erase.pc at edge
        rwa [next.pc, same.active, same.pc] at edge
    · intro h
      obtain ⟨other, ho, code⟩ := h.installed
      obtain rfl := Option.some.inj (prepared.symm.trans ho)
      refine ⟨⟨m, ready, code⟩, ?_, ?_⟩
      · intro entry out
        exact (h.behavior entry out).trans (allows_iff p entry observe out).symm
      · intro other ho entry r path running live depth
        obtain rfl := Option.some.inj (ready.symm.trans ho)
        obtain ⟨b, reachable, related⟩ :=
          Optimized.reaches (start_toHIR m entry) (Memory.reaches path)
        have next : Optimized.Related r.step.erase b.step := by
          rw [Memory.step_eq]
          exact related.step
        have edge := h.controlFlow m.toHIR prepared entry b reachable
          (related.halt.symm.trans running) (next.halt.symm.trans live)
          (related.callers_length.symm.trans (depth.trans next.callers_length))
        change r.step.erase.pc.toNat ∈ r.erase.active.successors r.erase.pc
        rwa [next.pc, related.active, related.pc]

/-- The independently owned execution relation is instantiated with the actual
    optimized transition, stop flag and full-state observation functions. -/
theorem executionTrace_iff (a : Activation) (xs : List State) :
    DecompilerBase.ExecutionTrace Activation.step Activation.done Activation.observe a xs ↔
      a.Trace xs := by
  induction xs generalizing a with
  | nil => exact ⟨fun _ => .nil _, fun _ => .nil _⟩
  | cons state tail ih =>
    constructor
    · intro path
      cases path with
      | step active rest => exact .step active ((ih a.step).mp rest)
    · intro path
      cases path with
      | step active rest => exact .step active ((ih a.step).mpr rest)

/-- Optimized execution implements the fixed language for any output object;
    callers do not need to trust the implementation-owned `Allows` predicate. -/
theorem execution_correct (p : Program) (entry : Invocation) :
    DecompilerBase.ExecutionCorrect ((machine p).start entry)
      Activation.step Activation.done Activation.observe
      ((HIR.machine p.toHIR).start entry) := by
  refine ⟨(start_toHIR (machine p) entry).state, ?_⟩
  intro tail
  exact (executionTrace_iff _ _).trans (machine_traces (machine p) entry tail)

end Proof.LanguageBoundary
end Decompiler
