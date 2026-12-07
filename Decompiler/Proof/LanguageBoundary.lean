import Decompiler.Proof.MemoryPass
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
    (m.start entry).erase = m.toHIR.start entry := by
  exact Memory.erase_pack _ _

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
    · exact ⟨tail, (Memory.traces _ _).mp path, output⟩
    · exact ⟨tail, (Memory.traces _ _).mpr path, output⟩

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
        have erased : (m.start entry).erase.Reaches r := by
          simpa only [start_toHIR] using path
        obtain ⟨s, reachable, eq⟩ := Memory.lift_reaches erased
        have next : s.step.erase = r.step := by rw [Memory.step_eq, eq]
        have halts := congrArg Runtime.halt eq
        have nextH := congrArg Runtime.halt next
        have here := congrArg (fun x : Runtime => x.callers.length) eq
        have there := congrArg (fun x : Runtime => x.callers.length) next
        have edge := h.controlFlow m ready entry s reachable
          (halts.trans running) (nextH.trans live)
          (here.trans (depth.trans there.symm))
        change s.step.erase.pc.toNat ∈ s.erase.active.successors s.erase.pc at edge
        rwa [next, eq] at edge
    · intro h
      obtain ⟨other, ho, code⟩ := h.installed
      obtain rfl := Option.some.inj (prepared.symm.trans ho)
      refine ⟨⟨m, ready, code⟩, ?_, ?_⟩
      · intro entry out
        exact (h.behavior entry out).trans (allows_iff p entry observe out).symm
      · intro other ho entry r path running live depth
        obtain rfl := Option.some.inj (ready.symm.trans ho)
        have reachable : (m.toHIR.start entry).Reaches r.erase := by
          simpa only [start_toHIR] using Memory.reaches path
        have live' : r.erase.step.halt = .Running :=
          Memory.step_eq r ▸ (show r.step.erase.halt = .Running from live)
        have depth' : r.erase.callers.length = r.erase.step.callers.length :=
          Memory.step_eq r ▸ (show r.erase.callers.length = r.step.erase.callers.length from depth)
        have edge := h.controlFlow m.toHIR prepared entry r.erase reachable running live' depth'
        change r.step.erase.pc.toNat ∈ r.erase.active.successors r.erase.pc
        rwa [Memory.step_eq]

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
  refine ⟨rfl, ?_⟩
  intro tail
  exact (executionTrace_iff _ _).trans (Memory.traces _ _)

end Proof.LanguageBoundary
end Decompiler
