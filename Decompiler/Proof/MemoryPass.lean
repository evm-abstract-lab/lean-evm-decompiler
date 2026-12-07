import Decompiler.Semantics
import Decompiler.Proof.Activation

namespace Decompiler.Proof.Memory
open EvmSemantics EVM Decompiler.IR

theorem traces (a : Activation) (xs : List State) : a.Trace xs ↔ a.erase.Trace xs := by
  induction xs generalizing a with
  | nil => exact ⟨fun _ => .nil _, fun _ => .nil _⟩
  | cons s tail ih =>
    constructor
    · intro path
      cases path with
      | step active rest =>
        have h := (ih a.step).mp rest
        change Optimized.Runtime.Trace a.step.erase tail at h
        rw [step_eq] at h
        have out := Optimized.Runtime.Trace.step (r := a.erase) active h
        simpa only [Activation.observe,step_eq] using out
    · intro path
      cases path with
      | step active rest =>
        rw [← step_eq] at rest
        have out := Activation.Trace.step (a := a) active ((ih a.step).mpr rest)
        simpa only [Activation.observe,step_eq] using out

theorem reaches {a r : Activation} (path : a.Reaches r) : a.erase.Reaches r.erase := by
  induction path with
  | initial => exact .initial
  | step _ live ih => rw [step_eq]; exact .step ih live

theorem lift_reaches {a : Activation} {r : Optimized.Runtime} (path : a.erase.Reaches r) :
    ∃ r' : Activation, a.Reaches r' ∧ r'.erase = r := by
  induction path with
  | initial => exact ⟨a,.initial,rfl⟩
  | step _ live ih =>
    obtain ⟨r',path,rfl⟩ := ih
    exact ⟨r'.step,.step path live,step_eq _⟩

private theorem prepared (p : Program) (mode : MemoryMode) (report : Option MemoryValue.Report) :
    prepare {p with memoryMode := mode, memoryReport := report} =
      (prepare p).map (fun m => {m with memoryMode := mode}) := by
  unfold prepare
  cases h : guard (p.executable.fork = .Osaka) (f := Option) <;> cases a : assemble p <;>
    simp [show assemble {p with memoryMode := mode, memoryReport := report} = assemble p from rfl, a, machine,
      Option.bind, Bind.bind, Pure.pure]

/-- The proof quantifies over arbitrary editable programs and observation
    functions. Choosing a memory representation preserves the actual CFG. -/
theorem preserves {α} {observe : List State → Option α} {code : ByteArray} {p : Program}
    (h : SoundFor observe code p) (mode : MemoryMode) (report : Option MemoryValue.Report := p.memoryReport) :
    SoundFor observe code {p with memoryMode := mode, memoryReport := report} := by
  obtain ⟨⟨m,ready,source⟩,beh,edges⟩ := h
  let m' : Machine := {m with memoryMode := mode}
  have ready' : prepare {p with memoryMode := mode, memoryReport := report} = some m' := by simp [prepared,ready,m']
  refine ⟨⟨m',ready',source⟩,?_,?_⟩
  · intro entry out
    rw [beh]
    unfold Allows
    simp only [ready,ready',Option.some.injEq,exists_eq_left']
    constructor <;> rintro ⟨tail,trace,output⟩
    · exact ⟨tail,(traces (m'.start entry) _).mpr ((traces (m.start entry) _).mp trace),output⟩
    · exact ⟨tail,(traces (m.start entry) _).mpr ((traces (m'.start entry) _).mp trace),output⟩
  · intro m₂ hm entry r path live normal depth
    obtain rfl := Option.some.inj (ready'.symm.trans hm)
    have erased : (m.start entry).erase.Reaches r.erase := reaches (a := m'.start entry) path
    obtain ⟨s,hs,eq⟩ := lift_reaches erased
    have next : s.step.erase = r.step.erase := by rw [step_eq,eq,step_eq]
    have halts := congrArg Optimized.Runtime.halt eq
    have nextH := congrArg Optimized.Runtime.halt next
    have here := congrArg (fun x : Optimized.Runtime => x.callers.length) eq
    have there := congrArg (fun x : Optimized.Runtime => x.callers.length) next
    have edge := edges m ready entry s hs (halts.trans live) (nextH.trans normal)
      (here.trans (depth.trans there.symm))
    change s.step.erase.pc.toNat ∈ s.erase.active.successors s.erase.pc at edge
    rwa [next,eq] at edge

end Decompiler.Proof.Memory
