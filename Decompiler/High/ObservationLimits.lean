import Decompiler.High.ObservationLimits.FaultContrast
import Decompiler.High
import Decompiler.Contract

/-!
Consequences for the public structured compiler. No computation is
changed. The formal and reading commands agree on rejection, while the
actual executable HIR survives with its original full-trace guarantee.
-/
namespace Decompiler.High.ObservationLimits
open DecompilerBase.Structured

theorem no_formal {src : ByteArray} (bad : Obstruction src)
    (profile : Reading.Profile) (text : String) :
    commandWith profile true src ≠ .ok text :=
  fun ok => no_text bad text (commandWith_sound ok)

theorem no_pair {src : ByteArray} (bad : Obstruction src)
    (profile : Reading.Profile) (text reading : String) :
    commandPair profile src ≠ .ok (text,reading) :=
  fun ok => no_text bad text (commandPair_sound ok).1

theorem no_replay {src : ByteArray} (bad : Obstruction src) (text : String) :
    verifyText src text = false := by
  cases accepted : verifyText src text with
  | false => rfl
  | true => exact (no_text bad text (verifyText_sound accepted)).elim

theorem same_diagnostic {src : ByteArray} (bad : Obstruction src) (profile : Reading.Profile) :
    ∃ err, (generateWith profile src).high = .error err ∧
      commandPair profile src = .error err ∧
      ∀ full, commandWith profile full src = .error err := by
  cases h : (generateWith profile src).high with
  | ok out => exact (no_output bad out (generatedWith h)).elim
  | error e =>
    refine ⟨e,rfl,?_,?_⟩
    · rw [commandPair_correct,h]; rfl
    · intro full
      rw [commandWith_correct profile full,h]; rfl

/-- This obstruction concerns only the structured projection. The HIR
    is exactly the public decompiler's stored object and its optimized
    execution is still admitted for the original source. -/
theorem hir_only {src : ByteArray} (bad : Obstruction src) (profile : Reading.Profile) :
    let p := Decompiler.decompile fullTrace src
    let out := generateWith profile src
    out.hir = p.toHIR ∧ HIR.SoundFor fullTrace src out.hir ∧
      Decompiler.prepare p = some (Decompiler.machine p) ∧ (Decompiler.machine p).runtime = src ∧
      (∀ inv : Invocation, DecompilerBase.ExecutionCorrect
        ((Decompiler.machine p).start inv) IR.Activation.step IR.Activation.done IR.Activation.observe
        ((HIR.machine p.toHIR).start inv)) ∧
      ∃ e, out.high = .error e := by
  obtain ⟨_,correct⟩ := generateWith_correct profile
  have delivered := correct src
  obtain ⟨e,refused,_⟩ := same_diagnostic bad profile
  have installed := decompile_admitted src
  exact ⟨delivered.1,delivered.2.1,installed.1,installed.2,
    fun inv => decompile_execution_correct src (entry := inv),e,refused⟩

end Decompiler.High.ObservationLimits
