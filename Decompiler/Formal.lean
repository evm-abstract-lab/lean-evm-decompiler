import Decompiler.Soundness
import DecompilerBase.Formal.Contract

namespace Decompiler.Formal

open DecompilerBase

/-- One public typed result drives the certified CLI and HTTP representations. -/
def generate (src : ByteArray) : DecompilerBase.Formal.Delivery :=
  ⟨(decompile fullTrace src).toHIR,DecompilerBase.Formal.produce src⟩

theorem generate_correct : DecompilerBase.Formal.GeneratorCorrect generate
    (fun src => (decompile fullTrace src).toHIR) :=
  DecompilerBase.Formal.decompile_sound _ _ (fun _ => rfl)
    (fun src => decompile_hir_sound fullTrace src) (fun _ => rfl)

end Decompiler.Formal
