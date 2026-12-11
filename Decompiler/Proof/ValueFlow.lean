import Decompiler.Proof.LanguageBoundary

namespace Decompiler.Proof

/-- A value plan changes implementation metadata only. The independent
    language-boundary theorem accounts for the actual optimized executor, so
    retaining the same stored HIR preserves all three soundness obligations.
    No assumption about the precision of the analysis is needed here. -/
theorem valueFlow_preserves {α : Type}
    {observe : List EvmSemantics.EVM.State → Option α}
    {code : ByteArray} {p : Program}
    (sound : SoundFor observe code p) (flow : IR.DefUse) :
    SoundFor observe code (p.withValueFlow flow) := by
  apply (LanguageBoundary.soundFor_iff observe code (p.withValueFlow flow)).mpr
  exact (LanguageBoundary.soundFor_iff observe code p).mp sound

end Decompiler.Proof
