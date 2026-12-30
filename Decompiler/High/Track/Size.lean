import Decompiler.High.Flow.PaidSize
import Decompiler.High.Track.Native
import Decompiler.High.Track.Agreement

/-! MSIZE observes paid expansion. An erased byte update can leave
    the physical image shorter without changing this observation. -/
namespace Decompiler.High.Track
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow
open private Decompiler.High.Flow.Bytes.size_eval Decompiler.High.Flow.Bytes.sizeExpr
  from Decompiler.High.Flow.PaidSize

def sizeExpr := Decompiler.High.Flow.Bytes.sizeExpr

private theorem readSize {src s d env} (r : Ready src s) :
    Bytes.Eval d s env sizeExpr (.uint (MachineState.msize s.toMachineState)) :=
  Decompiler.High.Flow.Bytes.size_eval r

theorem sampleSize {P} : Prefix P sizeExpr sizeExpr (oneWord P) := by
  intro src d s x a b r h next
  let v := Scalar.uint (MachineState.msize s.toMachineState)
  exact Run.silent (a := machine s x a (.values [v])) (b := machine s x b (.values [v]))
    r.live r.live (readSize r a) (readSize r b) (next r ⟨h,_,rfl⟩)

theorem Erase.Keeps.size {P} : Erase.Keeps P true sizeExpr sizeExpr := by
  intro src d s m x a b r h _ next
  let v := Scalar.uint (MachineState.msize s.toMachineState)
  exact Run.silent (a := machine s x a (.values [v]))
    (b := machine (Erase.changeMemory s m) x b (.values [v]))
    (Erase.ready r m).live r.live (readSize r a) (readSize (Erase.ready r m) b) (next rfl r h)

end Decompiler.High.Track
