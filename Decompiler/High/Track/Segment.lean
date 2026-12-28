import Decompiler.High.Track.LoopBind
import Decompiler.High.Track.LoopControl
import Decompiler.High.Track.LoopData

/-!
A loop can change its registers and memory while preserving earlier
bytes. Check the same expression against two continuations, letting
normal values, break and continue each expose their own invariant.
The step index describes the proof, not the available execution gas.
-/
namespace Decompiler.High.Track
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify Scoped

abbrev OnTransfer := ByteArray → Locals → Option (List Scalar) → Prop

def Segment (m : ByteArray) (x : Locals) (e : EvmLang.High.Expr) (Q : Post) (K : OnTransfer) : Prop :=
  ∀ {src d n s a b}, Ready src s → s.memory = m →
    (∀ {t y vs}, Ready src t → Q t.memory y vs →
      Scoped.Follows d n (machine t y a (.values vs)) (machine t y b (.values vs))) →
    (∀ {t y v}, Ready src t → K t.memory y v →
      Scoped.Follows d n (machine t y a (.transfer v)) (machine t y b (.transfer v))) →
    Scoped.Follows d n (machine s x a (.eval e)) (machine s x b (.eval e))

end Decompiler.High.Track
