import Decompiler.High.Track.Writes
import Decompiler.High.Track.Packed

namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

/-- A successful pair of original buffer updates has the same final
    byte image as the grouped expression, including overlapping writes. -/
def Accumulates (e f g : EvmLang.High.Expr) : Prop :=
  ∀ {m x bs cs}, fetch m x e = some (.bytes bs) →
    fetch ⟨bs.toArray⟩ x f = some (.bytes cs) → fetch m x g = some (.bytes cs)

def put (p v : EvmLang.High.Expr) : EvmLang.High.Expr :=
  .apply "overlay" [] [.buffer,p,.apply "pack_bytes" [.uint 256] [v]]

def together (p v q w : EvmLang.High.Expr) : EvmLang.High.Expr :=
  .apply "abi.packed_store" [.uint 256,.uint 256] [.buffer,p,v,q,w]

end Decompiler.High.Track.Erase
