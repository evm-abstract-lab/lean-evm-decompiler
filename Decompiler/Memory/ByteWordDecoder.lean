import Decompiler.Memory.ByteState

namespace Decompiler.MemoryBytes.ByteWordDecoder

abbrev Lookup := Nat → Option Value

/-- Recover only a complete padded word. A capture is followed through the
    caller's current immutable-binding table; cycles and absent bindings fail
    within the explicit allowance. Region parameters are deliberately opaque. -/
def decode (lookup : Lookup) : Nat → Value → Option Expr
  | 0,_ => none
  | _+1,.word expression => some expression
  | fuel+1,.saved site size => do
      guard (size == numeral 32)
      decode lookup fuel (← lookup site)
  | fuel+1,.slice bytes offset size => do
      guard (offset == numeral 0 && size == numeral 32)
      decode lookup fuel bytes
  | _+1,.zero size => if size == numeral 32 then some (numeral 0) else none
  | _,_ => none

end Decompiler.MemoryBytes.ByteWordDecoder
