import Decompiler.Memory.ByteState

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- The mask is a literal consisting of consecutive low one-bits. Bounds
    belong to this exact expression on the current path; they are not an
    assumption about every value with the same opcode or storage slot. -/
def boundedMask (facts : List Fact) (value mask : Expr) : Bool :=
  match mask with
  | .lit m => MemoryRange.Range.lowMask m.toNat && (boundsWith facts value).hi ≤ m.toNat
  | _ => false

/-- Under a checked range, AND with a redundant low-bit mask is the identity.
    Returning the original expression preserves its possible evaluation
    failure. This is used before address subtraction and byte-window recovery,
    so `0 < n ≤ 31` reduces `(base+n)-(n&31)` to `base`. -/
def maskUnder (facts : List Fact) (left right : Expr) : Expr :=
  if boundedMask facts left right then left
  else if boundedMask facts right left then right
  else Expr.foldBinary 0x16 left right

end Decompiler.MemoryBytes
