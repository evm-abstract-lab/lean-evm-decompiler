import Decompiler.Memory.ByteWordOffset

namespace Decompiler.MemoryBytes.ByteModularSeparation

open EvmSemantics

/-- Starts are words, while the windows themselves occupy natural byte
    intervals. For q=(p+d) mod 2^256, lengths n≤d and d+m≤2^256 separate
    [p,p+n) from [q,q+m) whether or not the start addition wraps: without
    wrap the second window follows the first; with wrap it precedes it.

    The normalized difference retains exact sample identities. Unknown
    addresses, an insufficient gap, or an overlong second window fail these
    bounds. This does not impose a base-address bound or call two arbitrary
    allocations disjoint. -/
def separated (facts : List Fact) (p n q m : Expr) : Bool :=
  let offset := boundsWith facts (ByteWordOffset.relative p q)
  (boundsWith facts n).hi ≤ offset.lo &&
    offset.hi + (boundsWith facts m).hi ≤ UInt256.size

/-- Either orientation may expose an exact shared base to the scalar
    normalizer. Both branches prove the same natural-window relation. -/
def disjoint (facts : List Fact) (p n q m : Expr) : Bool :=
  separated facts p n q m || separated facts q m p n

end Decompiler.MemoryBytes.ByteModularSeparation
