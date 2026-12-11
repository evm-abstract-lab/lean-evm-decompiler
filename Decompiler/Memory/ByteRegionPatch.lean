import Decompiler.Memory.ByteQuery

namespace Decompiler.MemoryBytes.ByteRegionPatch

/-- Update an already known finite region with an arbitrary captured linear
    write, even when its position may alias the region. The inner placement
    supplies every byte that the final query could observe before the write.
    Its empty outside background is not a claim about adjacent actual memory.

    This is useful for a loop-carried region: scratch writes and CALL output
    need not destroy its contents merely because disjointness is unknown.
    The data must denote the bytes actually written (including a short CALL
    prefix), not the capacity or a subsequently resampled return buffer. -/
def value (previous : Value) (base size point : Expr) (data : Value) : Value :=
  .imageSlice (.imageWrite (.imageWrite .empty base false previous) point false data) base size

/-- An exact, local post-write version. No address subtraction, modular array
    interpretation, region enlargement, or allocation assumption is used. -/
def segment (previous : Segment) (point : Expr) (data : Value) : Segment :=
  {previous with value := value previous.value previous.start previous.size point data}

/-- Budget only affects whether the fact is retained. It never truncates the
    denoted content or invents a zero tail. Consumers of this primitive may
    first discharge a disjoint write or use the cheaper indexed-update rule. -/
def update (previous : Segment) (point : Expr) (data : Value) : Option Segment :=
  let next := segment previous point data
  if next.value.nodes ≤ 128 then some next else none

/-- Use the actual immutable short prefix copied at CALL resumption. The
    capacity is not the byte-value length, and an empty result must leave the
    old region unchanged even when the requested output offset is enormous. -/
def returned (previous : Segment) (site : Nat) (point capacity : Expr) : Option Segment :=
  update previous point (.returnedPrefix site capacity)

/-- This operates on the small set of explicitly carried regions, not every
    historical heap write. A future loop-phi adapter must check initialization,
    every reaching edge and the lifetime of its frozen incoming snapshots. -/
def regions (previous : List Segment) (point : Expr) (data : Value) : List Segment :=
  previous.filterMap (update · point data)

end Decompiler.MemoryBytes.ByteRegionPatch
