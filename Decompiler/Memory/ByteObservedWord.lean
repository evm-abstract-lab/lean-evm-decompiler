import Decompiler.Memory.ByteState

namespace Decompiler.MemoryBytes.ByteObservedWord

/-- A successful raw MLOAD observes its complete 32-byte window. The sample
    is the scalar output of that actual instruction; it is not a new write
    and does not invalidate any previously known overlapping byte region.

    The transfer must call this only after failing to resolve the current
    load from older facts. Its new segment is available to continuations,
    never to the load that produced the sample. As with every scalar sample,
    a later dynamic redefinition must retire dependent facts first. -/
def remember (heap : Heap) (point observed : Expr) : Heap :=
  ⟨(⟨point,numeral 32,.word observed⟩ :: heap.segments).take 48⟩

end Decompiler.MemoryBytes.ByteObservedWord
