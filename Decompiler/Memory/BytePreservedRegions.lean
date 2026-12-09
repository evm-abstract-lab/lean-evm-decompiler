import Decompiler.Memory.ByteRegionPatch

namespace Decompiler.MemoryBytes.BytePreservedRegions

/-- A complete parent survives an uncertain partial write by recording its
    exact functional patch. Prefer the ordinary writer's complete same-shaped
    result when one already exists. Single fixed words do not need a second
    historical view that could obscure a newer exact overwrite. -/
def candidate (afterWrite : Heap) (previous : Segment) : Bool :=
  (constant previous.size).all (32 < ·) &&
    !(afterWrite.segments.any fun current =>
      current.start == previous.start && current.size == previous.size)

def update (afterWrite : Heap) (previous : Segment) (point : Expr)
    (data : Value) : Option Segment :=
  if candidate afterWrite previous then ByteRegionPatch.update previous point data else none

/-- `afterWrite` already contains the exact new store and its independently
    checked fragments. This adapter restores complete larger parent regions
    that a conservative overlap erase had discarded. Unknown aliasing is
    represented by the patch itself, without an invented containment test.
    Keep the newest exact store first and bound all retained histories. -/
def write (before afterWrite : Heap) (point : Expr) (data : Value) : Heap :=
  ⟨(afterWrite.segments.take 1 ++
    before.segments.filterMap (update afterWrite · point data) ++
    afterWrite.segments.drop 1).take 48⟩

def updateReturned (afterWrite : Heap) (previous : Segment) (site : Nat)
    (point capacity : Expr) : Option Segment :=
  if candidate afterWrite previous then ByteRegionPatch.returned previous site point capacity else none

/-- Calls require the actual writeReturn prefix, including an empty result;
    output capacity is never treated as the number of overwritten bytes. -/
def returned (before afterWrite : Heap) (site : Nat) (point capacity : Expr) : Heap :=
  ⟨(afterWrite.segments.take 1 ++
    before.segments.filterMap (updateReturned afterWrite · site point capacity) ++
    afterWrite.segments.drop 1).take 48⟩

end Decompiler.MemoryBytes.BytePreservedRegions
