import Decompiler.Memory.ByteHeapContext

namespace Decompiler.MemoryBytes

/-- Query the transfer's existing index for interval bounds and the final
    order test. Each intervening address check sees the original ordered
    facts and keeps its original position in the short-circuit chain. -/
private def separatedWithIndex {facts : List Fact} (index : FactIndex.Index facts)
    (p n q m : Expr) : Bool :=
  disjoint p n q m ||
    (index.bounds p).disjoint (index.bounds n).hi (index.bounds q) (index.bounds m).hi ||
    ByteNormalize.disjointUnder facts p n q m ||
    ByteModularSeparation.disjoint facts p n q m ||
    ByteOrder.disjointWithIndex index p n q m

private theorem separatedWithIndex_eq {facts : List Fact} (index : FactIndex.Index facts)
    (p n q m : Expr) :
    separatedWithIndex index p n q m = disjointWith facts p n q m := by
  simp only [separatedWithIndex,disjointWith,FactIndex.Index.bounds_eq,
    ByteOrder.disjointWithIndex_eq,ByteOrder.disjoint_eq_reference]

private def fragmentsWithIndex {facts : List Fact} (index : FactIndex.Index facts)
    (segment : Segment) (p n : Expr) : List (Nat × Nat) :=
  let count := (index.bounds segment.size).lo
  let width := (index.bounds n).hi
  match ByteNormalize.distanceUnder facts segment.start p with
  | some off => [(0,min count off),(off+width,count-(off+width))]
  | none => match ByteNormalize.distanceUnder facts p segment.start with
    | some before => [(width-before,count-(width-before))]
    | none => []

private theorem fragmentsWithIndex_eq {facts : List Fact} (index : FactIndex.Index facts)
    (segment : Segment) (p n : Expr) :
    fragmentsWithIndex index segment p n = segment.fragmentsUnder facts p n := by
  cases forward : ByteNormalize.distanceUnder facts segment.start p <;>
    cases backward : ByteNormalize.distanceUnder facts p segment.start <;>
    simp only [fragmentsWithIndex,Segment.fragmentsUnder,FactIndex.Index.bounds_eq,forward,backward]

/-- Validate each proposed surviving fragment separately. The independent
    natural-address advancement check still rejects overflow. -/
private def survivorWithIndex {facts : List Fact} (index : FactIndex.Index facts)
    (segment : Segment) (p n : Expr) (off count : Nat) : Option Segment := do
  guard (count > 0 && off+count ≤ (index.bounds segment.size).lo)
  let start ← ByteNormalize.advanceUnder facts segment.start off
  guard (separatedWithIndex index start (numeral count) p n)
  return ⟨start,numeral count,.slice segment.value (numeral off) (numeral count)⟩

private theorem survivorWithIndex_eq {facts : List Fact} (index : FactIndex.Index facts)
    (segment : Segment) (p n : Expr) (off count : Nat) :
    survivorWithIndex index segment p n off count = segment.survivorUnder facts p n off count := by
  simp only [survivorWithIndex,Segment.survivorUnder,FactIndex.Index.bounds_eq,separatedWithIndex_eq]

private def eraseSegmentWithIndex {facts : List Fact} (index : FactIndex.Index facts)
    (segment : Segment) (p n : Expr) : List Segment :=
  if separatedWithIndex index segment.start segment.size p n then [segment] else
    (fragmentsWithIndex index segment p n).filterMap fun (off,count) =>
      survivorWithIndex index segment p n off count

private theorem eraseSegmentWithIndex_eq {facts : List Fact} (index : FactIndex.Index facts)
    (segment : Segment) (p n : Expr) :
    eraseSegmentWithIndex index segment p n = segment.eraseUnder facts p n := by
  simp only [eraseSegmentWithIndex,Segment.eraseUnder,separatedWithIndex_eq,
    fragmentsWithIndex_eq,survivorWithIndex_eq]

/-- All segments use the same incoming fact index. Preserve their traversal
    order and the original 48-segment cut after fragment validation. -/
def Heap.eraseWithIndex {facts : List Fact} (heap : Heap) (index : FactIndex.Index facts)
    (p n : Expr) : Heap :=
  if n == numeral 0 then heap else
    ⟨(heap.segments.flatMap fun segment => eraseSegmentWithIndex index segment p n).take 48⟩

theorem Heap.eraseWithIndex_eq {facts : List Fact} (heap : Heap) (index : FactIndex.Index facts)
    (p n : Expr) :
    heap.eraseWithIndex index p n = heap.eraseUnder facts p n := by
  simp only [Heap.eraseWithIndex,Heap.eraseUnder,eraseSegmentWithIndex_eq]

def Heap.writeWithIndex {facts : List Fact} (heap : Heap) (index : FactIndex.Index facts)
    (p n : Expr) (value : Value) : Heap :=
  if n == numeral 0 then heap else
    ⟨(⟨p,n,value⟩ :: (heap.eraseWithIndex index p n).segments).take 48⟩

theorem Heap.writeWithIndex_eq {facts : List Fact} (heap : Heap) (index : FactIndex.Index facts)
    (p n : Expr) (value : Value) :
    heap.writeWithIndex index p n value = heap.writeUnder facts p n value := by
  simp only [Heap.writeWithIndex,Heap.writeUnder,Heap.eraseWithIndex_eq]

end Decompiler.MemoryBytes
