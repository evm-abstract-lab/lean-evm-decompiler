import Decompiler.Memory.ByteFrame
import Decompiler.Memory.ByteHeapContext
import Decompiler.Memory.ByteIndexedRegion
import Decompiler.Memory.ByteRegionPatch
import Decompiler.Memory.ByteRegionPhi

namespace Decompiler.MemoryBytes.ByteLoopRegions

open EvmSemantics

abbrev Slot := ByteRegionPhi.Slot
abbrev Incoming := ByteRegionPhi.Incoming

/-- A loop body's current functional version. The slot's base and extent
    remain stable; its contents may change after every writer, including
    overlapping scratch stores and short call-output prefixes. -/
structure Current where
  slot : Slot
  value : Value
  deriving Repr, DecidableEq, Inhabited

def Current.segment (current : Current) : Segment :=
  ⟨current.slot.start,current.slot.size,current.value⟩

def parameters (slots : List Slot) : List Current :=
  slots.map fun slot => ⟨slot,.region slot.reference slot.size⟩

def currentHeap (current : List Current) : Heap := ⟨current.map Current.segment⟩

/-- A complete predecessor view, as supplied by the closed first pass.
    Facts refer to that exact predecessor's bindings. Candidates cannot be
    justified by one path while omitting another actual external entry. -/
abbrev Alternative := List Fact × Heap

def accepts (frame : ByteFrame.Frame) (alternatives : List Alternative) (slot : Slot) : Bool :=
  ByteFrame.stableExpr frame.rebinds slot.start &&
  ByteFrame.stableExpr frame.rebinds slot.size &&
  ByteQuery.scalarTotal slot.start && ByteQuery.scalarTotal slot.size &&
  alternatives.all (fun (facts,heap) => (heap.resolveUnder facts slot.start slot.size).isSome)

/-- Propose complete mutable windows, then check every external alternative.
    Prefer broader regions so an initial element store does not consume the
    small slot budget before its already-known whole array. Coordinates are
    retained from real preheader definitions; no allocation constant, source
    type, header stack position, or induction variable is guessed here.

    All physical contexts use context zero only after the caller combines
    their external alternatives. The second pass must reject any missing
    edge binding and recheck every reachable backedge before publication. -/
def candidates (frame : ByteFrame.Frame) (header : Nat)
    (alternatives : List Alternative) : List Slot :=
  match alternatives with
  | [] => []
  | (facts,heap) :: _ =>
    if frame.writes.isNone then [] else
    let mutable := heap.segments.filter fun segment =>
      segment.size != numeral 0 && !(frame.keeps facts segment)
    let ordered := mutable.mergeSort fun a b =>
      (boundsWith facts a.size).hi > (boundsWith facts b.size).hi
    let shapes := (ordered.map fun segment => (segment.start,segment.size)).eraseDups
    let proposed := shapes.zipIdx.map fun ((start,size),slot) =>
      ({reference := ⟨header,0,slot⟩,start,size} : Slot)
    (proposed.filter (accepts frame alternatives)).take 4

def source (slot : Slot) (facts : List Fact) (heap : Heap) : Option Incoming := do
  let value ← heap.resolveUnder facts slot.start slot.size
  -- A relative indexed update describes exactly this local extent. Preserve
  -- that checked bound when handing it to the edge's byte-expression reader.
  return ⟨slot,⟨slot.start,slot.size,ByteIndexedRegion.consumer value slot.size⟩⟩

/-- No source is replaced with an unconstrained memory capture when a window
    is missing. The entire edge tuple fails, allowing the caller to fall back
    to its already-closed analysis without these region parameters. -/
def incoming (slots : List Slot) (facts : List Fact) (heap : Heap) : Option (List Incoming) :=
  match slots with
  | [] => some []
  | slot :: rest => do
      let first ← source slot facts heap
      let later ← incoming rest facts heap
      return first :: later

/-- Reuse the independently checked word-index view when the actual byte
    address, nonwrapping extent and index range are all established. The
    resulting version is a relative element update, not an absolute overlay
    containing the surrounding scratch memory. -/
def indexedOne (facts : List Fact) (current : Current) (point : Expr)
    (data : Value) : Option Current := do
  let next ← ByteIndexedRegion.update facts current.segment point data
  if next.start == current.slot.start && next.size == current.slot.size then
    return {current with value := next.value}
  else none

/-- Preserve known disjoint versions directly. Try a checked indexed update,
    then use the exact restricted-memory patch for every other overlap;
    unknown aliasing is not assumed away. `size` is the actual written byte
    length, not a call's output capacity. -/
def writeOne (facts : List Fact) (current : Current) (point size : Expr)
    (data : Value) : Option Current :=
  if disjointWith facts current.slot.start current.slot.size point size then some current else
  indexedOne facts current point data <|>
    (ByteRegionPatch.update current.segment point data).map fun next =>
      {current with value := next.value}

def write (facts : List Fact) (current : List Current) (point size : Expr)
    (data : Value) : List Current :=
  current.filterMap (writeOne facts · point size data)

/-- A call patches only its actual returned prefix. The capacity remains a
    cap on that source; it never denotes zero padding or an exact write size.
    Retaining the full caller region requires neither a nonalias assumption
    nor a guarantee that returndata is at least the capacity. -/
def returnedOne (current : Current) (site : Nat) (point capacity : Expr) : Option Current :=
  (ByteRegionPatch.returned current.segment site point capacity).map fun next =>
    {current with value := next.value}

def returned (current : List Current) (site : Nat) (point capacity : Expr) : List Current :=
  current.filterMap (returnedOne · site point capacity)

/-- Ordinary producer retirement may invalidate a current version. Region
    rebinding uses the separate predicate, so old expressions mentioning a
    newly-bound region parameter cannot silently change their meaning. -/
def stable (frame : ByteFrame.Frame) (current : Current) : Bool :=
  ByteFrame.stableSegmentWith frame.rebinds frame.rebindsRegion current.segment

end Decompiler.MemoryBytes.ByteLoopRegions
