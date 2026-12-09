import Decompiler.Memory.ByteQuery
import Decompiler.Reading.WordLayout
import Decompiler.Simplify

namespace Decompiler.MemoryBytes.ByteIndexedRegion

open EvmSemantics

/-- An element is an ordinary 32-byte EVM word. These are semantic views of
    proved byte regions, not a claim about a Solidity source type or allocation.
    The folded form also recognizes constant-width regions without inventing a
    symbolic multiplication in the surrounding byte program. -/
def wordBytes (count : Expr) : Expr := Expr.foldBinary 2 count (numeral 32)

/-- The recognizer only proposes a count; `checked` independently validates
    its exact width and address. In particular, aligned constants can propose
    a view, whereas an arbitrary byte width cannot. -/
def countOf : Expr → Option Expr
  | .binary 2 left right =>
      if right == numeral 32 then some left else
      if left == numeral 32 then some right else none
  | .lit size => if size.toNat % 32 == 0 then some (numeral (size.toNat / 32)) else none
  | _ => none

/-- Compute only a word-arithmetic proposal for a relative address. The
    existing certified rewrites collect constant offsets and cancel an exact
    common operand, retaining failure of unsupported expressions. Normalizing
    before subtraction exposes the usual reassociated array address, e.g.
    `(i*32+32)+base` relative to `base+32`.

    A modular difference is not yet a natural byte offset. `checked` still
    requires a contained index and a nonwrapping whole region below. -/
def relative (base point : Expr) : Expr :=
  let candidate := Reading.WordLayout.normalize
    (.binary 3 (Reading.WordLayout.normalize point) (Reading.WordLayout.normalize base))
  match candidate with
  | .binary op left right => (Expr.reduceBinary op left right).val
  | other => other

def indexOf (base point : Expr) : Option Expr :=
  if point == base then some (numeral 0) else
  (match point with
  | .binary 1 a b =>
      if a == base then countOf b else if b == base then countOf a else none
  | _ => none) <|> countOf (relative base point)

/-- A path can establish `index < count` directly, even when the separate
    index and count intervals overlap. Neither equality of ranges nor an ABI
    assumption identifies these scalar definitions. The relation is attached
    to the exact LT expression and is used only at the current checkpoint. -/
def inside (facts : List Fact) (index count : Expr) : Bool :=
  (boundsWith facts index).hi < (boundsWith facts count).lo ||
    0 < (boundsWith facts (.binary 0x10 index count)).lo

/-- Every accepted address is a natural, non-wrapping base-plus-index window.
    Word arithmetic alone is insufficient: a wrapped multiply/add must keep
    its original byte semantics. We require the whole represented payload to
    fit, making all element windows in the view safe under the same bound.
    No runtime bounds check is inserted and no existing exceptional edge is
    removed; this predicate merely decides whether to retain a byte fact. -/
def checked (facts : List Fact) (segment : Segment) (point count index : Expr) : Bool :=
  ByteQuery.scalarTotal count && ByteQuery.scalarTotal index &&
    (segment.size == wordBytes count ||
      segment.size == Expr.foldBinary 2 (numeral 32) count) &&
    (point == Expr.foldBinary 1 segment.start (wordBytes index) ||
      point == Expr.foldBinary 1 (wordBytes index) segment.start ||
      (index == numeral 0 && point == segment.start) ||
      relative segment.start point == wordBytes index) &&
    (boundsWith facts segment.start).hi + 32 * (boundsWith facts count).hi < UInt256.size &&
    inside facts index count

def access (facts : List Fact) (segment : Segment) (point : Expr) : Option Expr := do
  let count ← countOf segment.size
  let index ← indexOf segment.start point
  guard (checked facts segment point count index)
  return index

/-- Read the selected element of the current immutable region version. An
    updated version is an `imageWrite`, so the usual byte normalizer can reduce
    a same-index read to its actual saved producer. Other indices keep their
    exact indexed slice; no current-memory read is hidden in this value. -/
def querySegment (facts : List Fact) (segment : Segment) (point : Expr) : Option Value := do
  let index ← access facts segment point
  return .imageSlice segment.value (wordBytes index) (numeral 32)

def query (facts : List Fact) (heap : Heap) (point size : Expr) : Option Value := do
  guard (size == numeral 32)
  heap.segments.findSome? (querySegment facts · point)

/-- A whole-region consumer already knows the exact represented length. Give
    the existing bounded byte-query normalizer that same window, so a local
    array version is consumed as finite contents rather than an unbounded
    whole-image presentation. The version itself remains shared and unchanged. -/
def consumer (value : Value) (size : Expr) : Value :=
  match value with
  | .imageWrite .. => .imageSlice value (numeral 0) size
  | _ => value

/-- Update one region version, retaining every unaffected element. The data
    is the actual immutable byte capture of the MSTORE, not its source scalar
    reevaluated later. Overlapping views are updated separately: there is no
    assumption that two syntactically different bases denote disjoint objects.
    The existing expression budget bounds history depth without approximating
    bytes. On rejection the ordinary heap write remains the only fact. -/
def update (facts : List Fact) (segment : Segment) (point : Expr)
    (value : Value) : Option Segment := do
  guard (ByteQuery.width value == some (numeral 32))
  let index ← access facts segment point
  let next := Value.imageWrite segment.value (wordBytes index) false value
  guard (next.nodes ≤ 128)
  return {segment with value := next}

/-- `afterWrite` is the caller's ordinary sound write result. Augment it with
    checked updated parent regions from the preceding heap, rather than
    duplicating its contextual erasure/splitting rules. Repeated loop bodies
    still require the frontend's snapshot-rebinding discipline; this operator
    does not turn one dynamic capture into an arbitrary-loop recurrence. -/
def write (facts : List Fact) (before afterWrite : Heap) (point size : Expr)
    (value : Value) : Heap :=
  if size == numeral 32 then
    -- The caller's newest exact store remains the first query candidate.
    -- A broader updated parent is useful for other elements and whole-array
    -- consumers, but must not obscure the precise overwrite with its history.
    ⟨(afterWrite.segments.take 1 ++ before.segments.filterMap (update facts · point value) ++
      afterWrite.segments.drop 1).take 48⟩
  else afterWrite

end Decompiler.MemoryBytes.ByteIndexedRegion
