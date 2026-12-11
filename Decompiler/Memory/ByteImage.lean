import Decompiler.Memory.ByteState
import Decompiler.Memory.ByteQuery

namespace Decompiler.MemoryBytes.ByteImage

open EvmSemantics

/-- A complete immutable content history for a fresh frame. Unlike a sparse
    Heap, an empty Image means known zero bytes everywhere. A caller must drop
    the entire image on an unmodelled write, unknown re-entry, or lost path;
    it must never initialize this value at an arbitrary control-flow block. -/
structure Image where
  value : Value := .empty
  deriving Repr, DecidableEq, Inhabited

def empty : Image := {}

private def knownSize : Value → Option Expr
  | .empty => some (numeral 0)
  | .word _ => some (numeral 32)
  | .byte _ => some (numeral 1)
  | .zero n | .saved _ n | .region _ n | .source _ _ _ n | .slice _ _ n | .imageSlice _ _ n => some n
  | _ => none

private def bounded (v : Value) : Option Image :=
  if v.nodes ≤ 120 then some ⟨v⟩ else none

/-- The update stores an already captured byte value, never a future source
    read. The width is exact, including zero extension of a short source. -/
def write (image : Image) (start size : Expr) (value : Value) : Option Image :=
  if size == numeral 0 then some image else
  let data := if knownSize value == some size then value else .slice value (numeral 0) size
  bounded (.imageWrite image.value start false data)

/-- A completed call overwrites only the available returndata prefix. Using
    `write` here would pad a short result to the output capacity and silently
    destroy the caller's old tail. The full return buffer is bound separately
    at caller resumption, including when the capacity is zero. -/
def returned (image : Image) (site : Nat) (start capacity : Expr) : Option Image :=
  if capacity == numeral 0 then some image else
    bounded (.imageWrite image.value start false (.returnedPrefix site capacity))

/-- Exact placement of consecutive 32-byte words. Loop start addresses wrap
    in UInt256, but each individual word writes a natural 32-byte window.
    The loop detector separately establishes count, source snapshot safety,
    and final stack; this function does not assume those facts for it. -/
def writeWords (image : Image) (start : Expr) (value : Value) : Option Image :=
  bounded (.imageWrite image.value start true value)

/-- Resolve arbitrary windows from complete captured contents. This fallback
    complements sparse-region simplification: it is a finite pure byte
    comprehension, including aliasing and address wrap, with no runtime heap
    lookup hidden in the result. -/
def resolve (image : Image) (start size : Expr) : Option Value := do
  if size == numeral 0 then return .empty
  if image.value == .empty then return .zero size
  if let .imageWrite _ p false data := image.value then
    if p == start && knownSize data == some size then return data
  let value := Value.imageSlice image.value start size
  guard (value.nodes ≤ 128)
  return value

/-- Discard history that cannot contribute to this particular query before
    using the existing resolver. The persistent image itself remains intact;
    another query may observe bytes outside this window. The pruning checker
    also preserves failed evaluation of discarded byte producers. -/
def resolvePruned (image : Image) (start size : Expr) : Option Value :=
  resolve ⟨ByteQuery.prune image.value start size⟩ start size

def substitute (image : Image) (bind : SSA.Ref → Option Expr) : Image :=
  ⟨image.value.substitute bind⟩

end Decompiler.MemoryBytes.ByteImage
