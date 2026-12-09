import Decompiler.Memory.ByteContext
import Decompiler.Memory.ByteImage
import Decompiler.Memory.RangeFlow

namespace Decompiler.MemoryBytes.ByteFrame

open EvmSemantics

/-- A component may bind every one of its physical producers again. The
    predicate also covers block-entry parameters: a static PC is not an
    immutable dynamic sample. -/
abbrev Rebound := Nat → Bool

def stableRef (rebound : Rebound) : SSA.Ref → Bool
  | .word pc | .entry pc _ => !rebound pc

/-- Include a sampled unary operation's displayed arguments conservatively.
    Its result is still the captured word, never a repeated source operation. -/
def stableExpr (rebound : Rebound) : Expr → Bool
  | .ref ref => stableRef rebound ref
  | .sampledHash pc => !rebound pc
  | .sampledUnary pc _ argument => !rebound pc && stableExpr rebound argument
  | .lit _ => true
  | .unary _ a => stableExpr rebound a
  | .binary _ a b => stableExpr rebound a && stableExpr rebound b
  | .ternary _ a b c => stableExpr rebound a && stableExpr rebound b && stableExpr rebound c

/-- Scalar references, saved bytes and sampled byte sources have independent
    binding spaces. All three must survive before a byte value crosses a loop
    iteration. This follows the actual Value representation. -/
def stableValue (rebound : Rebound) : Value → Bool
  | .empty => true
  | .word e | .byte e | .zero e => stableExpr rebound e
  | .saved pc size | .returnedPrefix pc size => !rebound pc && stableExpr rebound size
  | .source _ pc offset size | .storageWords pc offset size =>
      !rebound pc && stableExpr rebound offset && stableExpr rebound size
  | .concat a b => stableValue rebound a && stableValue rebound b
  | .slice value offset size =>
      stableValue rebound value && stableExpr rebound offset && stableExpr rebound size
  | .select condition yes no =>
      stableExpr rebound condition && stableValue rebound yes && stableValue rebound no
  | .imageWrite previous position _ data =>
      stableValue rebound previous && stableExpr rebound position && stableValue rebound data
  | .imageSlice previous position size =>
      stableValue rebound previous && stableExpr rebound position && stableExpr rebound size

def stableSegment (rebound : Rebound) (segment : Segment) : Bool :=
  stableExpr rebound segment.start && stableExpr rebound segment.size &&
    stableValue rebound segment.value

/-- `none` means that a memory writer has no checked output window, not that
    the component writes nothing. Windows use natural byte endpoints; word
    arithmetic used to form an address is not circular memory. -/
structure Frame where
  rebound : Std.HashSet Nat := {}
  sourceSize : Nat := 0
  writes : Option (List MemoryRangeFlow.Window)
  deriving Inhabited

def Frame.rebinds (frame : Frame) : Rebound := fun pc =>
  pc ≥ frame.sourceSize || frame.rebound.contains pc

def separated (facts : List Fact) (segment : Segment)
    (window : MemoryRangeFlow.Window) : Bool :=
  (boundsWith facts segment.start).disjoint (boundsWith facts segment.size).hi
    window.start window.size.hi

def Frame.keeps (frame : Frame) (facts : List Fact) (segment : Segment) : Bool :=
  stableSegment frame.rebinds segment &&
    frame.writes.any (fun windows => windows.all (separated facts segment))

/-- Retain exact contents only for invariant fragments. A mutable region does
    not cause its disjoint neighbours to disappear, but uncertain overlap
    never manufactures a no-alias fact. -/
def Frame.projectHeap (frame : Frame) (facts : List Fact) (heap : Heap) : Heap :=
  ⟨heap.segments.filter (frame.keeps facts)⟩

/-- A complete image can cross a component only when no instruction writes
    memory. With writes, sparse regions are the surviving knowledge; there is
    no invented zero background and no unbounded iteration history. -/
def Frame.projectImage (frame : Frame) (image : Option ByteImage.Image) : Option ByteImage.Image :=
  image.filter fun image => frame.writes == some [] && stableValue frame.rebinds image.value

/-- Recognize every memory-writing opcode independently of the cached rows.
    A missing writer row must not be interpreted as an empty footprint. -/
def writesMemory (opcode : UInt8) : Bool :=
  [0x52,0x53,0x37,0x39,0x3c,0x3e,0x5e,0xf1,0xf2,0xf4,0xfa].contains opcode

/-- A per-PC range row is usable only at a real matching source writer and
    with its one output-capacity window. Unknown bounds remain a wide window.
    The source/body correspondence is checked by ByteFlow before this adapter. -/
def footprint (rows : Option (Array MemoryRangeFlow.Row))
    (lines : List SSA.Line) : Option (List MemoryRangeFlow.Window) := do
  let mut windows := []
  for line in lines do
    if writesMemory line.instruction.opcode then
      let row ← rows.bind (·[line.pc]?)
      let [window] := row.writes | none
      windows := windows ++ [window]
  return windows

end Decompiler.MemoryBytes.ByteFrame
