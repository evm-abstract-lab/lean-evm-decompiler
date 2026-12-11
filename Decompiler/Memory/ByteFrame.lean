import Decompiler.Memory.ByteContext
import Decompiler.Memory.ByteImage
import Decompiler.Memory.RangeFlow

namespace Decompiler.MemoryBytes.ByteFrame

open EvmSemantics

/-- A component may bind every one of its physical producers again. The
    predicate also covers block-entry parameters: a static PC is not an
    immutable dynamic sample. -/
abbrev Rebound := Nat → Bool

/-- Region parameters are rebound by their explicit tuple interface, not by
    executing a source instruction whose PC happens to equal their header. -/
abbrev RegionRebound := RegionRef → Bool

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

/-- Source bindings and region-version bindings have separate retirement
    predicates. A byte value may cross a transition only when all bindings
    it actually reads survive that transition. -/
def stableValueWith (rebound : Rebound) (regions : RegionRebound) : Value → Bool
  | .empty => true
  | .word e | .byte e | .zero e => stableExpr rebound e
  | .saved pc size | .returnedPrefix pc size => !rebound pc && stableExpr rebound size
  | .region reference size => !regions reference && stableExpr rebound size
  | .source _ pc offset size | .storageWords pc offset size =>
      !rebound pc && stableExpr rebound offset && stableExpr rebound size
  | .concat a b => stableValueWith rebound regions a && stableValueWith rebound regions b
  | .slice value offset size =>
      stableValueWith rebound regions value && stableExpr rebound offset && stableExpr rebound size
  | .select condition yes no =>
      stableExpr rebound condition && stableValueWith rebound regions yes && stableValueWith rebound regions no
  | .imageWrite previous position _ data =>
      stableValueWith rebound regions previous && stableExpr rebound position && stableValueWith rebound regions data
  | .imageSlice previous position size =>
      stableValueWith rebound regions previous && stableExpr rebound position && stableExpr rebound size

/-- Ordinary source-block retirement does not rebind region parameters. -/
def stableValue (rebound : Rebound) : Value → Bool :=
  stableValueWith rebound (fun _ => false)

def stableSegmentWith (rebound : Rebound) (regions : RegionRebound) (segment : Segment) : Bool :=
  stableExpr rebound segment.start && stableExpr rebound segment.size &&
    stableValueWith rebound regions segment.value

def stableSegment (rebound : Rebound) (segment : Segment) : Bool :=
  stableSegmentWith rebound (fun _ => false) segment

/-- `none` means that a memory writer has no checked output window, not that
    the component writes nothing. Windows use natural byte endpoints; word
    arithmetic used to form an address is not circular memory. -/
structure Frame where
  rebound : Std.HashSet Nat := {}
  regionRebound : Std.HashSet RegionRef := {}
  sourceSize : Nat := 0
  writes : Option (List MemoryRangeFlow.Window)
  deriving Inhabited

def Frame.rebinds (frame : Frame) : Rebound := fun pc =>
  pc ≥ frame.sourceSize || frame.rebound.contains pc

def Frame.rebindsRegion (frame : Frame) : RegionRebound := frame.regionRebound.contains

def separated (facts : List Fact) (segment : Segment)
    (window : MemoryRangeFlow.Window) : Bool :=
  (boundsWith facts segment.start).disjoint (boundsWith facts segment.size).hi
    window.start window.size.hi

def Frame.keeps (frame : Frame) (facts : List Fact) (segment : Segment) : Bool :=
  stableSegmentWith frame.rebinds frame.rebindsRegion segment &&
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
  image.filter fun image => frame.writes == some [] &&
    stableValueWith frame.rebinds frame.rebindsRegion image.value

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
