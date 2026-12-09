import Decompiler.Memory.ByteState

namespace Decompiler.MemoryBytes.ByteRegionPhi

open EvmSemantics

/-- A header's reading-only byte parameter. Coordinates may use header
    scalar parameters; their concrete agreement with the incoming window is
    checked after the scalar edge substitution, before publishing a binding. -/
structure Slot where
  reference : RegionRef
  start : Expr
  size : Expr
  deriving Repr, DecidableEq, Inhabited

def Slot.segment (slot : Slot) : Segment :=
  ⟨slot.start,slot.size,.region slot.reference slot.size⟩

/-- Every edge provides a complete incoming byte expression. The source
    coordinates are evaluated in the predecessor environment and the target
    coordinates in the successor environment. This is not a live memory read. -/
structure Incoming where
  target : Slot
  source : Segment
  deriving Repr, DecidableEq, Inhabited

/-- An incoming expression is materialized once, before any tuple binding
    changes. The bytes, address and extent are dynamic values for this edge;
    equality of static header/context/slot names does not identify versions. -/
structure Frozen where
  target : Slot
  address : UInt256
  width : UInt256
  bytes : ByteArray

def capture (before : Environment) (incoming : Incoming) : Option Frozen := do
  let address ← incoming.source.start.eval before.words
  let width ← incoming.source.size.eval before.words
  let sequence ← incoming.source.value.eval before
  if sequence.size = width.toNat then
    return ⟨incoming.target,address,width,sequence.toBytes⟩
  else none

/-- Recursion evaluates every RHS against the same old environment. A
    repeated destination is rejected before installation, even if the two
    proposed byte expressions happen to agree in one execution. -/
def captureAll (before : Environment) : List Incoming → Option (List Frozen)
  | [] => some []
  | incoming :: rest => do
      let frozen ← capture before incoming
      let remaining ← captureAll before rest
      if remaining.all (fun other => other.target.reference != frozen.target.reference) then
        return frozen :: remaining
      else none

def Frozen.matches (after : Environment) (frozen : Frozen) : Bool :=
  frozen.target.start.eval after.words == some frozen.address &&
    frozen.target.size.eval after.words == some frozen.width

def lookup (reference : RegionRef) : List Frozen → Option Frozen
  | [] => none
  | frozen :: rest =>
      if frozen.target.reference == reference then some frozen else lookup reference rest

/-- The caller may already have rebound scalar entry parameters and source
    snapshots in `after`. Unassigned region versions always come from
    `before`; an unrelated default table in `after` cannot erase them. -/
def install (before after : Environment) (frozen : List Frozen) : Environment :=
  {after with regionVersions := fun reference =>
    ((lookup reference frozen).map (·.bytes)).getD (before.regionVersions reference)}

/-- A tuple transfer is all-or-nothing: evaluate all RHS values and validate
    all target coordinates before installing any version. In particular,
    exchanging two parameters reads both old values, never a partly updated
    environment. This evaluator is for the semantic adapter and regression
    replay; symbolic analysis carries Incoming expressions without allocating
    their possibly enormous byte arrays. -/
def transfer (before after : Environment) (incoming : List Incoming) : Option Environment := do
  let frozen ← captureAll before incoming
  if frozen.all (Frozen.matches after) then return install before after frozen
  else none

end Decompiler.MemoryBytes.ByteRegionPhi
