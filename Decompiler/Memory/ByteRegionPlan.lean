import Decompiler.Memory.ByteRegionPhi
import Decompiler.Memory.ByteAvailability

namespace Decompiler.MemoryBytes

/-- One physical predecessor's byte argument. The expression belongs to
    the selected edge's old environment, after the predecessor instruction
    has completed and before any destination region parameters are rebound.
    These scopes deliberately do not reuse pre-instruction availability. -/
structure RegionEdgeValue where
  source : Nat
  value : Value
  facts : List Fact := []
  paths : List AvailablePath := []
  regions : List RegionRef := []
  /-- Actual still-current block-entry bindings on this predecessor edge;
      mere existence of a block in the program does not authorize its words. -/
  entries : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- A reading-only phi definition. All arguments for a taken edge are
    evaluated in its old environment and installed simultaneously. Source
    order and structured renderers share this interface; it changes neither
    the compiled HIR nor the execution order of an EVM memory operation. -/
structure RegionPhiPlan where
  slot : ByteRegionPhi.Slot
  incoming : List RegionEdgeValue
  deriving Repr, DecidableEq, Inhabited

end Decompiler.MemoryBytes
