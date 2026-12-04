import EvmSemantics.Data.UInt256

namespace Decompiler

/-- A guard refers to the stack at the transfer itself, before the operand is
    popped. An omitted height or slot imposes no restriction. -/
structure StackGuard where
  height : Option Nat
  slots : List (Nat × Nat)
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

def StackGuard.accepts (g : StackGuard) (stack : List EvmSemantics.UInt256) : Bool :=
  (g.height.all (· == stack.length)) &&
    g.slots.all fun (d,v) => (stack[d]?).any (·.toNat == v)

structure DispatchArm where
  guard : StackGuard
  targets : List Nat
  deriving DecidableEq, BEq, Repr, Inhabited

structure DispatchInfo where
  targets : List Nat := []
  arms : List DispatchArm := []
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Selecting a context chooses the cases to try; the runtime operand remains
    authoritative in every context, including one with an empty target list. -/
def DispatchInfo.select (d : DispatchInfo) (stack : List EvmSemantics.UInt256) : List Nat :=
  ((d.arms.find? (·.guard.accepts stack)).map (·.targets)).getD d.targets

end Decompiler
