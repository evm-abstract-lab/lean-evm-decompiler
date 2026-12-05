import Decompiler.IR.Targets
import EvmSemantics.EVM.State

namespace Decompiler.IR

open EvmSemantics EVM

/-- A word-valued match in the current code image. The false arm falls through
    without testing its target. The default arm raises BadJumpDestination. -/
structure Branch where
  conditional : Bool
  fallthrough : Nat
  deriving Repr, Inhabited

inductive Choice where
  | enter (pc : Nat)
  | badDestination
  deriving Repr, BEq

def Branch.choose (b : Branch) (labels : Targets) (target condition : Nat) : Choice :=
  if b.conditional && condition == 0 then .enter b.fallthrough
  else if labels.accepts target then .enter target else .badDestination

def Branch.successors (b : Branch) (labels : Targets) : List Nat :=
  if b.conditional then b.fallthrough :: labels.pcs else labels.pcs

/-- SSA arguments at a source checkpoint. A short incoming signature takes
    the corresponding exceptional arm after the instruction's base-fee check. -/
structure BranchInputs where
  target : Option UInt256
  condition : Option UInt256
  arity : Nat

def Branch.cost (b : Branch) : Nat := if b.conditional then 10 else 8

def Branch.run (b : Branch) (labels : Targets) (args : BranchInputs) (gas : Nat) :
    Except ExecutionException Nat :=
  if args.arity > 1024 + (if b.conditional then 2 else 1) then .error .StackOverflow
  else if gas < b.cost then .error .OutOfGas
  else match args.target, (if b.conditional then args.condition else some 1) with
    | some dest, some condition =>
      match b.choose labels dest.toNat condition.toNat with
      | .enter pc => .ok pc
      | .badDestination => .error .BadJumpDestination
    | _, _ => .error .StackUnderflow

end Decompiler.IR
