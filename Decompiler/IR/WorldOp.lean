import Decompiler.IR.MemoryOp

namespace Decompiler.IR
open EvmSemantics EVM

/-- Machine effects whose operands and results are independent of the active
    frame's byte memory. They preserve every memory SSA register. -/
inductive WorldOp where
  | environment (op : Operation.EnvOps)
  | context (op : Operation.BlockOps)
  | state (op : StateOp)
  deriving Inhabited

def WorldOp.ofAction : Action → Option WorldOp
  | .context op => some (.context op)
  | .environment .CALLDATACOPY | .environment .CODECOPY | .environment .RETURNDATACOPY
  | .environment .EXTCODECOPY => none
  | .environment op => some (.environment op)
  | .state .storageLoad => some (.state .storageLoad)
  | .state .storageStore => some (.state .storageStore)
  | .state .transientLoad => some (.state .transientLoad)
  | .state .transientStore => some (.state .transientStore)
  | _ => none

def WorldOp.effect (op : WorldOp) (pc : UInt256) (before paid : World) (args : List UInt256) : EffectResult :=
  match op with
  | .environment f => IR.environment f before paid args
  | .context f => contextWord f paid args
  | .state f => memoryStorage f.operation pc before paid args

def WorldOp.command (op : WorldOp) (i : Instruction) (pc : UInt256) (w : World)
    (n : Nat) (args : List UInt256) : Except ExecutionException (Meter × MemoryCommand) := do
  if n+i.produced > 1024+i.required then throw .StackOverflow
  let paid ← w.charge i.fee
  let (next,result) ← op.effect pc w paid args
  return (.ofWorld next,.world next result)

end Decompiler.IR
