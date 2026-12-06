import Decompiler.IR.Body
import Decompiler.IR.Branch

namespace Decompiler.IR

open EvmSemantics EVM

inductive Update where
  | advance (world : World) (result : Option UInt256)
  | parallel (world : World)
  | enter (world : World) (dest : UInt256)
  | halt (world : World) (kind : HaltKind) (keepArguments : Bool)
  | invoke (world : World) (request : CallRequest)

def Update.effect (res : EffectResult) : Except ExecutionException Update := do
  let (world,value) ← res
  return .advance world value

def Update.systemResult (res : Except ExecutionException SystemResult) : Except ExecutionException Update := do
  match ← res with
  | .bind w value => return .advance w (some value)
  | .halt w kind keep => return .halt w kind keep
  | .invoke w request => return .invoke w request

/-- Message inputs and initcode are taken from the current SSA byte source.
    The shared call kernel still receives the exact saved caller image. -/
def Instruction.message (i : Instruction) (op : Operation.SystemOps) (world : World)
    (arity : Nat) (args : List UInt256) (read : Nat → Nat → ByteArray) : Except ExecutionException Update :=
  if arity+i.produced > 1024+i.required then .error .StackOverflow
  else if i.fee ≤ world.gasAvailable then
    Update.systemResult (systemReading read op world {world with gasAvailable := world.gasAvailable-i.fee} args)
  else .error .OutOfGas

/-- Named operators receive only their own arguments and the current world. -/
def Instruction.paid (i : Instruction) (pc : UInt256) (before world : World) (arity : Nat)
    (args : List UInt256) : Except ExecutionException Update := do
  match i.action with
  | .unavailable | .invalid => throw .InvalidInstruction
  | .stop => return .halt {world with hReturn := .empty} .Success true
  | .constant value => return .advance world (some value)
  | .checkpoint _ =>
    if arity < i.required then throw .StackUnderflow
    return .parallel world
  | .expression f =>
    let (value,gas) ← f.eval args before.executionEnv.fork world.gasAvailable
    return .advance {world with gasAvailable := gas} (some value)
  | .environment op => Update.effect (environment op before world args)
  | .context op => Update.effect (contextWord op world args)
  | .hash => Update.effect (keccak world args)
  | .state op => Update.effect (memoryStorage op.operation pc before world args)
  | .log n => Update.effect (emitLog n world args)
  | .branch _ => throw .BadJumpDestination
  | .system op => Update.systemResult (system op before world args)

def Instruction.localEval (i : Instruction) (pc : UInt256) (before : World) (arity : Nat) (args : List UInt256) :=
  if arity + i.produced > 1024 + i.required then Except.error ExecutionException.StackOverflow
  else if i.fee ≤ before.gasAvailable then
    i.paid pc before {before with gasAvailable := before.gasAvailable-i.fee} arity args
  else .error .OutOfGas

/-- Source faults retain their order even at a short entry signature. -/
def Instruction.eval (i : Instruction) (labels : Targets) (pc : UInt256) (before : World)
    (arity : Nat) (args : List UInt256) : Except ExecutionException Update :=
  match i.action with
  | .unavailable => .error .InvalidInstruction
  | .branch cond => do
    let edge : Branch := ⟨cond,(pc+UInt256.ofNat i.span).toNat⟩
    let dest ← edge.run labels ⟨args[0]?,args[1]?,arity⟩ before.gasAvailable
    return .enter {before with gasAvailable := before.gasAvailable-edge.cost} (UInt256.ofNat dest)
  | _ => i.localEval pc before arity args

end Decompiler.IR
