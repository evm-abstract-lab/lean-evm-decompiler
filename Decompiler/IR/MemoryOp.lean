import Decompiler.IR.Evaluate
import Decompiler.IR.Memory

namespace Decompiler.IR
open EvmSemantics EVM

/-- Scalar and memory operations for which a frame can retain its memory SSA argument. -/
inductive LocalOp where
  | literal (v : UInt256) | shuffle | scalar (f : Scalar) | branch (conditional : Bool)
  | load | store | hash | size | gas | pc | caller | callvalue | calldataSize | calldataLoad
  deriving Inhabited

def LocalOp.ofAction : Action → Option LocalOp
  | .constant v => some (.literal v)
  | .checkpoint _ => some .shuffle
  | .expression f => some (.scalar f)
  | .branch c => some (.branch c)
  | .state .memoryLoad => some .load
  | .state .memoryStore => some .store
  | .hash => some .hash
  | .state .memorySize => some .size
  | .state .remainingGas => some .gas
  | .state .sourcePC => some .pc
  | .environment .CALLER => some .caller
  | .environment .CALLVALUE => some .callvalue
  | .environment .CALLDATASIZE => some .calldataSize
  | .environment .CALLDATALOAD => some .calldataLoad
  | _ => none

/-- Gas and the active-word high-water mark are separate from the stored bytes. -/
structure Meter where
  gas : Nat
  words : UInt256
  deriving Inhabited

def Meter.ofWorld (w : World) : Meter := ⟨w.gasAvailable,w.activeWords⟩
def Meter.install (s : Meter) (w : World) (bytes : ByteArray) : World :=
  {w with gasAvailable := s.gas, activeWords := s.words, memory := bytes}

def Meter.charge (s : Meter) (fee : Nat) : Except ExecutionException Meter :=
  if fee ≤ s.gas then .ok {s with gas := s.gas-fee} else .error .OutOfGas

def Meter.touch (s : Meter) (p n : UInt256) : Except ExecutionException Meter := do
  let count := MachineState.activeWordsAfter s.words.toNat p.toNat n.toNat
  let paid ← s.charge (MachineState.memCost count - MachineState.memCost s.words.toNat)
  return {paid with words := UInt256.ofNat count}

inductive MemoryCommand where
  | bind (v : UInt256) | shuffle | enter (dest : Nat)
  | load (offset : Nat) | store (offset : Nat) (value : UInt256) | hash (offset size : Nat)
  | assign (offset : Nat) (value : Fragment)
  | external (address : AccountAddress) (offset : Nat) (value : Fragment)
  | copy (dst src size : Nat)
  | finish (kind : HaltKind) (offset size : Nat)
  | stop
  | log (offset size : Nat) (fields : Array UInt256)
  | world (value : World) (result : Option UInt256)
  deriving Inhabited

/-- Address/arity and expansion errors precede every access. This produces a
    command over an arbitrary byte representation, without touching the bytes. -/
def LocalOp.paid (op : LocalOp) (pc : UInt256) (env : ExecutionEnv) (s : Meter)
    (arity required : Nat) (args : List UInt256) : Except ExecutionException (Meter × MemoryCommand) := do
  match op with
  | .literal v => return (s,.bind v)
  | .shuffle => if arity < required then throw .StackUnderflow else return (s,.shuffle)
  | .scalar f =>
    let (v,leftover) ← f.eval args env.fork s.gas
    return ({s with gas := leftover},.bind v)
  | .gas => return (s,.bind (UInt256.ofNat s.gas))
  | .pc => return (s,.bind pc)
  | .size => return (s,.bind (UInt256.ofNat (32*s.words.toNat)))
  | .caller => return (s,.bind env.caller.toUInt256)
  | .callvalue => return (s,.bind env.weiValue)
  | .calldataSize => return (s,.bind (UInt256.ofNat env.calldata.size))
  | .calldataLoad =>
    let p :: _ := args | throw .StackUnderflow
    return (s,.bind (MachineState.readWord env.calldata p.toNat))
  | .load =>
    let p :: _ := args | throw .StackUnderflow
    return (← s.touch p 32,.load p.toNat)
  | .store =>
    let p :: v :: _ := args | throw .StackUnderflow
    return (← s.touch p 32,.store p.toNat v)
  | .hash =>
    let p :: n :: _ := args | throw .StackUnderflow
    let expanded ← s.touch p n
    return (← expanded.charge (Gas.keccakWordCost n),.hash p.toNat n.toNat)
  | .branch _ => throw .BadJumpDestination

def LocalOp.eval (op : LocalOp) (i : Instruction) (labels : Targets) (pc : UInt256)
    (env : ExecutionEnv) (s : Meter) (arity : Nat) (args : List UInt256) :
    Except ExecutionException (Meter × MemoryCommand) := do
  if let .branch conditional := op then
    let edge : Branch := ⟨conditional,(pc+UInt256.ofNat i.span).toNat⟩
    let dest ← edge.run labels ⟨args[0]?,args[1]?,arity⟩ s.gas
    return ({s with gas := s.gas-edge.cost},.enter dest)
  if arity + i.produced > 1024+i.required then throw .StackOverflow
  let paid ← s.charge i.fee
  op.paid pc env paid arity i.required args

/-- Execute a command over the byte-array reference representation. -/
def MemoryCommand.eager (cmd : MemoryCommand) (meter : Meter) (w : World) : Update :=
  let new := meter.install w w.memory
  match cmd with
  | .bind v => .advance new (some v)
  | .shuffle => .parallel new
  | .enter pc => .enter new (UInt256.ofNat pc)
  | .load p => .advance new (some (MachineState.readWord w.memory p))
  | .store p v => .advance {new with memory := MachineState.writeBytes w.memory (be32 v) p} none
  | .hash p n => .advance new (some (keccak256 (MachineState.readPadded w.memory p n)))
  | .world value result => .advance {value with memory := w.memory} result
  | .external a p f => .advance {new with
      memory := MachineState.writeBytes w.memory f.bytes p
      substate := w.substate.addAccessedAccount a} none
  | .assign p f => .advance {new with memory := MachineState.writeBytes w.memory f.bytes p} none
  | .copy dst src n => .advance {new with memory := MachineState.writeBytes w.memory (MachineState.readPadded w.memory src n) dst} none
  | .finish kind off n => .halt {new with hReturn := MachineState.readPadded w.memory off n} kind false
  | .stop => .halt {new with hReturn := .empty} .Success true
  | .log p n fields =>
    .advance {new with substate := w.substate.appendLog ⟨w.executionEnv.address,fields,MachineState.readPadded w.memory p n⟩} none

end Decompiler.IR
