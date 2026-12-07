import Decompiler.IR.MemoryOp

namespace Decompiler.IR
open EvmSemantics EVM

inductive BufferOp where
  | byte | copy | external | calldata | code | returndata | finish (kind : HaltKind) | log (count : Nat) | stop
  deriving Inhabited

def BufferOp.ofAction : Action → Option BufferOp
  | .state .memoryByte => some .byte
  | .state .memoryCopy => some .copy
  | .environment .CALLDATACOPY => some .calldata
  | .environment .EXTCODECOPY => some .external
  | .environment .CODECOPY => some .code
  | .environment .RETURNDATACOPY => some .returndata
  | .system .RETURN => some (.finish .Returned)
  | .system .REVERT => some (.finish .Reverted)
  | .log count => some (.log count)
  | .stop => some .stop
  | _ => none

def Meter.touchBoth (s : Meter) (dst src n : UInt256) : Except ExecutionException Meter := do
  let a := MachineState.activeWordsAfter s.words.toNat dst.toNat n.toNat
  let b := MachineState.activeWordsAfter a src.toNat n.toNat
  let paid ← s.charge (MachineState.memCost b - MachineState.memCost s.words.toNat)
  return {paid with words := UInt256.ofNat b}

def BufferOp.copyInput (s : Meter) (dst src n : UInt256) (source : ByteArray) :
    Except ExecutionException (Meter × MemoryCommand) := do
  let expanded ← s.touch dst n
  return (← expanded.charge (Gas.copyWordCost n),.assign dst.toNat (.view source src.toNat n.toNat))

def BufferOp.paid (op : BufferOp) (env : ExecutionEnv) (ret : ByteArray) (code : AccountAddress → ByteArray)
    (cold : AccountAddress → Nat) (s : Meter)
    (args : List UInt256) : Except ExecutionException (Meter × MemoryCommand) := do
  match op with
  | .byte =>
    let p :: v :: _ := args | throw .StackUnderflow
    return (← s.touch p 1,.assign p.toNat (.byte (UInt8.ofNat (v.toNat % 256))))
  | .copy =>
    let dst :: src :: n :: _ := args | throw .StackUnderflow
    let expanded ← s.touchBoth dst src n
    return (← expanded.charge (Gas.copyWordCost n),.copy dst.toNat src.toNat n.toNat)
  | .external =>
    let target :: dst :: src :: n :: _ := args | throw .StackUnderflow
    let address := AccountAddress.ofUInt256 target
    let expanded ← s.touch dst n
    return (← expanded.charge (Gas.copyWordCost n + cold address),
      .external address dst.toNat (.view (code address) src.toNat n.toNat))
  | .calldata | .code | .returndata =>
    let dst :: src :: n :: _ := args | throw .StackUnderflow
    match op with
    | .calldata => copyInput s dst src n env.calldata
    | .code => copyInput s dst src n env.code
    | _ =>
      if src.toNat+n.toNat > ret.size then throw .InvalidMemoryAccess
      copyInput s dst src n ret
  | .finish kind =>
    let p :: n :: _ := args | throw .StackUnderflow
    return (← s.touch p n,.finish kind p.toNat n.toNat)
  | .log count =>
    if !env.permitStateMutation then throw .StaticModeViolation
    let p :: n :: fields := args | throw .StackUnderflow
    let expanded ← s.touch p n
    let paid ← expanded.charge (Gas.logDataCost n)
    unless count ≤ fields.length do throw .StackUnderflow
    return (paid,.log p.toNat n.toNat (fields.take count).toArray)
  | .stop => return (s,.stop)

def BufferOp.eval (op : BufferOp) (i : Instruction) (env : ExecutionEnv) (ret : ByteArray)
    (code : AccountAddress → ByteArray) (cold : AccountAddress → Nat) (s : Meter) (arity : Nat) (args : List UInt256) : Except ExecutionException (Meter × MemoryCommand) := do
  if arity+i.produced > 1024+i.required then throw .StackOverflow
  op.paid env ret code cold (← s.charge i.fee) args

end Decompiler.IR
