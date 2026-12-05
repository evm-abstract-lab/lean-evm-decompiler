import EvmSemantics.EVM.Step
import EvmSemantics.EVM.Gas
import EvmSemantics.Crypto.Keccak256

namespace Decompiler.IR

open EvmSemantics EVM

/-- Memory, accounts, access lists and the message environment. Operand values
    are supplied by each SSA expression. -/
abbrev World := SharedState
abbrev EffectResult := Except ExecutionException (World × Option UInt256)

def World.carrier (w : World) (pc : UInt256 := 0) : State :=
  {toSharedState := w, pc, stack := [], callStack := [], halt := .Running, execLength := 0}

def World.charge (w : World) (fee : Nat) : Except ExecutionException World :=
  if fee ≤ w.gasAvailable then .ok {w with gasAvailable := w.gasAvailable - fee}
  else .error .OutOfGas

def World.expandTo (w : World) (words : Nat) : Except ExecutionException World := do
  let paid ← w.charge (MachineState.memCost words - MachineState.memCost w.activeWords.toNat)
  return {paid with activeWords := UInt256.ofNat words}

def World.touch (w : World) (offset len : UInt256) :=
  w.expandTo (MachineState.activeWordsAfter w.activeWords.toNat offset.toNat len.toNat)

def World.touchTwo (w : World) (a n b m : UInt256) :=
  let first := MachineState.activeWordsAfter w.activeWords.toNat a.toNat n.toNat
  w.expandTo (MachineState.activeWordsAfter first b.toNat m.toNat)

def readBuffer (w : World) (src dst len : UInt256) (data : ByteArray) : EffectResult := do
  let expanded ← w.touch dst len
  let paid ← expanded.charge (Gas.copyWordCost len)
  let bytes := MachineState.readPadded data src.toNat len.toNat
  return ({paid with memory := MachineState.writeBytes w.memory bytes dst.toNat}, none)

def environment (o : Operation.EnvOps) (before paid : World) (args : List UInt256) : EffectResult :=
  let env := before.executionEnv
  let state := before.carrier
  match o,args with
  | .ADDRESS,_ => .ok (paid,some env.address.toUInt256)
  | .ORIGIN,_ => .ok (paid,some env.origin.toUInt256)
  | .CALLER,_ => .ok (paid,some env.caller.toUInt256)
  | .CALLVALUE,_ => .ok (paid,some env.weiValue)
  | .GASPRICE,_ => .ok (paid,some env.gasPrice)
  | .CALLDATASIZE,_ => .ok (paid,some (UInt256.ofNat env.calldata.size))
  | .CODESIZE,_ => .ok (paid,some (UInt256.ofNat env.code.size))
  | .RETURNDATASIZE,_ => .ok (paid,some (UInt256.ofNat before.returnData.size))
  | .CALLDATALOAD, off :: _ =>
    .ok (paid,some (UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (MachineState.readPadded env.calldata off.toNat 32))))
  | .BALANCE, addr :: _ | .EXTCODESIZE, addr :: _ | .EXTCODEHASH, addr :: _ => do
    let address := AccountAddress.ofUInt256 addr
    let account := before.accountMap address
    let (fee,value) := match o with
      | .BALANCE => (Gas.balanceTotal state addr, account.balance)
      | .EXTCODESIZE => (Gas.extcodesizeTotal state addr, UInt256.ofNat account.code.size)
      | _ => (Gas.extcodehashTotal state addr, account.codeHash)
    let w ← before.charge fee
    return ({w with substate := w.substate.addAccessedAccount address}, some value)
  | .CALLDATACOPY, dst :: src :: len :: _ => readBuffer paid src dst len env.calldata
  | .CODECOPY, dst :: src :: len :: _ => readBuffer paid src dst len env.code
  | .RETURNDATACOPY, dst :: src :: len :: _ =>
    if src.toNat+len.toNat > before.returnData.size then .error .InvalidMemoryAccess
    else readBuffer paid src dst len before.returnData
  | .EXTCODECOPY, addr :: dst :: src :: len :: _ => do
    let address := AccountAddress.ofUInt256 addr
    let expanded ← paid.touch dst len
    let w ← expanded.charge (Gas.copyWordCost len + Gas.accountColdSurcharge state address)
    let bytes := MachineState.readPadded (before.accountMap address).code src.toNat len.toNat
    return ({w with memory := MachineState.writeBytes before.memory bytes dst.toNat,
                    substate := before.substate.addAccessedAccount address}, none)
  | _,_ => .error .StackUnderflow

def contextWord (op : Operation.BlockOps) (w : World) (args : List UInt256) : EffectResult :=
  let env := w.executionEnv
  let header := env.header
  match op,args with
  | .BLOCKHASH,n :: _ => .ok (w,some (header.blockHash n))
  | .COINBASE,_ => .ok (w,some header.coinbase.toUInt256)
  | .TIMESTAMP,_ => .ok (w,some header.timestamp)
  | .NUMBER,_ => .ok (w,some header.number)
  | .PREVRANDAO,_ => .ok (w,some header.prevRandao)
  | .GASLIMIT,_ => .ok (w,some header.gasLimit)
  | .CHAINID,_ => .ok (w,some header.chainId)
  | .SELFBALANCE,_ => .ok (w,some (w.accountMap env.address).balance)
  | .BASEFEE,_ => .ok (w,some header.baseFeePerGas)
  | .BLOBHASH,i :: _ => .ok (w,some (env.blobVersionedHashes[i.toNat]?.getD 0))
  | .BLOBBASEFEE,_ => .ok (w,some header.blobBaseFee)
  | _,_ => .error .StackUnderflow

def keccak (paid : World) (args : List UInt256) : EffectResult := do
  let offset :: len :: _ := args | throw .StackUnderflow
  let expanded ← paid.touch offset len
  let w ← expanded.charge (Gas.keccakWordCost len)
  return (w, some (EvmSemantics.keccak256 (MachineState.readPadded w.memory offset.toNat len.toNat)))

def storageWrite (paid : World) (key value : UInt256) : EffectResult := do
  let address := paid.executionEnv.address
  let acc := paid.accountMap address
  let current := acc.storage key
  let original := paid.substate.originalStorage address key
  let fork := paid.executionEnv.fork
  let cost := Gas.sstoreCost fork original current value + Gas.sstoreColdSurcharge paid.carrier key
  let w ← paid.charge cost
  let refund := (paid.substate.refundBalance.toNat : Int) + Gas.sstoreRefund fork original current value
  let sub := {paid.substate.addAccessedStorageKey (address,key) with
    refundBalance := UInt256.ofNat (if refund < 0 then 0 else refund.toNat)}
  return ({w with accountMap := w.accountMap.set address {acc with storage := acc.storage.set key value}, substate := sub}, none)

def memoryStorage (op : Operation.StackMemFlowOps) (pc : UInt256) (before paid : World)
    (args : List UInt256) : EffectResult :=
  let env := before.executionEnv
  match op with
  | .SSTORE | .TSTORE =>
    if ¬env.permitStateMutation then .error .StaticModeViolation
    else if op == .SSTORE && Gas.sstoreSentry env.fork paid.gasAvailable then .error .OutOfGas
    else match args with
      | key :: value :: _ =>
        if op == .SSTORE then storageWrite paid key value
        else
          let acc := before.accountMap env.address
          let accounts := before.accountMap.set env.address {acc with tstorage := acc.tstorage.set key value}
          .ok ({paid with accountMap := accounts}, none)
      | _ => .error .StackUnderflow
  | _ => match op,args with
    | .MLOAD,off :: _ => do
      let w ← paid.touch off 32
      let (value,memory) := MachineState.mload w.toMachineState off
      return ({w with toMachineState := memory},some value)
    | .MSTORE,off :: value :: _ => do
      let w ← paid.touch off 32
      return ({w with toMachineState := MachineState.mstore w.toMachineState off value}, none)
    | .MSTORE8,off :: value :: _ => do
      let w ← paid.touch off 1
      return ({w with toMachineState := MachineState.mstore8 w.toMachineState off value}, none)
    | .MCOPY,dst :: src :: len :: _ => do
      let w ← paid.touchTwo dst len src len
      let w ← w.charge (Gas.copyWordCost len)
      return ({w with toMachineState := MachineState.mcopy w.toMachineState dst src len}, none)
    | .SLOAD,key :: _ => do
      let w ← before.charge (Gas.sloadTotal before.carrier key)
      return ({w with substate := before.substate.addAccessedStorageKey (env.address,key)}, some ((w.accountMap env.address).storage key))
    | .TLOAD,key :: _ => .ok (paid,some ((paid.accountMap env.address).tstorage key))
    | .MSIZE,_ => .ok (paid,some (MachineState.msize paid.toMachineState))
    | .GAS,_ => .ok (paid,some (UInt256.ofNat paid.gasAvailable))
    | .PC,_ => .ok (paid,some pc)
    | .JUMPDEST,_ | .POP,_ :: _ => .ok (paid,none)
    | _,_ => .error .StackUnderflow

def emitLog (count : Nat) (paid : World) (args : List UInt256) : EffectResult := do
  if ¬paid.executionEnv.permitStateMutation then throw .StaticModeViolation
  let offset :: len :: fields := args | throw .StackUnderflow
  let expanded ← paid.touch offset len
  let w ← expanded.charge (Gas.logDataCost len)
  if ¬ count ≤ fields.length then throw .StackUnderflow
  let entry : LogEntry := ⟨paid.executionEnv.address, (fields.take count).toArray,
    MachineState.readPadded paid.memory offset.toNat len.toNat⟩
  return ({w with substate := paid.substate.appendLog entry}, none)

end Decompiler.IR
