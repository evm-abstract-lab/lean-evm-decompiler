import Decompiler.IR.Effects

namespace Decompiler.IR

open EvmSemantics EVM

inductive CallRequest where
  | call (context codeAddress : AccountAddress) (value : UInt256) (input code : ByteArray)
      (gas outOffset outLength : Nat)
  | borrowed (kind : CallKind) (target : AccountAddress) (value : UInt256) (input code : ByteArray)
      (gas outOffset outLength : Nat)
  | create (address : AccountAddress) (value : UInt256) (initCode : ByteArray) (gas : Nat)

/-- Shared frame-entry primitives handle world snapshots and the code/storage
    address distinction. The caller's SSA continuation is saved by the runner. -/
def CallRequest.launch (s : State) (saved : List UInt256) : CallRequest → State
  | .call ctx addr value input code gas off len => s.enterCall saved ctx addr value input code gas off len
  | .borrowed kind addr value input code gas off len => s.enterCallFor kind saved addr value input code gas off len
  | .create addr value code gas => s.enterCreate saved addr value code gas

inductive SystemResult where
  | bind (world : World) (value : UInt256)
  | halt (world : World) (kind : HaltKind) (keepArguments : Bool)
  | invoke (world : World) (request : CallRequest)

def invokeCall (kind : CallKind) (before paid : World)
    (gasArg toArg value inputOffset inputSize outOffset outSize : UInt256)
    (read : Nat → Nat → ByteArray := MachineState.readPadded paid.memory) :
    Except ExecutionException SystemResult := do
  let env := before.executionEnv
  if (match kind with | .Call => true | _ => false) = true ∧ ¬env.permitStateMutation ∧ value.toNat ≠ 0 then throw .StaticModeViolation
  let memory ← paid.touchTwo inputOffset inputSize outOffset outSize
  let target := AccountAddress.ofUInt256 toArg
  let pricedValue := match kind with | .Call | .CallCode => true | _ => false
  let nonzero := value.toNat != 0
  let valueFee := if pricedValue then
    Gas.callSurcharge env.fork nonzero (match kind with | .Call => Gas.callTargetIsNew env.fork memory.accountMap target | _ => false)
    else 0
  let w ← memory.charge (valueFee + Gas.accountColdSurcharge before.carrier target + Gas.delegationAccessCost before.carrier target)
  let forwarded := Gas.forwardGas env.fork w.gasAvailable gasArg.toNat
  let childBudget ← w.charge forwarded
  let stipend := bif pricedValue && nonzero then Gas.callStipend else 0
  if env.depth ≥ 1024 ∨ (pricedValue = true ∧ (w.accountMap env.address).balance < value) then
    return .bind {w with gasAvailable := w.gasAvailable + stipend, returnData := .empty,
                         substate := State.warmCallTarget before.carrier w.substate target} (UInt256.ofNat 0)
  let data := read inputOffset.toNat inputSize.toNat
  let code := State.callTargetCode memory.carrier target
  let request := match kind with
    | .Call => CallRequest.call target target value data code (forwarded+stipend) outOffset.toNat outSize.toNat
    | .CallCode => .call env.address target value data code (forwarded+stipend) outOffset.toNat outSize.toNat
    | k => .borrowed k target 0 data code forwarded outOffset.toNat outSize.toNat
  return .invoke childBudget request

def create (salt : Option UInt256) (paid : World) (value offset size : UInt256)
    (read : Nat → Nat → ByteArray := MachineState.readPadded paid.memory) :
    Except ExecutionException SystemResult := do
  let env := paid.executionEnv
  if ¬env.permitStateMutation then throw .StaticModeViolation
  if Gas.initCodeTooLarge env.fork size.toNat then throw .OutOfGas
  let memory ← paid.touch offset size
  let hashing := if salt.isSome then Gas.create2HashCost size.toNat else 0
  let w ← memory.charge (hashing + Gas.initCodeWordCost env.fork size.toNat)
  let caller := w.accountMap env.address
  if env.depth ≥ 1024 ∨ caller.balance < value ∨ Account.maxNonce ≤ caller.nonce.toNat then
    return .bind {w with returnData := .empty} (UInt256.ofNat 0)
  let gas := Gas.allButOneSixtyFourth env.fork w.gasAvailable
  let parent ← w.charge gas
  let data := read offset.toNat size.toNat
  let address := match salt with
    | none => createAddress env.address caller.nonce
    | some word => create2Address env.address word data
  if (w.accountMap address).isContract then
    let accounts := w.accountMap.set env.address {caller with nonce := caller.nonce + ⟨1⟩}
    return .bind {parent with accountMap := accounts, returnData := .empty} (UInt256.ofNat 0)
  return .invoke parent (.create address value data gas)

def systemReading (read : Nat → Nat → ByteArray) (op : Operation.SystemOps) (before paid : World) (args : List UInt256) :
    Except ExecutionException SystemResult :=
  match op,args with
  | .INVALID,_ => .error .InvalidInstruction
  | .RETURN,off :: len :: _ | .REVERT,off :: len :: _ => do
    let w ← paid.touch off len
    return .halt {w with hReturn := read off.toNat len.toNat}
      (if op == .RETURN then .Returned else .Reverted) false
  | .CALL,gas :: target :: value :: i :: n :: o :: m :: _ => invokeCall .Call before paid gas target value i n o m read
  | .CALLCODE,gas :: target :: value :: i :: n :: o :: m :: _ => invokeCall .CallCode before paid gas target value i n o m read
  | .DELEGATECALL,gas :: target :: i :: n :: o :: m :: _ => invokeCall .DelegateCall before paid gas target 0 i n o m read
  | .STATICCALL,gas :: target :: i :: n :: o :: m :: _ => invokeCall .StaticCall before paid gas target 0 i n o m read
  | .CREATE,value :: off :: n :: _ => create none paid value off n read
  | .CREATE2,value :: off :: n :: salt :: _ => create (some salt) paid value off n read
  | .SELFDESTRUCT,beneficiary :: _ => do
    if ¬before.executionEnv.permitStateMutation then throw .StaticModeViolation
    let addr := AccountAddress.ofUInt256 beneficiary
    let account := before.accountMap addr
    let val := (before.accountMap before.executionEnv.address).balance.toNat != 0
    let w ← paid.charge (Gas.selfDestructSurcharge before.executionEnv.fork account.isEmpty val +
      Gas.selfDestructColdSurcharge before.carrier addr)
    return .halt (w.carrier.selfDestructTo addr).toSharedState .Success true
  | _,_ => .error .StackUnderflow

def system (op : Operation.SystemOps) (before paid : World) (args : List UInt256) :=
  let bytes := match op with | .RETURN | .REVERT => before.memory | _ => paid.memory
  systemReading (MachineState.readPadded bytes) op before paid args

end Decompiler.IR
