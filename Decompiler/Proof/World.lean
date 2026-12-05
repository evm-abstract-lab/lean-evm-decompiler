import Decompiler.Proof.Checkpoint

namespace Decompiler.Proof

open EvmSemantics EVM IR

theorem transient_ne : (Operation.StackMemFlowOps.TSTORE == .SSTORE) = false := rfl

theorem word32 : (32 : UInt256).toNat = 32 := rfl
theorem word1 : (1 : UInt256).toNat = 1 := rfl

theorem succ_as_add (pc : UInt256) : pc.succ = pc + UInt256.ofNat 1 := rfl

def balanceTotalFee (w : World) (a : UInt256) := Gas.balanceTotal w.carrier a
theorem balanceTotal_world (s : State) (a : UInt256) :
    Gas.balanceTotal s a = balanceTotalFee s.toSharedState a := rfl

def extcodesizeTotalFee (w : World) (a : UInt256) := Gas.extcodesizeTotal w.carrier a
theorem extcodesizeTotal_world (s : State) (a : UInt256) :
    Gas.extcodesizeTotal s a = extcodesizeTotalFee s.toSharedState a := rfl

def extcodehashTotalFee (w : World) (a : UInt256) := Gas.extcodehashTotal w.carrier a
theorem extcodehashTotal_world (s : State) (a : UInt256) :
    Gas.extcodehashTotal s a = extcodehashTotalFee s.toSharedState a := rfl

def accountColdSurchargeFee (w : World) (a : AccountAddress) := Gas.accountColdSurcharge w.carrier a
theorem accountColdSurcharge_world (s : State) (a : AccountAddress) :
    Gas.accountColdSurcharge s a = accountColdSurchargeFee s.toSharedState a := rfl

def sloadTotalFee (w : World) (a : UInt256) := Gas.sloadTotal w.carrier a
theorem sloadTotal_world (s : State) (a : UInt256) :
    Gas.sloadTotal s a = sloadTotalFee s.toSharedState a := rfl

def slotCold (env : ExecutionEnv) (sub : Substate) (key : UInt256) :=
  if env.fork ≥ .Berlin && !sub.isWarmStorageKey (env.address,key) then 2100 else 0
theorem slotCold_eq (s : State) (key : UInt256) :
    Gas.sstoreColdSurcharge s key = slotCold s.executionEnv s.substate key := rfl

def delegationAccessCostFee (w : World) (a : AccountAddress) := Gas.delegationAccessCost w.carrier a
theorem delegationAccessCost_world (s : State) (a : AccountAddress) :
    Gas.delegationAccessCost s a = delegationAccessCostFee s.toSharedState a := rfl

def selfDestructColdSurchargeFee (w : World) (a : AccountAddress) := Gas.selfDestructColdSurcharge w.carrier a
theorem selfDestructColdSurcharge_world (s : State) (a : AccountAddress) :
    Gas.selfDestructColdSurcharge s a = selfDestructColdSurchargeFee s.toSharedState a := rfl

def warmTarget (w : World) := State.warmCallTarget w.carrier
theorem warmTarget_world (s : State) (sub : Substate) (target : AccountAddress) :
    State.warmCallTarget s sub target = warmTarget s.toSharedState sub target := rfl

def targetCode (w : World) := State.callTargetCode w.carrier
theorem targetCode_world (s : State) (target : AccountAddress) :
    State.callTargetCode s target = targetCode s.toSharedState target := rfl

end Decompiler.Proof
