import Decompiler.Proof.Targets
import Decompiler.Proof.Kernels

namespace Decompiler.Proof

open EvmSemantics EVM IR

private theorem word_roundtrip (w : UInt256) : UInt256.ofNat w.toNat = w := by
  rcases w with ⟨n,h⟩
  simp [UInt256.ofNat, UInt256.toNat, Fin.ofNat, Nat.mod_eq_of_lt h]

theorem branch_eq (c : Code) (s : State) (source : c.source = s.executionEnv.code)
    (cond : Bool) (imm : Option (UInt256 × Nat)) :
    branchFrame c ⟨cond,s.pc.succ.toNat⟩ s =
      finish s (referenceOperation s (if cond then .JUMPI else .JUMP) imm) := by
  have valid (d : Nat) : c.targets.accepts d = Decode.isValidJumpDest s.executionEnv.code d := by
    rw [c.targets_ok, Targets.accepts_compile, source]
  cases cond
  · by_cases cap : 1025 < s.stack.length
    · simp [branchFrame, Branch.run, referenceOperation, Operation.pushArity, Operation.popArity, cap, finish]
    by_cases gas : 8 ≤ s.gasAvailable
    · cases hs : s.stack with
      | nil => simp [branchFrame, Branch.run, Branch.cost, referenceOperation, Operation.pushArity, Operation.popArity,
          Gas.baseCost, hs, gas, Nat.not_lt.mpr gas, stepF.stackMemFlow, underflow, finish]
      | cons dest rest =>
        have hc : ¬ 1025 < rest.length + 1 := by simpa [hs] using cap
        cases hv : Decode.isValidJumpDest s.executionEnv.code dest.toNat <;>
          simp [branchFrame, Branch.run, Branch.cost, Branch.choose, referenceOperation, Operation.pushArity, Operation.popArity,
            Gas.baseCost, hs, gas, Nat.not_lt.mpr gas, hc, stepF.stackMemFlow, valid, hv, finish, State.consumeGas, word_roundtrip]
    · simp [branchFrame, Branch.run, Branch.cost, referenceOperation, Operation.pushArity, Operation.popArity,
          Gas.baseCost, cap, gas, Nat.lt_of_not_ge gas, finish]
  · by_cases cap : 1026 < s.stack.length
    · simp [branchFrame, Branch.run, referenceOperation, Operation.pushArity, Operation.popArity, cap, finish]
    by_cases gas : 10 ≤ s.gasAvailable
    · cases hs : s.stack with
      | nil => simp [branchFrame, Branch.run, Branch.cost, referenceOperation, Operation.pushArity, Operation.popArity,
          Gas.baseCost, hs, gas, Nat.not_lt.mpr gas, stepF.stackMemFlow, underflow, finish]
      | cons dest rest =>
        cases hr : rest with
        | nil => simp [branchFrame, Branch.run, Branch.cost, referenceOperation, Operation.pushArity, Operation.popArity,
            Gas.baseCost, hs, hr, gas, Nat.not_lt.mpr gas, stepF.stackMemFlow, underflow, finish]
        | cons test tail =>
          have hc : ¬ 1026 < tail.length + 1 + 1 := by simpa [hs, hr] using cap
          by_cases hz : test.toNat = 0 <;>
            cases hv : Decode.isValidJumpDest s.executionEnv.code dest.toNat <;>
              simp [branchFrame, Branch.run, Branch.cost, Branch.choose, referenceOperation, Operation.pushArity, Operation.popArity,
                Gas.baseCost, hs, hr, gas, Nat.not_lt.mpr gas, hc, hz, stepF.stackMemFlow, valid, hv,
                finish, State.consumeGas, State.replaceStackAndIncrPC, word_roundtrip, UInt256.succ] <;> rfl
    · simp [branchFrame, Branch.run, Branch.cost, referenceOperation, Operation.pushArity, Operation.popArity,
          Gas.baseCost, cap, gas, Nat.lt_of_not_ge gas, finish]

end Decompiler.Proof
