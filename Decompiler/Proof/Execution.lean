import Decompiler.Proof.Dispatch
import Decompiler.Osaka
import EvmSemantics.EVM.StepDeterminism

namespace Decompiler.Proof

open EvmSemantics EVM IR

theorem instruction_eq (c : Code) (s : State) (source : c.source = s.executionEnv.code) :
    c.operationAt s.pc s.fork = s.decoded := by
  unfold Code.operationAt Code.sourceInstruction State.decoded
  rw [source]
  cases Decode.decodeAt s.executionEnv.code s.pc.toNat with
  | none => rfl
  | some pair =>
    obtain ⟨op,imm⟩ := pair
    by_cases allowed : op.availableInFork s.fork <;> simp [allowed, guard]

private theorem execute_eq (c : Code) (s : State) (source : c.source = s.executionEnv.code) :
    modelExecute c s = finish s (match s.decoded with
      | none => .error .InvalidInstruction
      | some (op,imm) => referenceOperation s op imm) := by
  unfold modelExecute
  rw [instruction_eq c s source]
  cases s.decoded with
  | none => rfl
  | some pair =>
    obtain ⟨op,imm⟩ := pair
    cases op <;> first | exact congrArg (finish s) (operation_eq _ _ _ (by intro h; cases h) (by intro h; cases h)) | skip
    case StackMemFlow flow =>
      cases flow <;> first | exact congrArg (finish s) (operation_eq _ _ _ (by intro h; cases h) (by intro h; cases h)) | skip
      case JUMP => exact branch_eq c s source false imm
      case JUMPI => exact branch_eq c s source true imm

theorem step_eq (c : Code) (s : State) (source : c.source = s.executionEnv.code) :
    modelStep c s = EVM.stepF s := by
  cases hr : s.halt with
  | Running =>
    by_cases hp : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr = true
    · simp only [modelStep, hr, dite_eq_left hp]
      cases h : Precompile.runWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr
          s.executionEnv.calldata s.gasAvailable hp with
      | success out used => exact (step_complete (.precompileSuccess s out used hr hp h)).symm
      | outOfGas => exact (step_complete (.precompileOog s hr hp h)).symm
    · simp only [modelStep, hr, dite_eq_right hp]
      rw [execute_eq c s source]
      have raw : stepFE s = (match s.decoded with
          | none => .error .InvalidInstruction
          | some (op,imm) => referenceOperation s op imm) := by
        unfold stepFE
        simp only [Id.run, hr]
        split
        · contradiction
        · cases s.decoded with
          | none => rfl
          | some pair => obtain ⟨op,imm⟩ := pair; cases op <;> rfl
      unfold stepF
      rw [← raw]
      cases stepFE s <;> rfl
  | _ =>
    unfold modelStep stepF stepFE
    simp only [hr, Id.run]
    cases s.callStack <;> rfl

end Decompiler.Proof
