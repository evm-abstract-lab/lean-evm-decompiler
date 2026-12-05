import EvmSemantics.EVM.State

namespace Decompiler

open EvmSemantics EVM

/-- All caller and world inputs are supplied by the invocation. A bytecode
    frame always starts running at PC zero with fresh local machine data. -/
structure Invocation where
  environment : ExecutionEnv
  accounts : AccountMap
  substate : Substate
  gas : Nat

def Invocation.start (input : Invocation) (source : ByteArray) : State :=
  { toMachineState :=
      { gasAvailable := input.gas, activeWords := 0, memory := .empty, returnData := .empty, hReturn := .empty }
    accountMap := input.accounts, substate := input.substate
    executionEnv := {input.environment with fork := .Osaka, code := source}
    pc := 0, stack := [], execLength := 0, halt := .Running }

end Decompiler
