import Decompiler.Proof.Effects
import Decompiler.Proof.System

namespace Decompiler.Proof

open EvmSemantics EVM IR

def referenceOperation (s : State) (op : Operation) (imm : Option (UInt256 × Nat)) :
    Except ExecutionException State :=
  if s.stack.length + op.pushArity > 1024 + op.popArity then .error .StackOverflow
  else if paid : Gas.baseCost s.fork op ≤ s.gasAvailable then
    let t := s.consumeGas _ paid
    match op with
    | .StopArith a => stepF.stopArith s t a
    | .CompBit a => stepF.compBit s t a
    | .Keccak a => stepF.keccak s t a
    | .Env a => stepF.env s t a
    | .Block a => stepF.block s t a
    | .StackMemFlow a => stepF.stackMemFlow s t a
    | .Push a => stepF.push s t a imm
    | .Dup a => stepF.dup s t a
    | .Swap a => stepF.swap s t a
    | .DupN a => stepF.dupN s t a
    | .SwapN a => stepF.swapN s t a
    | .Exchange a => stepF.exchange s t a
    | .Log a => stepF.log s t a
    | .System a => stepF.system s t a
  else .error .OutOfGas

private theorem arith_eq (s t : State) (a : Operation.StopArithOps) :
    (match Scalar.arith a with
     | some f => scalarFrame f s t
     | none => .ok {s with halt := .Success, hReturn := .empty}) = stepF.stopArith s t a := by
  obtain ⟨world,pc,inputs,count,halt,frames⟩ := s
  cases a <;> try rfl
  all_goals cases inputs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        cases ys <;> first | rfl | (by_cases h : Gas.expByteCost world.executionEnv.fork y ≤ t.gasAvailable <;>
          simp [scalarFrame, Scalar.arith, Scalar.eval, Scalar.arity, stepF.stopArith, h, State.consumeGas, State.fork] <;> rfl)

private theorem compare_eq (s t : State) (a : Operation.CompareBitwiseOps) :
    scalarFrame (Scalar.compare a) s t = stepF.compBit s t a := by
  obtain ⟨world,pc,inputs,count,halt,frames⟩ := s
  cases a <;> cases inputs with
    | nil => rfl
    | cons x xs => cases xs <;> rfl

theorem operation_eq (s : State) (op : Operation) (imm : Option (UInt256 × Nat))
    (plain : op ≠ .JUMP) (unconditional : op ≠ .JUMPI) :
    operation s op imm = referenceOperation s op imm := by
  unfold operation referenceOperation
  split <;> try rfl
  split <;> try rfl
  cases op <;> try rfl
  case StopArith => apply arith_eq
  case CompBit => apply compare_eq
  case Keccak => cases ‹Operation.KeccakOps›; apply keccak_eq
  case Env => apply env_eq
  case Block => apply context_eq
  case StackMemFlow => cases ‹Operation.StackMemFlowOps› <;> first | contradiction | apply memory_eq <;> decide
  case System => apply system_eq
  case Log => apply log_eq

end Decompiler.Proof
