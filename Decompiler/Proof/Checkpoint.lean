import Decompiler.IR.Branch
import Decompiler.IR.Code
import Decompiler.IR.Scalar
import EvmSemantics.EVM.StepF
import Decompiler.IR.Calls
import EvmSemantics.EVM.StepF

namespace Decompiler.Proof

open EvmSemantics EVM IR

/-- Source-state projection for a control checkpoint. Operands and the
    successor are computed by the IR match; the tail is trace data. -/
def branchFrame (c : Code) (b : Branch) (s : State) : State :=
  let args := BranchInputs.mk s.stack.head? s.stack[1]? s.stack.length
  match b.run c.targets args s.gasAvailable with
  | .error e => {s with halt := .Exception e}
  | .ok pc => {s with pc := UInt256.ofNat pc, stack := s.stack.drop (if b.conditional then 2 else 1),
                       gasAvailable := s.gasAvailable - b.cost}

def finish (s : State) : Except ExecutionException State → State
  | .error e => {s with halt := .Exception e}
  | .ok t => t

/-- Source-shaped projection of a scalar binding, used in the simulation. -/
def scalarFrame (f : Scalar) (s paid : State) : Except ExecutionException State := do
  let (value,gas) ← f.eval (s.stack.take f.arity) s.fork paid.gasAvailable
  return ({paid with gasAvailable := gas} : State).replaceStackAndIncrPC (value :: s.stack.drop f.arity)

def effectFrame (s : State) (arity : Nat) (result : EffectResult) : Except ExecutionException State := do
  let (world,word) ← result
  let remaining := s.stack.drop arity
  let values := match word with | some v => v :: remaining | none => remaining
  return {s with toSharedState := world, pc := s.pc.succ, stack := values}

def systemFrame (s : State) (arity : Nat) (result : Except ExecutionException SystemResult) :
    Except ExecutionException State := do
  let remaining := s.stack.drop arity
  match ← result with
  | .bind world v => return {s with toSharedState := world, pc := s.pc.succ, stack := v :: remaining}
  | .halt world kind keep => return {s with toSharedState := world, halt := kind, stack := if keep then s.stack else remaining}
  | .invoke world child => return child.launch {s with toSharedState := world} remaining

def duplicate (s : State) (depth span : Nat) : Except ExecutionException State :=
  match s.stack[depth]? with
  | some value => .ok (s.replaceStackAndIncrPC (value :: s.stack) span)
  | none => .error .StackUnderflow

def exchange (s : State) (a b span : Nat) : Except ExecutionException State :=
  match s.stack.exchange a b with
  | some values => .ok (s.replaceStackAndIncrPC values span)
  | none => .error .StackUnderflow

def paidOperation (s t : State) (op : Operation) (imm : Option (UInt256 × Nat)) : Except ExecutionException State :=
  let args := s.stack.take op.popArity
  match op with
  | .StopArith a => match Scalar.arith a with
    | some f => scalarFrame f s t
    | none => .ok {s with halt := .Success, hReturn := .empty}
  | .CompBit a => scalarFrame (Scalar.compare a) s t
  | .Keccak _ => effectFrame s 2 (keccak t.toSharedState args)
  | .Env a => effectFrame s op.popArity (environment a s.toSharedState t.toSharedState args)
  | .Block a => effectFrame s op.popArity (contextWord a t.toSharedState args)
  | .StackMemFlow .JUMP | .StackMemFlow .JUMPI => .error .BadJumpDestination
  | .StackMemFlow a => effectFrame s op.popArity (memoryStorage a s.pc s.toSharedState t.toSharedState args)
  | .Push a => match a.width.val, imm with
    | 0,_ => .ok (t.replaceStackAndIncrPC (0 :: s.stack))
    | _+1,some (v,n) => .ok (t.replaceStackAndIncrPC (v :: s.stack) (n+1))
    | _+1,none => .error .InvalidInstruction
  | .Dup a => duplicate t a.idx.val 1
  | .Swap a => exchange t 0 (a.idx.val+1) 1
  | .DupN a => duplicate t a.n.val 2
  | .SwapN a => exchange t 0 (a.n.val+1) 2
  | .Exchange a => exchange t (a.n+1) (a.m+1) 2
  | .Log a => effectFrame s op.popArity (emitLog a.topics.val t.toSharedState args)
  | .System a => systemFrame s op.popArity (system a s.toSharedState t.toSharedState args)

def operation (s : State) (op : Operation) (imm : Option (UInt256 × Nat)) : Except ExecutionException State :=
  if s.stack.length + op.pushArity > 1024 + op.popArity then .error .StackOverflow
  else if paid : Gas.baseCost s.fork op ≤ s.gasAvailable then
    paidOperation s (s.consumeGas _ paid) op imm
  else .error .OutOfGas

def modelExecute (c : Code) (s : State) : State :=
  match c.operationAt s.pc s.fork with
  | none => {s with halt := .Exception .InvalidInstruction}
  | some (.JUMP, _) => branchFrame c ⟨false,s.pc.succ.toNat⟩ s
  | some (.JUMPI, _) => branchFrame c ⟨true,s.pc.succ.toNat⟩ s
  | some (op, imm) => finish s (operation s op imm)

def modelStep (c : Code) (s : State) : State :=
  match s.halt with
  | .Running =>
    if h : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr then
      match Precompile.runWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr
          s.executionEnv.calldata s.gasAvailable h with
      | .success output used => {s with halt := .Returned, hReturn := output, gasAvailable := s.gasAvailable - used}
      | .outOfGas => {s with halt := .Exception .OutOfGas, hReturn := .empty, gasAvailable := 0}
    else modelExecute c s
  | _ => match s.callStack with
    | [] => s
    | saved :: tail => s.resumeByHalt saved tail

end Decompiler.Proof
