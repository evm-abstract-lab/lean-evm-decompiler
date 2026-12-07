import Decompiler.IR.Code
import Decompiler.IR.Values
import Decompiler.IR.Scalar
import Decompiler.IR.Calls
import Decompiler.IR.DefUse

namespace Decompiler.IR

open EvmSemantics EVM

/-- Wiring of block arguments, resolved by the specializer on register names. -/
inductive Parallel where
  | carry
  | alias (parameter : Nat)
  | exchange (first second : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive StateOp where
  | memoryLoad | memoryStore | memoryByte | memoryCopy | memorySize
  | storageLoad | storageStore | transientLoad | transientStore | sourcePC | remainingGas
  deriving Repr, DecidableEq, Inhabited

def StateOp.operation : StateOp → Operation.StackMemFlowOps
  | .memoryLoad => .MLOAD
  | .memoryStore => .MSTORE
  | .memoryByte => .MSTORE8
  | .memoryCopy => .MCOPY
  | .memorySize => .MSIZE
  | .storageLoad => .SLOAD
  | .storageStore => .SSTORE
  | .transientLoad => .TLOAD
  | .transientStore => .TSTORE
  | .sourcePC => .PC
  | .remainingGas => .GAS

inductive Action where
  | checkpoint (wiring : Parallel)
  | constant (value : UInt256)
  | expression (fn : Scalar)
  | environment (op : Operation.EnvOps)
  | context (op : Operation.BlockOps)
  | state (op : StateOp)
  | hash
  | log (topics : Nat)
  | system (op : Operation.SystemOps)
  | branch (conditional : Bool)
  | stop
  | invalid
  | unavailable
  deriving Repr, DecidableEq, Inhabited

structure Instruction where
  action : Action
  fee : Nat
  required : Nat
  produced : Nat
  span : Nat
  deriving Repr, DecidableEq, Inhabited

def Instruction.lower (fork : Fork) : Decoded → Instruction
  | none => ⟨.unavailable,0,0,0,1⟩
  | some (op,imm) => Id.run do
    let action : Action := match op with
      | .StopArith a => (Scalar.arith a).map Action.expression |>.getD .stop
      | .CompBit a => .expression (Scalar.compare a)
      | .Keccak _ => .hash
      | .Env a => .environment a
      | .Block a => .context a
      | .Push a =>
        if a.width.val == 0 then .constant 0
        else (imm.map (fun (w,_) => Action.constant w)).getD .invalid
      | .Dup a => .checkpoint (.alias a.idx.val)
      | .Swap a => .checkpoint (.exchange 0 (a.idx.val+1))
      | .DupN a => .checkpoint (.alias a.n.val)
      | .SwapN a => .checkpoint (.exchange 0 (a.n.val+1))
      | .Exchange a => .checkpoint (.exchange (a.n+1) (a.m+1))
      | .POP | .JUMPDEST => .checkpoint .carry
      | .JUMP => .branch false
      | .JUMPI => .branch true
      | .MLOAD => .state .memoryLoad
      | .MSTORE => .state .memoryStore
      | .MSTORE8 => .state .memoryByte
      | .MCOPY => .state .memoryCopy
      | .MSIZE => .state .memorySize
      | .SLOAD => .state .storageLoad
      | .SSTORE => .state .storageStore
      | .TLOAD => .state .transientLoad
      | .TSTORE => .state .transientStore
      | .PC => .state .sourcePC
      | .GAS => .state .remainingGas
      | .Log a => .log a.topics.val
      | .System a => .system a
    let span := match op with
      | .Push p => if p.width.val == 0 then 1 else (imm.map Prod.snd).getD 0 + 1
      | .DupN _ | .SwapN _ | .Exchange _ => 2
      | _ => 1
    return ⟨action,Gas.baseCost fork op,op.popArity,op.pushArity,span⟩

/-- An open SSA block signature is specialized into named uses and edge
    arguments. This compilation depends only on names, never on their values. -/
structure Plan (α : Type) where
  inputs : List α
  remaining : List α
  parallel : Option (List α)

def Instruction.specialize (i : Instruction) {α : Type} (names : List α) : Plan α :=
  let rest := names.drop i.required
  let moves := match i.action with
    | .checkpoint (.alias k) => names[k]?.map (· :: names)
    | .checkpoint (.exchange a b) => names.exchange a b
    | _ => some rest
  ⟨names.take i.required,rest,moves⟩

/-- Checked source image and editable executable SSA templates. Each new
    block signature can be specialized without looking at operand values. -/
structure Body where
  image : Code
  fork : Fork
  statements : Array Instruction
  valueFlow : DefUse := {}

def Body.compile (image : Code) (fork : Fork := .Osaka) : Body where
  fork := fork
  image := image
  statements := Array.ofFn fun p : Fin image.source.size =>
    Instruction.lower fork (do
      let (o,imm) ← image.sourceInstruction p.val
      guard (o.availableInFork fork)
      return (o,imm))
def Body.ofBytes (source : ByteArray) (fork : Fork := .Osaka) := compile (Code.compile source) fork

def Body.resolve (root : Body) (env : ExecutionEnv) : Body :=
  if root.image.source = env.code ∧ root.fork = env.fork then root else ofBytes env.code env.fork

def Body.atPC (b : Body) (pc : UInt256) :=
  b.statements[pc.toNat]?.getD (Instruction.lower b.fork (some (.STOP,none)))

def Body.successors (b : Body) (pc : UInt256) : List Nat :=
  let i := b.atPC pc
  let next := (pc + UInt256.ofNat i.span).toNat
  match i.action with
  | .branch cond => (Branch.mk cond next).successors b.image.targets
  | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT | .system .SELFDESTRUCT | .system .INVALID => []
  | _ => [next]

end Decompiler.IR
