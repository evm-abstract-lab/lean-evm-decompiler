import Decompiler.IR.Optimized.Block
import Decompiler.IR.Evaluate
import Decompiler.Invocation

namespace Decompiler.IR.Optimized

open EvmSemantics EVM

/-- A suspended call stores immutable caller locals and a named result. The
    model's frame record is reconstructed only when a trace is requested. -/
structure ReturnPoint where
  body : Body
  values : Values
  pc : UInt256
  environment : ExecutionEnv
  gas : Nat
  activeWords : UInt256
  memory : ByteArray
  returnData : ByteArray
  offset : Nat
  size : Nat
  snapshot : AccountMap
  substate : Substate
  createAddress : Option AccountAddress
  flow : DefUse := {}

def ReturnPoint.observe (p : ReturnPoint) : Frame :=
  {pc := p.pc, stack := p.values.observe, gasAvailable := p.gas,
   activeWords := p.activeWords, memory := p.memory, returnData := p.returnData, executionEnv := p.environment,
   retOffset := p.offset, retSize := p.size, snapAccountMap := p.snapshot, snapSubstate := p.substate,
   createAddr := p.createAddress}

structure Runtime where
  body : Body
  world : World
  pc : UInt256
  values : Values := {}
  halt : HaltKind := .Running
  callers : List ReturnPoint := []
  execLength : Nat := 0
  scheduled : List Point := []
  flow : DefUse := {}

def Runtime.start (body : Body) (input : Invocation) (flow : DefUse := {}) : Runtime :=
  ⟨body,(input.start body.image.source).toSharedState,0,{},.Running,[],0,[],flow⟩

def Runtime.observe (r : Runtime) : State :=
  {toSharedState := r.world, pc := r.pc, halt := r.halt, execLength := r.execLength,
   stack := r.values.observe, callStack := r.callers.map ReturnPoint.observe}

def ReturnPoint.ofFrame (resolve : ExecutionEnv → Body) (f : Frame) : ReturnPoint :=
  ⟨resolve f.executionEnv,Values.parameters f.stack,f.pc,f.executionEnv,f.gasAvailable,f.activeWords,
   f.memory,f.returnData,f.retOffset,f.retSize,f.snapAccountMap,f.snapSubstate,f.createAddr,{}⟩

/-- Import a checkpoint for debuggers and differential tests. Ordinary
    execution keeps its SSA activation across steps using Runtime.start. -/
def Runtime.ofState (root : Body) (s : State) (flow : DefUse := {}) : Runtime :=
  ⟨root.resolve s.executionEnv,s.toSharedState,s.pc,Values.parameters s.stack,s.halt,
   s.callStack.map (ReturnPoint.ofFrame root.resolve),s.execLength,[],
    if root.image.source == s.executionEnv.code && root.fork == s.executionEnv.fork then flow else {}⟩

def Runtime.running (r : Runtime) := match r.halt with | .Running => true | _ => false

def Runtime.done (r : Runtime) := !r.running && r.callers.isEmpty

def Runtime.follow (r : Runtime) (pc : UInt256) (values : Values) (endBlock := false) : Runtime :=
  let entry := endBlock || r.body.image.targets.accepts pc.toNat
  {r with pc, values := if entry then values.enter pc.toNat (r.flow.entries.getD pc.toNat #[]) else values, scheduled := if entry then [] else r.scheduled}

def Runtime.active (r : Runtime) : Body :=
  r.body.resolve r.world.executionEnv

/-- A plan belongs to its source body. Imported child code receives the generic
    representation; returning to a suspended caller restores its own plan. -/
def Runtime.activeFlow (r : Runtime) : DefUse :=
  if r.body.image.source == r.world.executionEnv.code && r.body.fork == r.world.executionEnv.fork
  then r.flow else {}

def Runtime.restoreBytes (r : Runtime) (p : ReturnPoint) (outer : List ReturnPoint)
    (flag : UInt256) (out : ByteArray) (refund : Nat) (accounts : AccountMap) (sub : Substate) (bytes : ByteArray) : Runtime :=
  let caller := {r.world with
    gasAvailable := p.gas+refund, activeWords := p.activeWords,
    memory := bytes, returnData := out,
    accountMap := accounts, substate := sub, executionEnv := p.environment}
  let state := {r with world := caller, body := p.body, callers := outer, halt := .Running, flow := p.flow}
  state.follow p.pc (p.values.bind p.values.names flag) true

def Runtime.restore (r : Runtime) (p : ReturnPoint) (outer : List ReturnPoint)
    (flag : UInt256) (out : ByteArray) (refund : Nat) (accounts : AccountMap) (sub : Substate) : Runtime :=
  r.restoreBytes p outer flag out refund accounts sub (State.writeReturn p.memory out p.offset p.size)

/-- Choose the exact return buffer, gas refund and account snapshot once.
    Each memory representation installs those same return values. -/
def Runtime.resumeWith {α : Type} (r : Runtime) (p : ReturnPoint) (idle : α)
    (restore : UInt256 → ByteArray → Nat → AccountMap → Substate → α) : α := Id.run do
  let child := r.world
  match r.halt with
  | .Reverted => return restore 0 child.hReturn child.gasAvailable p.snapshot p.substate
  | .Exception _ => return restore 0 .empty 0 p.snapshot p.substate
  | .Running => return idle
  | .Returned | .Success =>
    let some addr := p.createAddress | return restore 1 child.hReturn child.gasAvailable child.accountMap child.substate
    let fee := State.codeDepositPerByte * child.hReturn.size
    if fee ≤ child.gasAvailable ∧ ¬child.hReturn.size > State.maxCodeSize ∧
        ¬State.isReservedCodePrefix child.executionEnv.fork child.hReturn then
      let accounts := child.accountMap.set addr {(child.accountMap addr) with code := child.hReturn}
      return restore addr.toUInt256 .empty (child.gasAvailable-fee) accounts child.substate
    if child.executionEnv.fork < .Homestead ∧ ¬child.hReturn.size > State.maxCodeSize ∧
        ¬State.isReservedCodePrefix child.executionEnv.fork child.hReturn then
      return restore addr.toUInt256 .empty child.gasAvailable child.accountMap child.substate
    return restore 0 .empty 0 p.snapshot p.substate

def Runtime.resume (r : Runtime) (p : ReturnPoint) (outer : List ReturnPoint) : Runtime :=
  r.resumeWith p r (r.restore p outer)

def Runtime.invoke (r : Runtime) (remaining : Values) (world : World) (request : CallRequest) : Runtime :=
  let child := request.launch (world.carrier r.pc) []
  match child.callStack with
  | f :: _ =>
    let saved : ReturnPoint := ⟨r.body,remaining,f.pc,f.executionEnv,
      f.gasAvailable,f.activeWords,f.memory,f.returnData,f.retOffset,f.retSize,f.snapAccountMap,f.snapSubstate,f.createAddr,r.flow⟩
    let body := Body.ofBytes child.executionEnv.code child.executionEnv.fork
    ⟨body,child.toSharedState,0,{},.Running,saved :: r.callers,r.execLength,[],{}⟩
  | [] => {r with halt := .Exception .InvalidInstruction}

def Runtime.commit (r : Runtime) (next : UInt256) (p : Plan (ValueId r.values.definitions.size)) :
    Update → Runtime
  | .advance w value =>
    let values := match value with
      | some result => r.values.bindAt r.flow r.pc.toNat p.inputs p.remaining result
      | none => r.values.pass p.remaining
    ({r with world := w} : Runtime).follow next values
  | .parallel w => ({r with world := w} : Runtime).follow next (r.values.pass (p.parallel.getD []))
  | .enter w pc => ({r with world := w} : Runtime).follow pc (r.values.pass p.remaining) true
  | .halt w kind keep =>
    {r with world := w, halt := kind, values := if keep then r.values else r.values.pass p.remaining}
  | .invoke w request => r.invoke (r.values.pass p.remaining) w request

def Runtime.execute (r : Runtime) (i : Instruction) : Runtime :=
  let selection := select r.body r.flow r.pc i r.values.names r.scheduled
  let p := selection.ports
  let next := {r with scheduled := selection.rest}
  match i.eval r.body.image.targets r.pc r.world r.values.names.length (r.values.read p.inputs) with
  | .error e => {r with halt := .Exception e}
  | .ok change => next.commit (r.pc + UInt256.ofNat i.span) p change

/-- One source checkpoint, using the frame's compiled SSA operands. A fault
    retains the pre-instruction state; a later step resumes a suspended caller. -/
def Runtime.rawStep (r : Runtime) : Runtime := Id.run do
  if !r.running then
    return match r.callers with | [] => r | p :: rest => r.resume p rest
  let env := r.world.executionEnv
  if pre : Precompile.isPrecompileWithConfig env.precompileConfig env.fork env.codeAddr then
    match Precompile.runWithConfig env.precompileConfig env.fork env.codeAddr env.calldata r.world.gasAvailable pre with
    | .outOfGas => return {r with halt := .Exception .OutOfGas, world := {r.world with gasAvailable := 0, hReturn := .empty}}
    | .success out used => return {r with halt := .Returned, world := {r.world with hReturn := out, gasAvailable := r.world.gasAvailable-used}}
  let active := r.active
  return ({r with body := active, flow := r.activeFlow} : Runtime).execute (active.atPC r.pc)

/-- Physical PUSH data stays in the code image. Padding changes the SSA
    result only at a successfully executed, truncated literal checkpoint. -/
def Runtime.pad (r next : Runtime) : Runtime := Id.run do
  let missing := r.active.image.padding[r.pc.toNat]?.getD 0
  if missing == 0 || !r.running || !next.running then return next
  let env := r.world.executionEnv
  if Precompile.isPrecompileWithConfig env.precompileConfig env.fork env.codeAddr then return next
  match next.values.names with
  | id :: rest =>
    let value := UInt256.ofNat ((next.values.word id).toNat <<< (8*missing))
    return {next with values := next.values.bind rest value}
  | [] => return next

def Runtime.step (r : Runtime) : Runtime := r.pad r.rawStep

/-- The implementation emits the same checkpoint observations as the fixed
    language. The correspondence itself is proved in the implementation layer. -/
inductive Runtime.Trace : Runtime → List State → Prop where
  | nil (r) : Runtime.Trace r []
  | step {r tail} (active : ¬r.done) (rest : Runtime.Trace r.step tail) :
      Runtime.Trace r (r.step.observe :: tail)

inductive Runtime.Reaches (start : Runtime) : Runtime → Prop where
  | initial : Runtime.Reaches start start
  | step {r} : Runtime.Reaches start r → ¬r.done → Runtime.Reaches start r.step

end Decompiler.IR.Optimized
