import Decompiler.IR.MemoryRegisters
import Decompiler.IR.BufferOp
import Decompiler.IR.WorldOp
import Decompiler.IR.Run

namespace Decompiler.IR
open EvmSemantics EVM

def Runtime.withBytes (r : Runtime) (bytes : ByteArray) : Runtime :=
  {r with world := {r.world with memory := bytes}}

structure SuspendedMemory where
  registers : MemoryRegisters
  image : ByteArray
  site : Nat
  correct : registers.bytes = image

/-- The shell contains registers, gas and suspended frames. Active memory is
    a separate SSA argument, passed unconditionally along the actual edge. -/
structure Activation where
  shell : Runtime
  memory : MemoryRegisters
  mode : MemoryMode
  saved : List SuspendedMemory := []

def Activation.pack (mode : MemoryMode) (r : Runtime) : Activation :=
  ⟨r,⟨⟨r.world.memory,[]⟩,[],#[]⟩,mode,[]⟩

def Activation.erase (a : Activation) := a.shell.withBytes a.memory.bytes
def Activation.observe (a : Activation) := a.erase.observe
def Activation.active (a : Activation) := a.shell.active
def Activation.world (a : Activation) := a.erase.world
def Activation.values (a : Activation) := a.shell.values
def Activation.pc (a : Activation) := a.shell.pc
def Activation.halt (a : Activation) := a.shell.halt
def Activation.callers (a : Activation) := a.shell.callers
def Activation.done (a : Activation) := a.shell.done

def MemoryCommand.virtual (cmd : MemoryCommand) (meter : Meter) (w : World) (m : MemoryRegisters) (pc : Nat) (use : MemoryUse) (hint : MemoryHint) :
    Update × MemoryRegisters :=
  let paid := meter.install w .empty
  match cmd with
  | .bind v => (.advance paid (some v),m)
  | .shuffle => (.parallel paid,m)
  | .enter pc => (.enter paid (UInt256.ofNat pc),m)
  | .load p =>
    let binding := m.resolve p use hint
    (.advance paid (some binding.value),m.remember p binding hint)
  | .store p v => (.advance paid none,m.store p v pc)
  | .hash p n => (.advance paid (some (keccak256 (m.heap.slice p n use))),m)
  | .world value result => (.advance value result,m)
  | .external a p f => (.advance {paid with substate := w.substate.addAccessedAccount a} none,m.define p f pc)
  | .assign p f => (.advance paid none,m.define p f pc)
  | .copy dst src n => (.advance paid none,m.define dst (.buffer (m.heap.range src n)) pc)
  | .finish kind p n => (.halt {paid with hReturn := m.heap.slice p n use} kind false,m)
  | .stop => (.halt {paid with hReturn := .empty} .Success true,m)
  | .log p n fields =>
    let entry : LogEntry := ⟨w.executionEnv.address,fields,m.heap.slice p n use⟩
    (.advance {paid with substate := w.substate.appendLog entry} none,m)

def Activation.executeWith (a : Activation) (i : Instruction)
    (eval : Nat → List UInt256 → Except ExecutionException (Meter × MemoryCommand)) : Activation :=
  let r := a.shell
  let selection := r.body.select r.pc i r.values.names r.scheduled
  let ports := selection.ports
  match eval r.values.names.length (r.values.read ports.inputs) with
  | .error e => {a with shell := {r with halt := .Exception e}}
  | .ok (meter,cmd) =>
    let (update,memory) := cmd.virtual meter r.world a.memory r.pc.toNat (a.mode.useAt r.pc.toNat) (a.mode.hintAt r.pc.toNat)
    let next := ({r with scheduled := selection.rest} : Runtime).commit
      (r.pc + UInt256.ofNat i.span) ports update
    ⟨next,memory,a.mode,a.saved⟩

def Activation.execute (a : Activation) (i : Instruction) (op : LocalOp) :=
  let r := a.shell
  a.executeWith i (op.eval i r.body.image.targets r.pc r.world.executionEnv (.ofWorld r.world))

def Activation.buffer (a : Activation) (i : Instruction) (op : BufferOp) :=
  let w := a.shell.world
  a.executeWith i (op.eval i w.executionEnv w.returnData (fun addr => (w.accountMap addr).code)
    (Gas.accountColdSurcharge w.carrier) (.ofWorld w))

def Activation.worldOp (a : Activation) (i : Instruction) (op : WorldOp) :=
  let r := a.shell
  a.executeWith i (op.command i r.pc {r.world with memory := .empty})

def Activation.record (a : Activation) (next : Runtime) (image : ByteArray)
    (exactImage : a.memory.bytes = image) : Activation :=
  let depth := next.callers.length
  let saved := if depth > a.callers.length then ⟨a.memory,image,a.pc.toNat,exactImage⟩ :: a.saved
    else if depth < a.callers.length then a.saved.drop 1 else a.saved
  {pack a.mode next with saved}

/-- Message inputs and initcode are taken from the current SSA byte source.
    The shared call kernel still receives the exact saved caller image. -/
def Instruction.message (i : Instruction) (op : Operation.SystemOps) (world : World)
    (arity : Nat) (args : List UInt256) (read : Nat → Nat → ByteArray) : Except ExecutionException Update :=
  if arity+i.produced > 1024+i.required then .error .StackOverflow
  else if i.fee ≤ world.gasAvailable then
    Update.systemResult (systemReading read op world {world with gasAvailable := world.gasAvailable-i.fee} args)
  else .error .OutOfGas

def Activation.message (a : Activation) (i : Instruction) (op : Operation.SystemOps) : Activation :=
  let r := a.erase
  let selection := r.body.select r.pc i r.values.names r.scheduled
  let ports := selection.ports
  let read := fun p n => a.memory.heap.slice p n (a.mode.useAt r.pc.toNat)
  match i.message op r.world r.values.names.length (r.values.read ports.inputs) read with
  | .error e => {a with shell := {a.shell with halt := .Exception e}}
  | .ok update =>
    a.record (({r with scheduled := selection.rest} : Runtime).commit (r.pc+UInt256.ofNat i.span) ports update) r.world.memory rfl

def Activation.restore (a : Activation) (p : ReturnPoint) (outer : List ReturnPoint)
    (parent : SuspendedMemory) (older : List SuspendedMemory) (flag : UInt256) (out : ByteArray)
    (refund : Nat) (accounts : AccountMap) (sub : Substate) : Activation :=
  let received := Fragment.view out 0 (min out.size p.size)
  let memory := parent.registers.define p.offset received parent.site
  ⟨a.shell.restoreBytes p outer flag out refund accounts sub .empty,memory,a.mode,older⟩

def Activation.resume (a : Activation) (p : ReturnPoint) (outer : List ReturnPoint)
    (parent : SuspendedMemory) (older : List SuspendedMemory) :=
  a.shell.resumeWith p a (a.restore p outer parent older)

/-- An unrecognized or imported parent uses the exact native return path. -/
def Activation.resume? (a : Activation) : Option Activation :=
  if a.shell.running then none else
  match a.callers,a.saved with
  | p :: outer, parent :: older =>
    if parent.image = p.memory then some (a.resume p outer parent older) else none
  | _,_ => none

/-- Calls, precompiles, exceptional frame resumption and truncated PUSH use
    the existing register kernel on the exact reconstructed state. -/
def Activation.step (a : Activation) : Activation := Id.run do
  let r := a.shell
  let env := r.world.executionEnv
  if let some next := a.resume? then return next
  if a.mode != .concrete && r.running &&
      !Precompile.isPrecompileWithConfig env.precompileConfig env.fork env.codeAddr &&
      r.active.image.padding[r.pc.toNat]?.getD 0 == 0 then
    let i := r.active.atPC r.pc
    if let some op := LocalOp.ofAction i.action then
      return ({a with shell := {r with body := r.active}} : Activation).execute i op
    if let some op := BufferOp.ofAction i.action then
      return ({a with shell := {r with body := r.active}} : Activation).buffer i op
    if let some op := WorldOp.ofAction i.action then
      return ({a with shell := {r with body := r.active}} : Activation).worldOp i op
    if let .system op := i.action then
      return ({a with shell := {r with body := r.active}} : Activation).message i op
  let current := a.erase
  return a.record current.step current.world.memory rfl

end Decompiler.IR
