import Decompiler.Proof.ValueInputs
import Decompiler.Proof.CallMemory
import Decompiler.IR.MemoryRegisters
import Decompiler.IR.BufferOp
import Decompiler.IR.WorldOp
import Decompiler.IR.Optimized.Run

namespace Decompiler.IR
open EvmSemantics EVM

def Optimized.Runtime.withBytes (r : Optimized.Runtime) (bytes : ByteArray) : Optimized.Runtime :=
  {r with world := {r.world with memory := bytes}}

structure CallerBindings (bytes : ByteArray) where
  arguments : List Flow.BoundWord
  cells : Flow.Cells UInt256 AccountAddress
  valid : Proof.ValueCells.Holds cells bytes

structure SuspendedMemory where
  registers : MemoryRegisters
  image : ByteArray
  site : Nat
  correct : registers.bytes = image
  mode : MemoryMode
  bindings : Option (CallerBindings registers.bytes)

/-- The shell contains registers, gas and suspended frames. Active memory is
    a separate SSA argument, passed unconditionally along the actual edge. -/
structure Activation where
  shell : Optimized.Runtime
  memory : MemoryRegisters
  mode : MemoryMode
  saved : List SuspendedMemory := []
  evidence : Option (Flow.Evidence shell.values.observe memory.bytes) := none

def Activation.pack (mode : MemoryMode) (r : Optimized.Runtime) : Activation :=
  ⟨r,⟨⟨r.world.memory,[]⟩,[],#[]⟩,mode,[],none⟩

def Activation.erase (a : Activation) := a.shell.withBytes a.memory.bytes
def Activation.observe (a : Activation) := a.erase.observe
def Activation.active (a : Activation) := a.shell.active
def Activation.world (a : Activation) := a.erase.world
def Activation.values (a : Activation) := a.shell.values
def Activation.pc (a : Activation) := a.shell.pc
def Activation.halt (a : Activation) := a.shell.halt
def Activation.callers (a : Activation) := a.shell.callers
def Activation.done (a : Activation) := a.shell.done

def Activation.executeWith (a : Activation) (i : Instruction)
    (eval : Nat → List UInt256 → Except ExecutionException (Meter × MemoryCommand)) : Activation :=
  let r := a.shell
  let selection := Optimized.select r.body r.flow r.pc i r.values.names r.scheduled
  let ports := selection.ports
  match eval r.values.names.length (r.values.read ports.inputs) with
  | .error e => {a with shell := {r with halt := .Exception e}}
  | .ok (meter,cmd) =>
    let (update,memory) := cmd.virtual meter r.world a.memory r.pc.toNat (a.mode.useAt r.pc.toNat) (a.mode.hintAt r.pc.toNat)
    let next := ({r with scheduled := selection.rest} : Optimized.Runtime).commit
      (r.pc + UInt256.ofNat i.span) ports update
    ⟨next,memory,a.mode,a.saved,none⟩

def Activation.bindings (a : Activation) : Flow.Evidence a.values.observe a.memory.bytes :=
  match a.evidence with
  | some f => f
  | none => .blank _ _

/-- Instantiate the compiled operands against the arriving SSA block
    parameters. The selected word/byte operation consumes the parameter
    directly and carries its equality proof into the next checkpoint. -/
def Activation.executeFlow (a : Activation) (i : Instruction)
    (compute : Nat → List UInt256 → Except ExecutionException (Meter × MemoryCommand))
    (decorate : List Flow.BoundWord → MemoryCommand → Flow.Event)
    (uses : ∀ xs c, (decorate xs c).uses xs) : Activation :=
  let r := a.shell
  let incoming := a.bindings
  let tags := (i.specialize incoming.frame.stack).inputs
  let selection := Optimized.select r.body r.flow r.pc i r.values.names r.scheduled
  let ports := selection.ports
  match compute r.values.names.length (tags.map Flow.Word.raw) with
  | .error e => {a with shell := {r with halt := .Exception e}}
  | .ok (meter,cmd) =>
    let event := decorate tags cmd
    let out := event.run meter r.world a.memory r.pc.toNat (a.mode.useAt r.pc.toNat)
      (a.mode.hintAt r.pc.toNat) incoming.frame.cells incoming.cells_ok
      (incoming.next.operands event (Proof.ValueInputs.uses_stack (uses tags cmd)))
    let ready : Optimized.Runtime := {r with scheduled := selection.rest}
    let pc := r.pc + UInt256.ofNat i.span
    let next := ready.commit pc ports out.motion.toUpdate
    let context := Proof.ValueStack.committed ready pc i ports selection.agrees incoming out
    ⟨next,out.memory,a.mode,a.saved,context.map (fun e =>
      (e.edge r.body.image.targets r.pc.toNat next.pc.toNat).link (next.body.atPC next.pc) (a.mode.ruleAt next.pc.toNat))⟩

def Activation.execute (a : Activation) (i : Instruction) (op : LocalOp) :=
  let r := a.shell
  let compute := op.eval i r.body.image.targets r.pc r.world.executionEnv (.ofWorld r.world)
  if a.mode matches .checked .. then
    a.executeFlow i compute (Flow.localEvent op r.world.executionEnv.caller) (Proof.ValueInputs.local_uses op r.world.executionEnv.caller)
  else a.executeWith i compute

def Activation.buffer (a : Activation) (i : Instruction) (op : BufferOp) :=
  let w := a.shell.world
  let compute := op.eval i w.executionEnv w.returnData (fun addr => (w.accountMap addr).code)
    (Gas.accountColdSurcharge w.carrier) (.ofWorld w)
  if a.mode matches .checked .. then a.executeFlow i compute (Flow.bufferEvent op) (Proof.ValueInputs.buffer_uses op)
  else a.executeWith i compute

def Activation.worldOp (a : Activation) (i : Instruction) (op : WorldOp) :=
  let r := a.shell
  let compute := op.command i r.pc {r.world with memory := .empty}
  if a.mode matches .checked .. then a.executeFlow i compute (fun _ c => .native c) (by intros; trivial)
  else a.executeWith i compute

def Activation.record (a : Activation) (next : Optimized.Runtime) (image : ByteArray)
    (exactImage : a.memory.bytes = image) (bindings : Option (CallerBindings a.memory.bytes) := none) : Activation :=
  let depth := next.callers.length
  let saved := if depth > a.callers.length then ⟨a.memory,image,a.pc.toNat,exactImage,a.mode,bindings⟩ :: a.saved
    else if depth < a.callers.length then a.saved.drop 1 else a.saved
  let mode := if depth > a.callers.length then a.mode.forBody next.body else a.mode
  {pack mode next with saved}

def Activation.message (a : Activation) (i : Instruction) (op : Operation.SystemOps) : Activation :=
  let r := a.erase
  let selection := Optimized.select r.body r.flow r.pc i r.values.names r.scheduled
  let ports := selection.ports
  let read := fun p n => a.memory.heap.slice p n (a.mode.useAt r.pc.toNat)
  match run : i.message op r.world r.values.names.length (r.values.read ports.inputs) read with
  | .error e => {a with shell := {a.shell with halt := .Exception e}}
  | .ok update =>
    let ready : Optimized.Runtime := {r with scheduled := selection.rest}
    let pc := r.pc+UInt256.ofNat i.span
    let next := ready.commit pc ports update
    if a.mode matches .checked .. then
      let before := a.bindings
      let arguments := (i.specialize before.frame.stack).remaining
      let saved : CallerBindings a.memory.bytes := if (Flow.callInputIndex op).isSome then
          ⟨arguments,before.frame.cells,before.cells_ok⟩
        else ⟨arguments,[],Proof.ValueCells.empty _⟩
      let resumed := a.record next r.world.memory rfl (some saved)
      let bank := Proof.CallMemory.immediateCells ready pc ports i op r.values.names.length (r.values.read ports.inputs)
        read before.frame.cells before.cells_ok update run
      let ev : Option (Flow.Evidence next.values.observe resumed.memory.bytes) :=
        Proof.ValueStack.afterMessage ready pc i ports selection.agrees before update resumed.memory bank.val bank.property
      ⟨next,resumed.memory,resumed.mode,resumed.saved,ev.map (·.link (next.body.atPC next.pc) (resumed.mode.ruleAt next.pc.toNat))⟩
    else a.record next r.world.memory rfl

def Activation.restore (a : Activation) (p : Optimized.ReturnPoint) (outer : List Optimized.ReturnPoint)
    (parent : SuspendedMemory) (older : List SuspendedMemory) (flag : UInt256) (out : ByteArray)
    (refund : Nat) (accounts : AccountMap) (sub : Substate) : Activation :=
  let received := Fragment.view out 0 (min out.size p.size)
  let memory := parent.registers.define p.offset received parent.site
  let next := a.shell.restoreBytes p outer flag out refund accounts sub .empty
  let mode := parent.mode.forBody p.body
  let evidence : Option (Flow.Evidence next.values.observe memory.bytes) := do
    let caller ← parent.bindings
    let xs := Flow.Word.param flag :: caller.arguments
    if h : xs.map Flow.Word.raw = next.values.observe then
      let window : Flow.Window := ⟨some p.offset,some received.size⟩
      let valid := Proof.ValueCells.outside_return parent.registers caller.valid window p.offset received parent.site
        (by simp [window]) (by simp [window])
      let restored : Flow.Evidence next.values.observe memory.bytes := ⟨⟨xs,caller.cells.outside window⟩,h,valid,{}⟩
      return restored.link (next.body.atPC next.pc) (mode.ruleAt next.pc.toNat)
    else none
  ⟨next,memory,mode,older,evidence⟩

def Activation.resume (a : Activation) (p : Optimized.ReturnPoint) (outer : List Optimized.ReturnPoint)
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
      return ({a with shell := {r with body := r.active, flow := r.activeFlow}} : Activation).execute i op
    if let some op := BufferOp.ofAction i.action then
      return ({a with shell := {r with body := r.active, flow := r.activeFlow}} : Activation).buffer i op
    if let some op := WorldOp.ofAction i.action then
      return ({a with shell := {r with body := r.active, flow := r.activeFlow}} : Activation).worldOp i op
    if let .system op := i.action then
      return ({a with shell := {r with body := r.active, flow := r.activeFlow}} : Activation).message i op
  let current := a.erase
  return a.record current.step current.world.memory rfl

end Decompiler.IR
