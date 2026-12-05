import Decompiler.IR.MemoryOp
import Decompiler.IR.Run

namespace Decompiler.IR
open EvmSemantics EVM

def Runtime.withBytes (r : Runtime) (bytes : ByteArray) : Runtime :=
  {r with world := {r.world with memory := bytes}}

/-- The shell contains registers, gas and suspended frames. Active memory is
    a separate SSA argument, passed unconditionally along the actual edge. -/
structure Activation where
  shell : Runtime
  memory : Memory
  mode : MemoryMode

def Activation.pack (mode : MemoryMode) (r : Runtime) : Activation :=
  ⟨r,⟨r.world.memory,[]⟩,mode⟩

def Activation.erase (a : Activation) := a.shell.withBytes a.memory.bytes
def Activation.observe (a : Activation) := a.erase.observe
def Activation.active (a : Activation) := a.shell.active
def Activation.world (a : Activation) := a.erase.world
def Activation.values (a : Activation) := a.shell.values
def Activation.pc (a : Activation) := a.shell.pc
def Activation.halt (a : Activation) := a.shell.halt
def Activation.callers (a : Activation) := a.shell.callers
def Activation.done (a : Activation) := a.shell.done

def MemoryCommand.virtual (cmd : MemoryCommand) (meter : Meter) (w : World) (m : Memory) (pc : Nat) (use : MemoryUse) :
    Update × Memory :=
  let paid := meter.install w .empty
  match cmd with
  | .bind v => (.advance paid (some v),m)
  | .shuffle => (.parallel paid,m)
  | .enter pc => (.enter paid (UInt256.ofNat pc),m)
  | .load p => (.advance paid (some (m.load p use.first)),m)
  | .store p v => (.advance paid none,m.store p v pc)
  | .hash p n => (.advance paid (some (keccak256 (m.slice p n use))),m)

def Activation.execute (a : Activation) (i : Instruction) (op : LocalOp) : Activation :=
  let r := a.shell
  let selection := r.body.select r.pc i r.values.names r.scheduled
  let ports := selection.ports
  match op.eval i r.body.image.targets r.pc r.world.executionEnv (.ofWorld r.world)
      r.values.names.length (r.values.read ports.inputs) with
  | .error e => {a with shell := {r with halt := .Exception e}}
  | .ok (meter,cmd) =>
    let (update,memory) := cmd.virtual meter r.world a.memory r.pc.toNat (a.mode.useAt r.pc.toNat)
    let next := ({r with scheduled := selection.rest} : Runtime).commit
      (r.pc + UInt256.ofNat i.span) ports update
    ⟨next,memory,a.mode⟩

/-- Calls, precompiles, exceptional frame resumption and truncated PUSH use
    the existing register kernel on the exact reconstructed state. -/
def Activation.step (a : Activation) : Activation := Id.run do
  let r := a.shell
  let env := r.world.executionEnv
  if a.mode != .concrete && r.running &&
      !Precompile.isPrecompileWithConfig env.precompileConfig env.fork env.codeAddr &&
      r.active.image.padding[r.pc.toNat]?.getD 0 == 0 then
    let i := r.active.atPC r.pc
    if let some op := LocalOp.ofAction i.action then
      return ({a with shell := {r with body := r.active}} : Activation).execute i op
  return pack a.mode a.erase.step

end Decompiler.IR
