import Decompiler.DSL
import Decompiler.IR.Activation
import Decompiler.Observation
import Decompiler.Payload

namespace Decompiler

open EvmSemantics EVM

structure Machine where
  body : IR.Body
  suggestions : Std.HashMap Nat DispatchInfo
  payloads : Std.HashMap Nat (List (List UInt8)) := {}
  memoryMode : IR.MemoryMode := .concrete

def Machine.code (m : Machine) := m.body.image

def Machine.start (m : Machine) (input : Invocation) := IR.Activation.pack (m.memoryMode.forBody m.body) (IR.Runtime.start m.body input)

def Machine.runtime (m : Machine) : ByteArray := m.code.source

def machine (program : Program) : Machine :=
  let hints := (program.layout.encode 0).map (·.dispatch) |>.getD #[]
  ⟨program.executable, Std.HashMap.ofList hints.toList, Std.HashMap.ofList program.layout.payloads, program.memoryMode⟩

def Machine.revertView (m : Machine) (s : State) (returned : ByteArray) : Payload.Matched :=
  let cases := if s.executionEnv.code == m.runtime then m.payloads.getD s.pc.toNat [] else []
  Payload.matchBytes cases returned.toList

theorem Machine.revertView_bytes (m : Machine) (s : State) (returned : ByteArray) :
    (m.revertView s returned).bytes = returned.toList := Payload.matchBytes_exact _ _

def prepare (program : Program) : Option Machine := do
  guard (program.executable.fork = .Osaka)
  let _ ← assemble program
  return machine program

/-- Compatibility entry for a single externally supplied checkpoint. -/
def Machine.step (m : Machine) (s : State) : State :=
  ((IR.Runtime.ofState m.body s).step).observe

/-- Finite observations are emitted by the actual register interpreter. -/
inductive IR.Runtime.Trace : IR.Runtime → List State → Prop where
  | nil (r) : IR.Runtime.Trace r []
  | step {r tail} (active : ¬r.done) (rest : IR.Runtime.Trace r.step tail) :
    IR.Runtime.Trace r (r.step.observe :: tail)

inductive IR.Runtime.Reaches (start : IR.Runtime) : IR.Runtime → Prop where
  | initial : IR.Runtime.Reaches start start
  | step {r} : IR.Runtime.Reaches start r → ¬r.done → IR.Runtime.Reaches start r.step

inductive IR.Activation.Trace : IR.Activation → List State → Prop where
  | nil (a) : IR.Activation.Trace a []
  | step {a tail} (active : ¬a.done) (rest : IR.Activation.Trace a.step tail) :
    IR.Activation.Trace a (a.step.observe :: tail)

inductive IR.Activation.Reaches (start : IR.Activation) : IR.Activation → Prop where
  | initial : IR.Activation.Reaches start start
  | step {a} : IR.Activation.Reaches start a → ¬a.done → IR.Activation.Reaches start a.step

def Allows {α : Type} (program : Program) (entry : Invocation)
    (observe : List State → Option α) (out : α) : Prop :=
  ∃ m, prepare program = some m ∧ ∃ tail, (m.start entry).Trace tail ∧
    observe ((m.start entry).observe :: tail) = some out

/-- Optimization preserves admission, exact finite observations and every
    actual in-frame edge of the optimized executable. -/
structure SoundFor {α : Type} (observe : List State → Option α)
    (source : ByteArray) (program : Program) : Prop where
  installed : ∃ m, prepare program = some m ∧ m.runtime = source
  behavior : ∀ entry out, Behaves source entry observe out ↔ Allows program entry observe out
  controlFlow : ∀ m, prepare program = some m → ∀ entry r, (m.start entry).Reaches r →
    r.halt = .Running → r.step.halt = .Running → r.callers.length = r.step.callers.length →
    r.step.pc.toNat ∈ r.active.successors r.pc

end Decompiler
