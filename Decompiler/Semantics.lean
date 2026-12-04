import Decompiler.Control
import Decompiler.Osaka
import Decompiler.Payload

namespace Decompiler

open EvmSemantics EVM

/-- Every finite execution prefix, including prefixes inside nested calls. A
    transition carries the complete reference-machine state: gas, stack, memory,
    storage, call frames, effects and faults. -/
inductive Prefix (stepRel : State → State → Prop) : State → List State → Prop where
  | nil (s : State) : Prefix stepRel s []
  | step {s t : State} {tail : List State} :
      stepRel s t → Prefix stepRel t tail → Prefix stepRel s (t :: tail)

theorem Prefix.mapSteps {r q : State → State → Prop} (lift : ∀ {s t}, r s t → q s t)
    {start : State} {tail : List State} (path : Prefix r start tail) : Prefix q start tail := by
  induction path with
  | nil => exact .nil _
  | step h _ ih => exact .step (lift h) ih

/-- The input supplies the environment; the runtime being compared occupies its
    active code field. Real transaction entry states are a subset of these states. -/
def installCode (runtime : ByteArray) (initial : State) : State :=
  { initial with executionEnv := { initial.executionEnv with code := runtime } }

/-- Select any observation of a finite prefix. Returning none filters prefixes,
    e.g. for a query about completed executions only. -/
def runs {α : Type} (stepRel : State → State → Prop) (runtime : ByteArray) (initial : State)
    (observe : List State → Option α) (out : α) : Prop :=
  initial.executionEnv.fork = .Osaka ∧
    ∃ tail, Prefix stepRel (installCode runtime initial) tail ∧
      observe (installCode runtime initial :: tail) = some out

abbrev Behaves {α : Type} := @runs α Osaka.Step

private def dispatchTable (program : Program) : Std.HashMap Nat DispatchInfo := Id.run do
  let mut table := {}
  for stmt in program do
    match stmt.form with
    | .transfer _ targets =>
      if let some first := stmt.bindings[0]? then table := table.insert first.pc ⟨targets,[]⟩
    | .control tree =>
      if let some encoded := tree.encode (stmt.bindings[0]?.map (·.pc) |>.getD 0) then
        for (pc,targets) in encoded.dispatch do table := table.insert pc targets
    | _ => pure ()
  return table

/-- A lowered DSL program with its dispatch cases indexed once. -/
structure Machine where
  runtime : ByteArray
  table : Std.HashMap Nat DispatchInfo
  payloads : Std.HashMap Nat (List (List UInt8)) := {}

private def machine (program : Program) (image : ByteArray) : Machine :=
  let sites := program.flatMap fun st => match st.form with
    | .control r => r.payloads
    | _ => []
  ⟨image,dispatchTable program,Std.HashMap.ofList sites⟩

/-- Query a recovered REVERT annotation with the actual pre-step code/PC and
    returned buffer. Another code image or an unmatched input keeps the bytes. -/
def Machine.revertView (m : Machine) (s : State) (returned : ByteArray) : Payload.Matched :=
  let cases := if s.executionEnv.code == m.runtime then m.payloads.getD s.pc.toNat [] else []
  Payload.matchBytes cases returned.toList

theorem Machine.revertView_bytes (m : Machine) (s : State) (returned : ByteArray) :
    (m.revertView s returned).bytes = returned.toList := Payload.matchBytes_exact _ _

def prepare (program : Program) : Option Machine := do
  return machine program (← assemble program)

def Machine.cases (m : Machine) (s : State) : List Nat :=
  if s.executionEnv.code = m.runtime then (m.table.getD s.pc.toNat {}).select s.stack else []

/-- An executable step of the DSL, including the residual source semantics. -/
def Machine.step (m : Machine) (s : State) : State :=
  Osaka.padFinalPush s <| match Control.transfer (m.cases s) s with
    | some checked => checked.val
    | none => stepF s

theorem Machine.step_eq_reference (m : Machine) (s : State) : m.step s = Osaka.next s := by
  unfold Machine.step Osaka.next
  apply congrArg (Osaka.padFinalPush s)
  split
  · rename_i checked _
    exact (step_complete checked.property).symm
  · rfl

/-- An independently constructed DSL tree has a meaning through compositional
    lowering and checked dispatch. Invalid SSA operands have no interpretation. -/
def Allows {α : Type} (program : Program) (initial : State)
    (observe : List State → Option α) (out : α) : Prop :=
  ∃ m, prepare program = some m ∧ runs (Osaka.adapt (Control.DslStep m.cases)) m.runtime initial observe out

theorem allows_of_assembly {α : Type} {program : Program} {image : ByteArray}
    (encoded : assemble program = some image) : ∀ initial (observe : List State → Option α) out,
    Behaves image initial observe out → Allows program initial observe out := by
  rintro initial observe out ⟨fork, tail, path, result⟩
  refine ⟨machine program image, by simp [prepare, encoded], fork, tail, ?_, result⟩
  apply path.mapSteps
  rintro s t ⟨original, edge, ht⟩
  exact ⟨original, Control.covers _ edge, ht⟩

/-- Coverage always compares the same original program and environment. -/
def SoundFor {α : Type} (observe : List State → Option α)
    (runtime : ByteArray) (program : Program) : Prop :=
  ∀ initial out, Behaves runtime initial observe out → Allows program initial observe out

/-- Retain the entire finite prefix, including intermediate states. -/
def fullTrace (trace : List State) : Option (List State) := some trace

/-- Includes ordinary STOP, successful return bytes, REVERT bytes or exceptional
    exit. Suspended caller frames mean the whole execution has not yet ended. -/
def terminalResult (trace : List State) : Option ExecutionResult := do
  let last ← trace.getLast?
  guard last.isDone
  return last.toResult

end Decompiler
