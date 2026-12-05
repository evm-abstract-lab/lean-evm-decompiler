import Decompiler.Osaka
import Decompiler.Invocation

namespace Decompiler

open EvmSemantics EVM

inductive Prefix (step : State → State → Prop) : State → List State → Prop where
  | nil (s : State) : Prefix step s []
  | step {s t : State} {tail : List State} : step s t → Prefix step t tail → Prefix step s (t :: tail)

theorem Prefix.mapSteps {r q : State → State → Prop} (lift : ∀ {s t}, r s t → q s t)
    {start : State} {tail : List State} (path : Prefix r start tail) : Prefix q start tail := by
  induction path with
  | nil => exact .nil _
  | step h _ ih => exact .step (lift h) ih

def runs {α : Type} (step : State → State → Prop) (start : State)
    (observe : List State → Option α) (out : α) : Prop :=
  ∃ tail, Prefix step start tail ∧ observe (start :: tail) = some out

def Behaves {α : Type} (source : ByteArray) (entry : Invocation)
    (observe : List State → Option α) (out : α) : Prop :=
  runs Osaka.Step (entry.start source) observe out

def fullTrace (trace : List State) : Option (List State) := some trace

def terminalResult (trace : List State) : Option ExecutionResult := do
  let last ← trace.getLast?
  guard last.isDone
  return last.toResult

end Decompiler
