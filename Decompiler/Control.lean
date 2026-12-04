import EvmSemantics.EVM.StepDeterminism
import Decompiler.DSL

namespace Decompiler.Control

open EvmSemantics EVM

inductive Destination where
  | candidate (pc : Nat)
  | residual (operand : Nat)
  deriving DecidableEq, Repr

def Destination.pc : Destination → Nat
  | .candidate pc | .residual pc => pc

/-- Enter a recovered case only when its label is the actual runtime operand. -/
def select (cases : List Nat) (operand : Nat) : Destination :=
  match cases with
  | [] => .residual operand
  | pc :: rest => if pc = operand then .candidate pc else select rest operand

@[simp] theorem select_pc (cases : List Nat) (operand : Nat) :
    (select cases operand).pc = operand := by
  induction cases with
  | nil => rfl
  | cons pc rest ih =>
    by_cases h : pc = operand
    · simp [select, h, Destination.pc]
    · simpa only [select, if_neg h] using ih

private def checked (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

/-- A verified transfer at an ordinary, funded JUMP or JUMPI. A bad *taken*
    operand raises the source fault. Zero-condition fallthrough does not inspect
    the target. Unhandled source effects (including other faults) use Step. -/
def transfer (cases : List Nat) (s : State) : Option { t : State // Step s t } := do
  match hr : s.halt with
  | .Running =>
    let ⟨hn⟩ ← checked (Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig
      s.fork s.executionEnv.codeAddr = false)
    if hj : s.decodedOp = some .JUMP then
      let ⟨hg⟩ ← checked (Gas.baseCost s.fork .JUMP ≤ s.gasAvailable)
      let ⟨hc⟩ ← checked (s.stack.length + Operation.pushArity .JUMP ≤ 1024 + Operation.popArity .JUMP)
      match hs : s.stack with
      | dest :: rest =>
        if hv : Decode.isValidJumpDest s.executionEnv.code (select cases dest.toNat).pc then
          return ⟨_, .running hr hn (.jump s dest rest hj hg hs (by simpa using hv) hc)⟩
        else
          return ⟨_, .running hr hn (.jumpBadDest s dest rest hj hc hg hs (by simpa using hv))⟩
      | [] => none
    else
      let ⟨hj⟩ ← checked (s.decodedOp = some .JUMPI)
      let ⟨hg⟩ ← checked (Gas.baseCost s.fork .JUMPI ≤ s.gasAvailable)
      let ⟨hc⟩ ← checked (s.stack.length + Operation.pushArity .JUMPI ≤ 1024 + Operation.popArity .JUMPI)
      match hs : s.stack with
      | dest :: cond :: rest =>
        if hz : cond.toNat = 0 then
          return ⟨_, .running hr hn (.jumpi_notTaken s dest cond rest hj hg hs
            (by simp [UInt256.isTrue, hz]) hc)⟩
        else if hv : Decode.isValidJumpDest s.executionEnv.code (select cases dest.toNat).pc then
          return ⟨_, .running hr hn (.jumpi_taken s dest cond rest hj hg hs hz
            (by simpa using hv) hc)⟩
        else
          return ⟨_, .running hr hn (.jumpiBadDest s dest cond rest hj hc hg hs hz
            (by simpa using hv))⟩
      | _ => none
  | _ => none

/-- The DSL's small step. A recovered jump chooses its own checked successor;
    residual instructions inherit all source-machine behavior. -/
def DslStep (hints : State → List Nat) (s t : State) : Prop :=
  match transfer (hints s) s with
  | some checked => t = checked.val
  | none => Step s t

theorem covers (hints : State → List Nat) {s t : State} (h : Step s t) : DslStep hints s t := by
  unfold DslStep
  split
  · rename_i checked _
    exact step_deterministic h checked.property
  · exact h

end Decompiler.Control
