import Decompiler.High.ObservationLimits.Boundary
import EvmSemantics.EVM.StepComplete.Underflow

/-!
For CALL and SELFDESTRUCT on the empty initial stack the high-language
stack-underflow primitive can match the entire resulting state, including
base-fee priority and gas. Even in that case it loses the first event.
-/
namespace Decompiler.High.ObservationLimits
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Decompiler (Invocation)

def faultReason (base gas : Nat) : ExecutionException :=
  if base ≤ gas then .StackUnderflow else .OutOfGas

def Lost (s : State) (base : Nat) (e : Event) : Prop :=
  let t := {s with halt := .Exception (faultReason base s.gasAvailable)}
  let last := Event.exit t.halt t.gasAvailable t.hReturn (snapshot t)
  ¬ Explicit e ∧ reference.step s = some (t,[e,last]) ∧
    native "evm.stack_underflow" [.uint (.ofNat base)] s = some (t,[],[last])

theorem Lost.different_events {s t u : State} {fee : Nat} {e : Event}
    {source high : List Event} {values : List Scalar} (loss : Lost s fee e)
    (low : reference.step s = some (t,source))
    (prim : native "evm.stack_underflow" [.uint (.ofNat fee)] s = some (u,values,high)) :
    t = u ∧ source ≠ high := by
  obtain ⟨_,ref,higher⟩ := loss
  rw [ref] at low
  rw [higher] at prim
  cases low
  cases prim
  exact ⟨rfl,by simp⟩

private theorem fault_state {src : ByteArray} {inv : Invocation} {b : UInt8} {op : Operation}
    (ordinary : precompileActive (inv.start src) = false)
    (head : src[0]? = some b) (effect : RecordsOperand b op)
    (reach : (inv.start src).underflowReach op) :
    Decompiler.Osaka.next (inv.start src) = {(inv.start src) with
      halt := .Exception (faultReason (Gas.baseCost .Osaka op) inv.gas)} := by
  let s := inv.start src
  have cap : s.stack.length + op.pushArity ≤ 1024 + op.popArity := by
    change 0 + op.pushArity ≤ 1024 + op.popArity
    cases effect <;> decide
  have under : s.stack.length < op.popArity := by
    change 0 < op.popArity
    cases effect <;> decide
  have read := decoded_first inv head effect
  have evaluated : EVM.stepF s =
      {s with halt := .Exception (faultReason (Gas.baseCost .Osaka op) inv.gas)} := by
    unfold faultReason
    split
    · rename_i paid
      exact StepComplete.complete_stackUnderflow s op read cap paid reach under rfl ordinary
    · rename_i short
      obtain ⟨arg,decoded⟩ := State.decodedOp_some read
      exact stepF_eq_error (stepFE_baseOog rfl ordinary decoded cap (Nat.lt_of_not_ge short))
  change Decompiler.Osaka.next s = {s with halt := .Exception (faultReason (Gas.baseCost .Osaka op) inv.gas)}
  rw [Decompiler.Osaka.next,evaluated]
  unfold Decompiler.Osaka.padFinalPush
  cases h : s.executionEnv.code[s.pc.toNat]? <;> simp [h,State.isRunning]

private theorem contrast {src : ByteArray} {inv : Invocation} {b : UInt8} {op : Operation}
    {e : Event} (ordinary : precompileActive (inv.start src) = false)
    (head : src[0]? = some b) (effect : RecordsOperand b op)
    (reach : (inv.start src).underflowReach op)
    (extra : operationEvents op (inv.start src) {(inv.start src) with
      halt := .Exception (faultReason (Gas.baseCost .Osaka op) inv.gas)} = [e])
    (bad : ¬ Explicit e) :
    Lost (inv.start src) (Gas.baseCost .Osaka op) e := by
  have state := fault_state ordinary head effect reach
  refine ⟨bad,?_,?_⟩
  · have first := decoded_first inv head effect
    rw [reference]
    simp only [show (inv.start src).isDone = false from rfl, Bool.false_eq_true,
      ite_false,state,observe,show (inv.start src).isRunning = true from rfl,ite_true,ordinary,
      first,extra]
    rfl
  · cases effect <;> rfl

theorem destroy_lost {src : ByteArray} {inv : Invocation}
    (ordinary : precompileActive (inv.start src) = false)
    (head : src[0]? = some 0xff) :
    Lost (inv.start src) 5000
      (.destroy inv.environment.address none (inv.accounts inv.environment.address).balance
        (.Exception (faultReason 5000 inv.gas)) ⟨inv.accounts,inv.substate⟩) := by
  exact contrast ordinary head .destroy True.intro rfl (by intro h; contradiction)

theorem call_lost {src : ByteArray} {inv : Invocation}
    (ordinary : precompileActive (inv.start src) = false)
    (head : src[0]? = some 0xf1) :
    Lost (inv.start src) 100
      (.attempt ⟨.CALL,inv.environment.address,none,none,none,none,none,
        .fault (faultReason 100 inv.gas)⟩ ⟨inv.accounts,inv.substate⟩) := by
  exact contrast ordinary head .call True.intro rfl (by intro h; exact Bool.noConfusion h.1)

end Decompiler.High.ObservationLimits
