import Decompiler.Proof.Readback
import Decompiler.IR.Optimized.Run

namespace Decompiler.Proof.Optimized

open EvmSemantics EVM IR

private theorem follow_eq (r : IR.Optimized.Runtime) (pc : UInt256) (v : IR.Optimized.Values) (endBlock : Bool) :
    (r.follow pc v endBlock).observe = {r.observe with pc,stack := v.observe} := by
  by_cases test : endBlock || r.body.image.targets.accepts pc.toNat <;>
    simp [IR.Optimized.Runtime.follow,IR.Optimized.Runtime.observe,test]

private theorem invoke_eq (r : IR.Optimized.Runtime) (v : IR.Optimized.Values) (w : World) (q : CallRequest) :
    (r.invoke v w q).observe = q.launch {r.observe with toSharedState := w} v.observe := by
  cases q <;> rfl

private theorem commit_eq (r : IR.Optimized.Runtime) (pc : UInt256) (p : Plan (IR.Optimized.ValueId r.values.definitions.size)) (u : Update) :
    (r.commit pc p u).observe = observeUpdate r.observe pc (mapPlan (r.values.word) p) u := by
  cases u with
  | advance _ v =>
    cases v <;> simp only [IR.Optimized.Runtime.commit, follow_eq, observeUpdate, mapPlan]
    all_goals simp [IR.Optimized.Runtime.observe, IR.Optimized.Values.read]
  | parallel =>
    cases h : p.parallel <;> simp only [IR.Optimized.Runtime.commit, follow_eq, observeUpdate, mapPlan, h]
    all_goals simp [IR.Optimized.Runtime.observe,IR.Optimized.Values.read]
  | enter =>
    simp only [IR.Optimized.Runtime.commit, follow_eq, observeUpdate, mapPlan]
    simp [IR.Optimized.Runtime.observe, IR.Optimized.Values.read]
  | halt _ _ keep => cases keep <;> simp [IR.Optimized.Runtime.commit, observeUpdate, mapPlan, IR.Optimized.Runtime.observe,IR.Optimized.Values.read]
  | invoke => simp [IR.Optimized.Runtime.commit, observeUpdate, mapPlan, invoke_eq, IR.Optimized.Values.read]

theorem execute_observe (r : IR.Optimized.Runtime) (i : Instruction) :
    (r.execute i).observe = checkpoint r.body.image r.observe i := by
  unfold IR.Optimized.Runtime.execute checkpoint
  simp only [IR.Optimized.Selection.agrees]
  have plan := specialize_map i (r.values.word) r.values.names
  have arity : r.observe.stack.length = r.values.names.length := by
    simp [IR.Optimized.Runtime.observe, IR.Optimized.Values.observe, IR.Optimized.Values.read]
  change i.specialize r.observe.stack = _ at plan
  rw [plan, arity]
  let ports := i.specialize r.values.names
  let result := i.eval r.body.image.targets r.pc r.world r.values.names.length (r.values.read ports.inputs)
  change (match result with
    | .error e => {r with halt := .Exception e}
    | .ok u => ({r with scheduled := (IR.Optimized.select r.body r.flow r.pc i r.values.names r.scheduled).rest} : IR.Optimized.Runtime).commit (r.pc + UInt256.ofNat i.span) ports u).observe =
    match result with
    | .error e => {r.observe with halt := .Exception e}
    | .ok u => observeUpdate r.observe (r.pc + UInt256.ofNat i.span) (mapPlan (r.values.word) ports) u
  cases result with
  | error => rfl
  | ok u => exact commit_eq {r with scheduled := (IR.Optimized.select r.body r.flow r.pc i r.values.names r.scheduled).rest} _ ports u

private theorem restore_eq (r : IR.Optimized.Runtime) (p : IR.Optimized.ReturnPoint) (outer : List IR.Optimized.ReturnPoint) (flag : UInt256)
    (out : ByteArray) (refund : Nat) (accounts : AccountMap) (sub : Substate) :
    (r.restore p outer flag out refund accounts sub).observe =
      r.observe.resumeWith p.observe (outer.map IR.Optimized.ReturnPoint.observe) flag out refund accounts sub := by
  unfold IR.Optimized.Runtime.restore IR.Optimized.Runtime.restoreBytes
  rw [follow_eq]
  simp only [State.resumeWith, IR.Optimized.Runtime.observe, IR.Optimized.ReturnPoint.observe, IR.Optimized.Values.observe_bind]
  rfl

theorem resume_eq (r : IR.Optimized.Runtime) (p : IR.Optimized.ReturnPoint) (outer : List IR.Optimized.ReturnPoint) :
    (r.resume p outer).observe = r.observe.resumeByHalt p.observe (outer.map IR.Optimized.ReturnPoint.observe) := by
  have world : r.observe.toSharedState = r.world := rfl
  cases mode : p.createAddress <;> cases halt : r.halt <;>
    simp only [IR.Optimized.Runtime.resume,IR.Optimized.Runtime.resumeWith, halt, mode, Id.run, pure, State.resumeByHalt, State.resumeSuccess,
      State.resumeRevert, State.resumeException, State.resumeCreateRevert, State.resumeCreateException,
      State.resumeCreateSuccess, restore_eq, show p.observe.createAddr = p.createAddress from rfl,
      show r.observe.halt = r.halt from rfl, world] <;> try rfl
  all_goals
    by_cases deposit : State.codeDepositPerByte*r.world.hReturn.size ≤ r.world.gasAvailable ∧
      ¬r.world.hReturn.size > State.maxCodeSize ∧ ¬State.isReservedCodePrefix r.world.executionEnv.fork r.world.hReturn
    · simp only [ite_eq_left deposit, restore_eq]
    · by_cases frontier : r.world.executionEnv.fork < .Homestead ∧ ¬r.world.hReturn.size > State.maxCodeSize ∧
          ¬State.isReservedCodePrefix r.world.executionEnv.fork r.world.hReturn
      · simp only [ite_eq_right deposit, ite_eq_left frontier, restore_eq]
      · simp only [ite_eq_right deposit, ite_eq_right frontier, restore_eq]
        rfl

end Decompiler.Proof.Optimized
