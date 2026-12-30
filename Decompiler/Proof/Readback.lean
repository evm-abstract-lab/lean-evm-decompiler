import Decompiler.IR.Run

namespace Decompiler.Proof

open EvmSemantics EVM IR

def mapPlan {α β : Type} (f : α → β) (p : Plan α) : Plan β :=
  ⟨p.inputs.map f,p.remaining.map f,p.parallel.map (List.map f)⟩

set_option linter.unusedSimpArgs false in
theorem specialize_map {α β : Type} (i : Instruction) (f : α → β) (names : List α) :
    i.specialize (names.map f) = mapPlan f (i.specialize names) := by
  obtain ⟨op,fee,n,k,span⟩ := i
  cases op <;> try simp [Instruction.specialize,mapPlan]
  case checkpoint wire =>
    cases wire <;> simp [Instruction.specialize,mapPlan,Values.exchange_map,List.getElem?_map,
      Option.map_map,Function.comp_def]

def observeUpdate (s : State) (next : UInt256) (p : Plan UInt256) : Update → State
  | .advance world value =>
    {s with
      toSharedState := world, pc := next, stack := match value with | some v => v :: p.remaining | none => p.remaining}
  | .parallel world => {s with toSharedState := world, pc := next, stack := p.parallel.getD []}
  | .enter world pc => {s with toSharedState := world, pc, stack := p.remaining}
  | .halt world kind keep => {s with toSharedState := world,halt := kind,stack := if keep then s.stack else p.remaining}
  | .invoke world req => req.launch {s with toSharedState := world} p.remaining

def checkpoint (image : Code) (s : State) (i : Instruction) : State :=
  let p := i.specialize s.stack
  match i.eval image.targets s.pc s.toSharedState s.stack.length p.inputs with
  | .error e => {s with halt := .Exception e}
  | .ok update => observeUpdate s (s.pc + UInt256.ofNat i.span) p update

private theorem follow_eq (r : Runtime) (pc : UInt256) (v : Values) (endBlock : Bool) :
    (r.follow pc v endBlock).observe = {r.observe with pc,stack := v.observe} := by
  by_cases test : endBlock || r.body.image.targets.accepts pc.toNat <;>
    simp [Runtime.follow,Runtime.observe,test]

private theorem invoke_eq (r : Runtime) (v : Values) (w : World) (q : CallRequest) :
    (r.invoke v w q).observe = q.launch {r.observe with toSharedState := w} v.observe := by
  cases q <;> rfl

private theorem commit_eq (r : Runtime) (pc : UInt256) (p : Plan (Fin r.values.definitions.size)) (u : Update) :
    (r.commit pc p u).observe = observeUpdate r.observe pc (mapPlan (r.values.definitions[·]) p) u := by
  cases u with
  | advance _ v =>
    cases v <;> simp only [Runtime.commit, follow_eq, observeUpdate, mapPlan]
    all_goals simp [Runtime.observe, Values.read]
  | parallel =>
    cases h : p.parallel <;> simp only [Runtime.commit, follow_eq, observeUpdate, mapPlan, h]
    all_goals simp [Runtime.observe,Values.read]
  | enter =>
    simp only [Runtime.commit, follow_eq, observeUpdate, mapPlan]
    simp [Runtime.observe, Values.read]
  | halt _ _ keep => cases keep <;> simp [Runtime.commit, observeUpdate, mapPlan, Runtime.observe,Values.read]
  | invoke => simp [Runtime.commit, observeUpdate, mapPlan, invoke_eq, Values.read]

theorem execute_observe (r : Runtime) (i : Instruction) :
    (r.execute i).observe = checkpoint r.body.image r.observe i := by
  unfold Runtime.execute checkpoint
  simp only [Selection.agrees]
  have plan := specialize_map i (r.values.definitions[·]) r.values.names
  have arity : r.observe.stack.length = r.values.names.length := by
    simp [Runtime.observe, Values.observe, Values.read]
  change i.specialize r.observe.stack = _ at plan
  rw [plan, arity]
  let ports := i.specialize r.values.names
  let result := i.eval r.body.image.targets r.pc r.world r.values.names.length (r.values.read ports.inputs)
  change (match result with
    | .error e => {r with halt := .Exception e}
    | .ok u => ({r with scheduled := (r.body.select r.pc i r.values.names r.scheduled).rest} : Runtime).commit (r.pc + UInt256.ofNat i.span) ports u).observe =
    match result with
    | .error e => {r.observe with halt := .Exception e}
    | .ok u => observeUpdate r.observe (r.pc + UInt256.ofNat i.span) (mapPlan (r.values.definitions[·]) ports) u
  cases result with
  | error => rfl
  | ok u => exact commit_eq {r with scheduled := (r.body.select r.pc i r.values.names r.scheduled).rest} _ ports u

private theorem restore_eq (r : Runtime) (p : ReturnPoint) (outer : List ReturnPoint) (flag : UInt256)
    (out : ByteArray) (refund : Nat) (accounts : AccountMap) (sub : Substate) :
    (r.restore p outer flag out refund accounts sub).observe =
      r.observe.resumeWith p.observe (outer.map ReturnPoint.observe) flag out refund accounts sub := by
  unfold Runtime.restore Runtime.restoreBytes
  rw [follow_eq]
  simp only [State.resumeWith, Runtime.observe, ReturnPoint.observe, Values.observe_bind]
  rfl

theorem resume_eq (r : Runtime) (p : ReturnPoint) (outer : List ReturnPoint) :
    (r.resume p outer).observe = r.observe.resumeByHalt p.observe (outer.map ReturnPoint.observe) := by
  have world : r.observe.toSharedState = r.world := rfl
  cases mode : p.createAddress <;> cases halt : r.halt <;>
    simp only [Runtime.resume,Runtime.resumeWith, halt, mode, Id.run, pure, State.resumeByHalt, State.resumeSuccess,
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

end Decompiler.Proof
