import Decompiler.IR.Activation

namespace Decompiler.Proof.Buffer
open EvmSemantics EVM Decompiler.IR

private theorem charge (w : World) (s : Meter) (fee : Nat) :
    (s.install w w.memory).charge fee = (s.charge fee).map fun x => x.install w w.memory := by
  by_cases h : fee ≤ s.gas <;> simp [World.charge,Meter.charge,Meter.install,h,Except.map]

private theorem touch (w : World) (s : Meter) (p n : UInt256) :
    (s.install w w.memory).touch p n = (s.touch p n).map fun x => x.install w w.memory := by
  by_cases h : MachineState.memCost (MachineState.activeWordsAfter s.words.toNat p.toNat n.toNat) -
    MachineState.memCost s.words.toNat ≤ s.gas <;>
    simp [World.touch,World.expandTo,World.charge,Meter.touch,Meter.charge,Meter.install,h,Except.map] <;> rfl

private theorem touchBoth (w : World) (s : Meter) (d p n : UInt256) :
    (s.install w w.memory).touchTwo d n p n = (s.touchBoth d p n).map fun x => x.install w w.memory := by
  by_cases h : MachineState.memCost (MachineState.activeWordsAfter
    (MachineState.activeWordsAfter s.words.toNat d.toNat n.toNat) p.toNat n.toNat) -
    MachineState.memCost s.words.toNat ≤ s.gas <;>
    simp [World.touchTwo,World.expandTo,World.charge,Meter.touchBoth,Meter.charge,Meter.install,h,Except.map] <;> rfl

private theorem input_eq (w : World) (s : Meter) (dst src n : UInt256) (data : ByteArray) :
    Update.effect (readBuffer (s.install w w.memory) src dst n data) =
      (BufferOp.copyInput s dst src n data).map (fun x => x.2.eager x.1 w) := by
  unfold readBuffer BufferOp.copyInput
  rw [touch]
  cases h : s.touch dst n with
  | error => rfl
  | ok expanded =>
    simp only [Except.map,Bind.bind,Except.bind]
    rw [charge]
    cases expanded.charge (Gas.copyWordCost n) <;> rfl

private theorem paid_eq (i : Instruction) (op : BufferOp) (h : BufferOp.ofAction i.action = some op)
    (pc : UInt256) (w : World) (s : Meter) (n : Nat) (args : List UInt256) :
    i.paid pc w (s.install w w.memory) n args =
      (op.paid w.executionEnv w.returnData (fun a => (w.accountMap a).code)
        (Gas.accountColdSurcharge w.carrier) s args).map (fun x => x.2.eager x.1 w) := by
  obtain ⟨act,fee,need,push,span⟩ := i
  cases act <;> try cases h
  all_goals try cases ‹Operation.EnvOps› <;> try cases h
  all_goals try cases ‹Operation.SystemOps› <;> try cases h
  all_goals try cases ‹StateOp› <;> try cases h
  all_goals try rfl
  case log.refl count =>
    by_cases perm : w.executionEnv.permitStateMutation = true
    · cases args with
      | nil => simp [Instruction.paid,Update.effect,emitLog,BufferOp.paid,perm,Meter.install] <;> rfl
      | cons p tail => cases tail with
        | nil => simp [Instruction.paid,Update.effect,emitLog,BufferOp.paid,perm,Meter.install] <;> rfl
        | cons len fields =>
          simp only [Instruction.paid,Update.effect,emitLog,BufferOp.paid,
            show (s.install w w.memory).executionEnv = w.executionEnv from rfl,perm,Bool.not_true,
            Bool.false_eq_true,not_true_eq_false, ↓reduceIte,bind_pure_comp, touch]
          cases exp : s.touch p len with
          | error => rfl
          | ok expanded =>
            simp only [Except.map,Bind.bind,Except.bind]
            rw [charge]
            cases expanded.charge (Gas.logDataCost len) <;> try rfl
            by_cases enough : count ≤ fields.length <;> simp [enough] <;> rfl
    · have no : w.executionEnv.permitStateMutation = false := Bool.eq_false_iff.mpr perm
      simp [Instruction.paid,Update.effect,emitLog,BufferOp.paid,no,Meter.install] <;> rfl
  all_goals cases args <;> try rfl
  all_goals rename_i p tail
  all_goals cases tail <;> try rfl
  all_goals rename_i v rest
  case state.memoryByte.refl.cons.cons =>
    simp only [Instruction.paid,Update.effect,memoryStorage,StateOp.operation,BufferOp.paid,touch]
    cases s.touch p 1 <;> rfl
  case system.RETURN.refl.cons.cons =>
    simp only [Instruction.paid,Update.systemResult,system,systemReading,BufferOp.paid,touch]
    cases s.touch p v <;> rfl
  case system.REVERT.refl.cons.cons =>
    simp only [Instruction.paid,Update.systemResult,system,systemReading,BufferOp.paid,touch]
    cases s.touch p v <;> rfl
  all_goals cases rest <;> try rfl
  all_goals rename_i len args
  case state.memoryCopy.refl.cons.cons.cons =>
    simp only [Instruction.paid,Update.effect,memoryStorage,StateOp.operation,BufferOp.paid,touchBoth]
    cases s.touchBoth p v len with
    | error => rfl
    | ok expanded =>
      simp only [Except.map,Bind.bind,Except.bind]
      rw [charge]
      cases expanded.charge (Gas.copyWordCost len) <;> rfl
  case environment.EXTCODECOPY.refl.cons.cons.cons =>
    cases args with
    | nil => rfl
    | cons count rest =>
      simp only [Instruction.paid,Update.effect,environment,BufferOp.paid,touch]
      cases s.touch v count with
      | error => rfl
      | ok expanded =>
        simp only [Except.map,Bind.bind,Except.bind]
        rw [charge]
        cases expanded.charge (Gas.copyWordCost count + Gas.accountColdSurcharge w.carrier (AccountAddress.ofUInt256 p)) <;> rfl
  case environment.RETURNDATACOPY.refl.cons.cons.cons =>
    by_cases bad : v.toNat+len.toNat > w.returnData.size
    · simp [Instruction.paid,environment,BufferOp.paid,bad,Update.effect] <;> rfl
    · simpa [Instruction.paid,environment,BufferOp.paid,bad] using input_eq w s p v len w.returnData
  all_goals exact input_eq ..

theorem eval_eq (i : Instruction) (op : BufferOp) (h : BufferOp.ofAction i.action = some op)
    (labels : Targets) (pc : UInt256) (w : World) (arity : Nat) (args : List UInt256) :
    i.eval labels pc w arity args =
      (op.eval i w.executionEnv w.returnData (fun a => (w.accountMap a).code)
        (Gas.accountColdSurcharge w.carrier) (.ofWorld w) arity args).map (fun x => x.2.eager x.1 w) := by
  have ordinary : i.eval labels pc w arity args = i.localEval pc w arity args := by
    obtain ⟨a,fee,need,push,span⟩ := i
    cases a <;> first | rfl | cases h
  rw [ordinary]
  by_cases over : arity+i.produced > 1024+i.required
  · simp [Instruction.localEval,BufferOp.eval,over,Except.map] <;> rfl
  · by_cases fee : i.fee ≤ w.gasAvailable
    · simpa [Instruction.localEval,BufferOp.eval,Meter.charge,Meter.ofWorld,Meter.install,over,fee,
        Bind.bind,Except.bind] using paid_eq i op h pc w ⟨w.gasAvailable-i.fee,w.activeWords⟩ arity args
    · simp [Instruction.localEval,BufferOp.eval,Meter.charge,Meter.ofWorld,over,fee,Except.map] <;> rfl

end Decompiler.Proof.Buffer
