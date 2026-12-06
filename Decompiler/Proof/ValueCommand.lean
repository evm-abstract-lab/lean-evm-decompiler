import Decompiler.IR.ValueCommand

namespace Decompiler.Proof.ValueCommand
open EvmSemantics EVM IR Flow

private theorem maskRight (a : AccountAddress) : UInt256.land a.toUInt256 addressMask = a.toUInt256 := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change ((a.val % UInt256.size) &&& ((2^160-1) % UInt256.size)) % UInt256.size = a.val % UInt256.size
  have small : a.val < 2^160 := a.isLt
  have bound : a.val < UInt256.size := by unfold UInt256.size; omega
  rw [Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (show 2^160-1 < UInt256.size by decide),
    Nat.and_two_pow_sub_one_of_lt_two_pow small,Nat.mod_eq_of_lt bound]

private theorem maskLeft (a : AccountAddress) : UInt256.land addressMask a.toUInt256 = a.toUInt256 := by
  calc
    _ = UInt256.land a.toUInt256 addressMask := by
      apply congrArg UInt256.mk
      apply Fin.ext
      change (addressMask.toNat &&& a.toUInt256.toNat) % UInt256.size =
        (a.toUInt256.toNat &&& addressMask.toNat) % UInt256.size
      rw [Nat.and_comm]
    _ = _ := maskRight a

theorem folded {f : Scalar} {xs : List BoundWord} {x} (h : Word.fold f xs = some x) (fork : Fork) (gas : Nat) :
    f.eval (xs.map Word.raw) fork gas = .ok (x.raw,gas) := by
  unfold Word.fold at h
  split at h <;> first | contradiction | (obtain rfl := Option.some.inj h; rfl) | skip
  all_goals split at h <;> try contradiction
  all_goals obtain rfl := Option.some.inj h
  all_goals subst_vars
  all_goals simp [Scalar.eval,Binary.apply,Word.raw,maskLeft,maskRight]

private theorem decorate_paid (op : LocalOp) (pc : UInt256) (env : ExecutionEnv) (s : Meter)
    (arity needed : Nat) (args : List BoundWord) {meter c}
    (h : op.paid pc env s arity needed (args.map Word.raw) = .ok (meter,c)) :
    (localEvent op env.caller args c).erase = c := by
  cases op <;> try rfl
  case literal v => cases h; rfl
  case caller => cases h; rfl
  case callvalue => cases h; rfl
  case scalar f =>
    unfold LocalOp.paid at h
    cases v : f.eval (args.map Word.raw) env.fork s.gas with
    | error => simp [v,Bind.bind,Except.bind] at h
    | ok pair =>
      obtain ⟨w,g⟩ := pair
      simp [v,Bind.bind,Except.bind] at h
      obtain ⟨rfl,rfl⟩ := h
      simp only [localEvent,Event.erase]
      cases eq : Word.fold f args with
      | none => rfl
      | some x => have agree := (folded eq env.fork s.gas).symm.trans v
                  cases agree; rfl
  case calldataLoad =>
    cases args with
    | nil => contradiction
    | cons p rest => cases h; cases p <;> rfl
  case load =>
    cases args with
    | nil => contradiction
    | cons p rest =>
      simp [LocalOp.paid,Bind.bind,Except.bind] at h
      cases eq : s.touch p.raw 32 <;> simp [eq] at h
      obtain ⟨rfl,rfl⟩ := h; rfl
  case store =>
    rcases args with _ | ⟨p,_ | ⟨v,rest⟩⟩ <;> try contradiction
    simp [LocalOp.paid,Bind.bind,Except.bind] at h
    cases eq : s.touch p.raw 32 <;> simp [eq] at h
    obtain ⟨rfl,rfl⟩ := h; rfl
  case hash =>
    rcases args with _ | ⟨p,_ | ⟨n,rest⟩⟩ <;> try contradiction
    cases e : s.touch p.raw n.raw with
    | error => simp [LocalOp.paid,e,Bind.bind,Except.bind] at h
    | ok expanded =>
      cases g : expanded.charge (Gas.keccakWordCost n.raw) <;> simp [LocalOp.paid,e,g,Bind.bind,Except.bind] at h
      obtain ⟨rfl,rfl⟩ := h; rfl

theorem local_eq (op : LocalOp) (i : Instruction) (labels : Targets) (pc : UInt256) (env : ExecutionEnv)
    (s : Meter) (arity : Nat) (args : List BoundWord) {meter c}
    (h : op.eval i labels pc env s arity (args.map Word.raw) = .ok (meter,c)) :
    (localEvent op env.caller args c).erase = c := by
  unfold LocalOp.eval at h
  split at h
  · rfl
  · split at h
    · contradiction
    · cases e : s.charge i.fee with
      | error => simp [e,Bind.bind,Except.bind] at h
      | ok paid => apply decorate_paid op pc env paid arity i.required args
                   simpa [e,Bind.bind,Except.bind] using h

private theorem buf_paid (op : BufferOp) (env : ExecutionEnv) (ret : ByteArray) (code : AccountAddress → ByteArray)
    (cold : AccountAddress → Nat) (s : Meter) (args : List BoundWord) {m c}
    (h : op.paid env ret code cold s (args.map Word.raw) = .ok (m,c)) :
    (bufferEvent op args c).erase = c := by
  cases op <;> try rfl
  case finish kind =>
    rcases args with _ | ⟨p,_ | ⟨n,rest⟩⟩ <;> try contradiction
    cases e : s.touch p.raw n.raw <;> simp [BufferOp.paid,e,Bind.bind,Except.bind] at h
    obtain ⟨rfl,rfl⟩ := h; rfl
  case log count =>
    cases perm : env.permitStateMutation <;> simp [BufferOp.paid,perm,Bind.bind,Except.bind] at h
    rcases args with _ | ⟨p,_ | ⟨n,rest⟩⟩ <;> try contradiction
    cases e : s.touch p.raw n.raw with
    | error => simp [e] at h
    | ok expanded =>
      cases g : expanded.charge (Gas.logDataCost n.raw) <;> simp [e,g] at h
      split at h <;> try contradiction
      cases h; rfl

theorem buffer_eq (op : BufferOp) (i : Instruction) (env : ExecutionEnv) (ret : ByteArray)
    (code : AccountAddress → ByteArray) (cold : AccountAddress → Nat) (s : Meter) (arity : Nat)
    (args : List BoundWord) {m c}
    (h : op.eval i env ret code cold s arity (args.map Word.raw) = .ok (m,c)) :
    (bufferEvent op args c).erase = c := by
  unfold BufferOp.eval at h
  split at h
  · contradiction
  · cases e : s.charge i.fee with
    | error => simp [e,Bind.bind,Except.bind] at h
    | ok paid => apply buf_paid op env ret code cold paid args
                 simpa [e,Bind.bind,Except.bind] using h

end Decompiler.Proof.ValueCommand
