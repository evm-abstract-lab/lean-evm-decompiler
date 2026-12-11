import Decompiler.Proof.ValueStack

namespace Decompiler.Proof.CallMemory
open EvmSemantics EVM IR Flow

private theorem charged {w u : World} {fee : Nat} (h : w.charge fee = .ok u) : u.memory = w.memory := by
  unfold World.charge at h
  split at h <;> cases h
  rfl

private theorem touched {w u : World} {a n b m : UInt256} (h : w.touchTwo a n b m = .ok u) :
    u.memory = w.memory := by
  unfold World.touchTwo World.expandTo at h
  simp only [Bind.bind,Except.bind] at h
  split at h <;> try contradiction
  rename_i paid pay
  cases h
  change paid.memory = w.memory
  exact charged pay

private theorem bind_call {kind : CallKind} {before paid : World} {gas to value a n b m : UInt256}
    {read : Nat → Nat → ByteArray} {w v} (h : invokeCall kind before paid gas to value a n b m read = .ok (.bind w v)) :
    w.memory = paid.memory := by
  unfold invokeCall at h
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  repeat' split at h <;> try contradiction
  all_goals cases h
  all_goals
    have expanded := touched (show paid.touchTwo a n b m = .ok _ from by assumption)
    dsimp only
    refine Eq.trans ?_ expanded
    apply charged
    assumption

/-- A call that returns its flag without opening a child changes no caller
    bytes. Gas and the active-word count still change in the native command. -/
theorem immediate (i : Instruction) (op : Operation.SystemOps) (before : World) (arity : Nat)
    (args : List UInt256) (read : Nat → Nat → ByteArray) {w result}
    (call : (callInputIndex op).isSome)
    (run : i.message op before arity args read = .ok (.advance w result)) : w.memory = before.memory := by
  unfold Instruction.message at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  unfold Update.systemResult at run
  simp only [Bind.bind,Except.bind] at run
  split at run <;> try contradiction
  rename_i res sys
  cases res <;> cases run
  unfold systemReading at sys
  split at sys <;> first | (have eq := bind_call sys; exact eq) | contradiction | (subst_vars; contradiction)

private theorem bind_call_returnData {kind : CallKind} {before paid : World}
    {gas to value a n b m : UInt256} {read : Nat → Nat → ByteArray} {w v}
    (run : invokeCall kind before paid gas to value a n b m read = .ok (.bind w v)) :
    w.returnData = ByteArray.empty := by
  unfold invokeCall at run
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at run
  repeat' split at run <;> try contradiction
  all_goals cases run <;> rfl

/-- Depth/balance failure still completes a call and binds an empty full
    returndata snapshot. It never reuses the previous call's buffer. A caller
    exception is excluded by the actual successful `.advance` premise. -/
theorem immediate_returnData (i : Instruction) (op : Operation.SystemOps)
    (before : World) (arity : Nat) (args : List UInt256)
    (read : Nat → Nat → ByteArray) {w result}
    (call : (callInputIndex op).isSome)
    (run : i.message op before arity args read = .ok (.advance w result)) :
    w.returnData = ByteArray.empty := by
  unfold Instruction.message at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  unfold Update.systemResult at run
  simp only [Bind.bind,Except.bind] at run
  split at run <;> try contradiction
  rename_i res sys
  cases res <;> cases run
  unfold systemReading at sys
  split at sys <;> first | exact bind_call_returnData sys | contradiction | (subst_vars; contradiction)

/-- Offset and capacity installed by a message request in the suspended caller. -/
def outputWindow : CallRequest → Option (Nat × Nat)
  | .call _ _ _ _ _ _ p n | .borrowed _ _ _ _ _ _ p n => some (p,n)
  | .create .. => none

private theorem opened_call {kind : CallKind} {before paid : World} {gas to value a n b m : UInt256}
    {read : Nat → Nat → ByteArray} {w req} (h : invokeCall kind before paid gas to value a n b m read =
      .ok (.invoke w req)) : outputWindow req = some (b.toNat,m.toNat) := by
  unfold invokeCall at h
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  repeat' split at h <;> try contradiction
  all_goals cases h <;> rfl

private theorem opened {i : Instruction} {op : Operation.SystemOps} {before : World} {arity k}
    {args : List UInt256} {read : Nat → Nat → ByteArray} {w req}
    (index : callInputIndex op = some k)
    (run : i.message op before arity args read = .ok (.invoke w req)) :
    outputWindow req = some ((args[k+2]?.getD 0).toNat,(args[k+3]?.getD 0).toNat) := by
  unfold Instruction.message at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  unfold Update.systemResult at run
  simp only [Bind.bind,Except.bind] at run
  split at run <;> try contradiction
  rename_i res sys
  cases res <;> cases run
  unfold systemReading at sys
  split at sys <;> first | (cases index; exact opened_call sys) | contradiction

private theorem coordinate (args : List BoundWord) (k v : Nat)
    (known : ((args.map Word.shape)[k]?.bind Word.number).map UInt256.toNat = some v) :
    v = ((args.map Word.raw)[k]?.getD 0).toNat := by
  simp only [List.getElem?_map] at *
  cases eq : args[k]? with
  | none => simp [eq] at known
  | some word => cases word <;> simp_all [Word.shape,Word.number,Word.raw]

/-- The output indices used by the abstract interpreter agree with the
    actual CALL-family request. For every possible return buffer, the original
    cells outside the published capacity have exactly their old bytes. -/
theorem returned {cs : Cells UInt256 AccountAddress} (m : MemoryRegisters) (ok : ValueCells.Holds cs m.bytes)
    {i : Instruction} {op : Operation.SystemOps} {before : World} {arity} (args : List BoundWord)
    {read : Nat → Nat → ByteArray} {w req windows dst cap} (bytes : ByteArray) (site : Nat)
    (info : CallWindows.ofArgs op (args.map Word.shape) = some windows)
    (run : i.message op before arity (args.map Word.raw) read = .ok (.invoke w req))
    (window : outputWindow req = some (dst,cap)) :
    ValueCells.Holds (cs.outside windows.output) (m.define dst (.view bytes 0 (min bytes.size cap)) site).bytes := by
  cases h : callInputIndex op with
  | none => simp [CallWindows.ofArgs,h] at info
  | some k =>
    obtain rfl := Option.some.inj (by simpa only [CallWindows.ofArgs,h,Option.map_some] using info)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (window.symm.trans (opened h run)))
    apply ValueCells.outside_return m ok
    · exact coordinate args (k+2)
    · intro n hn
      have eq := coordinate args (k+3) n hn
      rw [eq]; exact Nat.min_le_right ..

/-- Only an immediate return to the caller can reuse its active memory.
    A newly entered frame receives its own empty bank. -/
def immediateCells (r : Optimized.Runtime) (pc : UInt256) (ports : Plan (Optimized.ValueId r.values.definitions.size))
    (i : Instruction) (op : Operation.SystemOps) (arity : Nat) (args : List UInt256) (read : Nat → Nat → ByteArray)
    (cs : Cells UInt256 AccountAddress) (valid : ValueCells.Holds cs r.world.memory)
    (update : Update) (run : i.message op r.world arity args read = .ok update) :
    {xs : Cells UInt256 AccountAddress // ValueCells.Holds xs (r.commit pc ports update).world.memory} :=
  match update,run with
  | .advance w result,h =>
    if call : (callInputIndex op).isSome then ⟨cs,by
      change ValueCells.Holds cs w.memory
      rw [immediate i op r.world arity args read call h]
      exact valid⟩
    else ⟨[],ValueCells.empty _⟩
  | _,_ => ⟨[],ValueCells.empty _⟩

end Decompiler.Proof.CallMemory
