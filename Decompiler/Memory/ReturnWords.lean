import Decompiler.Memory.ObjectFrames
import Decompiler.Memory.ByteImageFacts

namespace Decompiler.MemoryObjects.ReturnWords

open EvmSemantics SSA MemoryBytes MemoryPresentation

/-- The physical CALL output starts at the cursor sampled by the ABI frame.
    Only the returned prefix replaces old memory. The cursor itself can lie
    inside this prefix. -/
structure Output where
  slot : UInt256
  capacity : UInt256
  deriving BEq, Inhabited

def Output.patch (o : Output) (data : ByteArray) : ErrorFrame.Patch :=
  ⟨0,data.extract 0 (min data.size o.capacity.toNat)⟩

def Output.cursor (o : Output) (start : UInt256) (data : ByteArray) : UInt256 :=
  let word := ErrorFrame.window start [o.patch data] o.slot.toNat 32 (fun i => (IR.be32 start)[i]?.getD 0)
  UInt256.ofNat (Data.Bytes.bytesToBigEndianNat word.toBytes)

private theorem add_zero (p : UInt256) : UInt256.add p 0 = p := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (p.toNat+0)%UInt256.size = p.toNat
  have small : p.toNat < UInt256.size := p.val.isLt
  rw [Nat.add_zero,Nat.mod_eq_of_lt small]

private theorem returned (o : Output) (p : UInt256) (m out : ByteArray) :
    ErrorFrame.applyWrites p m [o.patch out] = EVM.State.writeReturn m out p.toNat o.capacity.toNat := by
  simp only [ErrorFrame.applyWrites,Output.patch,EVM.State.writeReturn]
  change MachineState.writeBytes m _ (UInt256.add p (UInt256.ofNat 0)).toNat = _
  have zero : UInt256.add p (UInt256.ofNat 0) = p := add_zero _
  rw [zero]
  split
  · rename_i h
    simp [MachineState.writeBytes,h]
  · rfl

theorem Output.cursor_source (o : Output) (m out : ByteArray) (start : UInt256)
    (sample : MachineState.readWord m o.slot.toNat = start) :
    o.cursor start out = MachineState.readWord (EVM.State.writeReturn m out start.toNat o.capacity.toNat) o.slot.toNat := by
  have h := ErrorFrame.window_bytes start [o.patch out] o.slot.toNat 32 m
    (fun i => (IR.be32 start)[i]?.getD 0) (by
      intro i hi
      rw [←sample,ByteObservedWord.be32_readWord]
      exact Proof.Memory.read_byte _ _ _ _ hi)
  dsimp only [Output.cursor]
  rw [h, returned]
  rfl

/-- Every original byte still has a value if the source cursor was overlaid
    or a child returned fewer bytes than requested. -/
def Output.word (o : Output) (pre : Sequence) (start : UInt256) (out : ByteArray) (offset : UInt256) : UInt256 :=
  let image := put pre start.toNat (.ofBytes (o.patch out).bytes)
  PackedHash.wordAt image (UInt256.add (o.cursor start out) offset).toNat

theorem Output.word_source (o : Output) {pre : Sequence} {m : ByteArray}
    (ok : PackedHash.Matches pre m) (start : UInt256) (out : ByteArray) (offset : UInt256)
    (sample : MachineState.readWord m o.slot.toNat = start) :
    let final := EVM.State.writeReturn m out start.toNat o.capacity.toNat
    o.word pre start out offset = MachineState.readWord final (UInt256.add (MachineState.readWord final o.slot.toNat) offset).toNat := by
  have h := put_matches ok (PackedHash.ofBytes_matches (o.patch out).bytes) start.toNat
  have physical := returned o start m out
  change MachineState.writeBytes m _ (UInt256.add start 0).toNat = _ at physical
  rw [add_zero] at physical
  unfold Output.word
  rw [o.cursor_source m out start sample,←physical]
  exact PackedHash.read_matches h _

/-- The ordinary arm needs only returned bytes. Compute the address from
    the actual post-CALL cursor first; even a cursor overwritten by the
    reply can happen to select a fully covered word. -/
def Output.decode (o : Output) (pre : Sequence) (start : UInt256) (out : ByteArray) (offset : UInt256) :=
  let at_ := (UInt256.add (o.cursor start out) offset).toNat
  if start.toNat ≤ at_ && at_+32 ≤ start.toNat + min out.size o.capacity.toNat then
    MachineState.readWord out (at_-start.toNat)
  else o.word pre start out offset

theorem covered_word (m out : ByteArray) (start cap at_ : Nat)
    (lo : start ≤ at_) (hi : at_+32 ≤ start+min out.size cap) :
    MachineState.readWord out (at_-start) = MachineState.readWord (EVM.State.writeReturn m out start cap) at_ := by
  unfold MachineState.readWord
  apply congrArg UInt256.ofNat
  apply congrArg Data.Bytes.bytesToBigEndianNat
  apply Proof.Memory.bytes_ext (by simp)
  intro i hi'
  have i32 : i < 32 := by simpa using hi'
  have hit : at_+i-start < min out.size cap := by omega
  rw [Proof.Memory.read_byte _ _ _ _ i32,Proof.Memory.read_byte _ _ _ _ i32,
    ← Sequence.imageWrite_writeReturn (Sequence.ofBytes m) m out (Sequence.ofBytes_at m) start cap (at_+i),
    Sequence.imageWrite_contiguous]
  have within : start ≤ at_+i ∧ at_+i-start < ((Sequence.ofBytes out).slice 0 (min out.size cap)).size := ⟨by omega,hit⟩
  rw [ite_eq_left within,Sequence.slice_at hit,Sequence.ofBytes_at,Nat.zero_add,show at_-start+i = at_+i-start by omega]

theorem Output.decode_source (o : Output) {pre : Sequence} {m : ByteArray}
    (ok : PackedHash.Matches pre m) (start : UInt256) (out : ByteArray) (offset : UInt256)
    (sample : MachineState.readWord m o.slot.toNat = start) :
    let final := EVM.State.writeReturn m out start.toNat o.capacity.toNat
    o.decode pre start out offset = MachineState.readWord final (UInt256.add (MachineState.readWord final o.slot.toNat) offset).toNat := by
  dsimp only [decode]
  split
  · rename_i yes
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨lo,hi⟩ := yes
    rw [←o.cursor_source m out start sample]
    exact covered_word _ _ _ _ _ lo hi
  · exact o.word_source ok start out offset sample

inductive Read where
  | cursor | word (offset : UInt256)
  deriving BEq, Inhabited

structure Use where
  call : Nat
  output : Output
  access : Read
  deriving Inhabited

abbrev Plan := Std.HashMap Nat Use

/-- Shared static calls can accept several ABI construction sites. The
    cursor ABI and output-capacity equation must agree on every arm. -/
def producers (frames : FramePlan) : Std.HashMap Nat Output := Id.run do
  let mut results : Std.HashMap Nat (Option Output) := {}
  for (_,f) in frames.frames.toList do
    let item := f.outputCapacity.map fun cap => (⟨f.slot,cap⟩ : Output)
    if let some old := results[f.consumer]? then
      if old != item then results := results.insert f.consumer none
    else results := results.insert f.consumer item
  return results.fold (init := {}) fun table pc item =>
    if let some out := item then table.insert pc out else table

def analyze (img : Graph.Image) (pred : Std.HashMap Nat (Option Nat)) (frames : FramePlan)
    (captured : Nat → Bool) (wanted : Std.HashSet Nat) : Plan := Id.run do
  let calls := producers frames
  let mut result := {}
  for b in img.blocks do
    if !b.lines.any (fun l => wanted.contains l.pc) then continue
    let rows := corridorRows (corridor img pred b)
    let some call := rows.findSomeRev? (fun row =>
      if calls.contains row.pc && captured row.pc then some row else none) | continue
    let out := calls[call.pc]!
    let syms := symbols rows
    let mut active := false
    let mut ptrs : Std.HashSet Ref := {}
    for row in rows do
      let op := row.instruction.opcode
      if row.pc == call.pc then active := true; continue
      if !active then continue
      if mayWrite op then break
      if op != 0x51 then continue
      let some addr := row.inputs[0]? | continue
      let form := lookup syms addr
      let kind := if form.literal == some out.slot then some Read.cursor else do
        let [.value old] := form.terms | none
        guard (ptrs.contains old)
        return Read.word form.k
      if kind == some .cursor then ptrs := ptrs.insert (.word row.pc)
      if let some use := kind then
        if b.pc ≤ row.pc && wanted.contains row.pc then
          result := result.insert row.pc ⟨call.pc,out,use⟩
  return result

end Decompiler.MemoryObjects.ReturnWords
