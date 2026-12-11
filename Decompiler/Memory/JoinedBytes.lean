import Decompiler.Memory.ObjectFrames

namespace Decompiler.MemoryObjects.JoinedBytes

open EvmSemantics SSA MemoryBytes MemoryPresentation

/-- A view borrows the predecessor's immutable byte version. Constructing
    it performs no EVM read. The other predecessor can supply a copied
    length-prefixed return object, even if the literal pointer aliases it. -/
structure Bytes where
  base : UInt256
  image : Sequence

def Bytes.wordAt (b : Bytes) (offset : UInt256) :=
  PackedHash.wordAt b.image (UInt256.add b.base offset).toNat

def select (allocated sentinel : Bytes) (fromCopy : Bool) := if fromCopy then allocated else sentinel

theorem word_source (allocated sentinel : Bytes) (fromCopy : Bool) (offset : UInt256)
    {left right : ByteArray} (a : PackedHash.Matches allocated.image left) (b : PackedHash.Matches sentinel.image right) :
    ((select allocated sentinel fromCopy).wordAt offset) =
      MachineState.readWord (if fromCopy then left else right)
        (UInt256.add (if fromCopy then allocated.base else sentinel.base) offset).toNat := by
  cases fromCopy
  · exact PackedHash.read_matches b _
  · exact PackedHash.read_matches a _

structure Join where
  copy : Nat
  mergePC : Nat
  depth : Nat
  otherArm : Nat
  sentinel : UInt256
  deriving Inhabited

structure Plan where
  joins : Std.HashMap Nat Join := {}
  sentinels : Std.HashMap Nat Join := {}
  words : Std.HashMap Nat (Nat × UInt256) := {}
  deriving Inhabited

private def joinAt (img : Graph.Image) (parents : List Nat) (mergePC : Nat) (obj : Copy) : Option Join := do
  guard (parents.length == 2 && parents.contains obj.owner && obj.kind == .returnBytes)
  let owner ← img.blockIndex[obj.owner]?.bind (img.blocks[·]?)
  let alt ← parents.find? (· != obj.owner)
  let other ← img.blockIndex[alt]?.bind (img.blocks[·]?)
  guard (!owner.lines.any (fun r => r.pc > obj.copy && mayWrite r.instruction.opcode))
  let refs := symbols other.lines
  for d in [:owner.exitStack.words.length] do
    if owner.exitStack.peek d != obj.base then continue
    let .word site := other.exitStack.peek d | continue
    let some ptr := (lookup refs (.word site)).literal | continue
    let some _ := other.lines.find? (fun r => r.pc == site && 0x5f ≤ r.instruction.opcode && r.instruction.opcode ≤ 0x7f) | continue
    guard (!other.lines.any (fun r => r.pc > site && mayWrite r.instruction.opcode))
    return ⟨obj.copy,mergePC,d,site,ptr⟩
  none

def analyze (img : Graph.Image) (parents : Std.HashMap Nat (List Nat)) (pred : Std.HashMap Nat (Option Nat))
    (copies : CopyPlan) (wanted : Nat → Bool) : Plan := Id.run do
  let mut merges : Std.HashMap Nat Join := {}
  for (_,o) in copies.objects.toList do
    if o.kind != .returnBytes then continue
    for (pc,ps) in parents.toList do
      if let some j := joinAt img ps pc o then merges := merges.insert pc j
  let mut result : Plan := {}
  for b in img.blocks do
    if !b.lines.any (fun l => wanted l.pc) then continue
    let path := corridor img pred b
    let some i := path.findIdx? (fun q => merges.contains q.pc) | continue
    let some first := path[i]? | continue
    let j := merges[first.pc]!
    let rows := corridorRows (path.extract i path.size)
    let syms := symbols rows
    for r in rows do
      if mayWrite r.instruction.opcode then break
      if r.pc < b.pc || !wanted r.pc || r.instruction.opcode != 0x51 then continue
      let some ptr := r.inputs[0]? | continue
      let addr := lookup syms ptr
      if addr.terms == [.value (.entry first.pc j.depth)] && (addr.k == 0 || addr.k == 32) then
        result := ⟨result.joins.insert j.copy j,result.sentinels.insert j.otherArm j,
          result.words.insert r.pc (j.copy,addr.k)⟩
  return result

end Decompiler.MemoryObjects.JoinedBytes
