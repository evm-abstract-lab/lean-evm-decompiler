import Decompiler.Memory.ConstantWindow
import Decompiler.Memory.ByteObservedWordFacts
import Decompiler.Reading.WordLayout
import Decompiler.Graph

namespace Decompiler.MemoryPresentation.ErrorFrame

open EvmSemantics Reading.WordLayout

/-- Word-valued addresses are modular. A concrete MSTORE or CODECOPY writes
    a linear sequence of bytes after evaluating its own starting address. -/
structure Patch where
  offset : Nat
  bytes : ByteArray
  deriving DecidableEq, BEq, Inhabited

def applyWrites (base : UInt256) (m : ByteArray) (writes : List Patch) : ByteArray :=
  writes.foldl (fun mem w => MachineState.writeBytes mem w.bytes
    (UInt256.add base (UInt256.ofNat w.offset)).toNat) m

inductive Body where
  | copied | words
  deriving DecidableEq, BEq, Inhabited

structure Encoding where
  message : String
  body : Body
  deriving Inhabited

def Encoding.padding (f : Encoding) := (32 - f.message.utf8ByteSize % 32) % 32
def Encoding.width (f : Encoding) := 68 + f.message.utf8ByteSize + f.padding

def Encoding.writes (f : Encoding) : List Patch := Id.run do
  let data := f.message.toUTF8
  let fields : List Patch := [⟨0,⟨#[8,195,121,160] ++ Array.replicate 28 0⟩⟩,
    ⟨4,IR.be32 32⟩,⟨36,IR.be32 (UInt256.ofNat data.size)⟩]
  return fields ++ (match f.body with
    | .copied => [⟨68,data⟩]
    | .words => (List.range ((data.size+31)/32)).map fun j =>
        ⟨68+32*j,MachineState.readPadded data (32*j) 32⟩)

/-- Equality is tested on the ordered source patches, including overlapping
    header writes and the last write's true size. Constructing a candidate
    with a zero background does not assert anything about the real background. -/
def encoding? (writes : List Patch) (width : Nat) :
    Option { f : Encoding // f.writes = writes ∧ f.width = width } := do
  guard (width ≤ 324 && writes.all (fun w => w.offset + w.bytes.size ≤ width))
  let sample := MachineState.readPadded (applyWrites 0 .empty writes) 0 width
  let name ← ConstantWindow.errorString? sample
  for body in [Body.copied,.words] do
    let f : Encoding := ⟨name,body⟩
    if h : f.writes = writes ∧ f.width = width then return ⟨f,h⟩
  none

/-- Read the real cursor again after the stores. It can overlap the buffer.
    Both the end pointer and the subtraction use EVM word arithmetic. -/
def returned (slot : Nat) (writes : List Patch) (width : Nat) (before : ByteArray) : ByteArray :=
  let p := MachineState.readWord before slot
  let after := applyWrites p before writes
  let q := MachineState.readWord after slot
  let size := UInt256.sub (UInt256.add p (UInt256.ofNat width)) q
  MachineState.readPadded after q.toNat size.toNat

/-- At a requested physical byte, take the last source write covering it.
    Word addresses wrap independently; indexing inside a write is linear. -/
def newest (p : UInt256) (address : Nat) : List Patch → Option UInt8
  | [] => none
  | w::rest =>
    (newest p address rest).orElse fun _ =>
      let start := (UInt256.add p (UInt256.ofNat w.offset)).toNat
      if start ≤ address ∧ address < start+w.bytes.size then some (w.bytes[address-start]?.getD 0)
      else none

theorem newest_byte (m : ByteArray) (p : UInt256) (address : Nat) (ws : List Patch) :
    (applyWrites p m ws)[address]?.getD 0 =
      (newest p address ws).getD (m[address]?.getD 0) := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    let start := (UInt256.add p (UInt256.ofNat w.offset)).toNat
    change (applyWrites p (MachineState.writeBytes m w.bytes start) ws)[address]?.getD 0 = _
    rw [ih,MachineState.writeBytes_getElem?_getD]
    cases hit : newest p address ws with
    | some b => simp [newest,hit]
    | none =>
      by_cases inside : start ≤ address ∧ address < start+w.bytes.size <;>
        simp [newest,hit,inside,start] at *

def window (p : UInt256) (ws : List Patch) (start size : Nat)
    (old : Nat → UInt8) : MemoryBytes.Sequence :=
  ⟨size,fun i => match newest p (start+i) ws with | some b => b | none => old i⟩

theorem window_bytes (p : UInt256) (ws : List Patch) (start n : Nat) (m : ByteArray)
    (old : Nat → UInt8) (background : ∀ i < n, old i = m[start+i]?.getD 0) :
    (window p ws start n old).toBytes = MachineState.readPadded (applyWrites p m ws) start n := by
  apply Proof.Memory.bytes_ext (by simp [window])
  intro i hi
  have bound : i < n := by simpa [window] using hi
  rw [Proof.Memory.read_byte _ _ _ _ bound,newest_byte,MemoryBytes.Sequence.toBytes_at]
  change (if i < n then (match newest p (start+i) ws with | some b => b | none => old i) else 0) = _
  rw [ite_eq_left bound]
  cases newest p (start+i) ws <;> simp [background i bound]

/-- Produce only requested bytes. The post-write cursor is rebuilt from the
    original sampled word; older memory is consulted only for uncovered bytes
    of the returned slice. No modified memory array is materialized. -/
def Encoding.project (f : Encoding) (slot : Nat) (before : ByteArray) : MemoryBytes.Sequence := Id.run do
  let p := MachineState.readWord before slot
  let cursor := window p f.writes slot 32 (fun i => (IR.be32 p)[i]?.getD 0)
  let q := UInt256.ofNat (Data.Bytes.bytesToBigEndianNat cursor.toBytes)
  let size := UInt256.sub (UInt256.add p (UInt256.ofNat f.width)) q
  return window p f.writes q.toNat size.toNat fun i => before[q.toNat+i]?.getD 0

/-- For every entry memory, including a cursor overlapping the buffer, this
    pure operand returns the bytes selected by the ordered source writes and
    the real final reload. It has no zero-padding or no-wrap assumption. -/
theorem Encoding.project_bytes (f : Encoding) (slot : Nat) (before : ByteArray) :
    (f.project slot before).toBytes = returned slot f.writes f.width before := by
  let p := MachineState.readWord before slot
  have cursor := window_bytes p f.writes slot 32 before (fun i => (IR.be32 p)[i]?.getD 0)
    (by intro i hi; dsimp only [p]; rw [MemoryBytes.ByteObservedWord.be32_readWord]; exact Proof.Memory.read_byte _ _ _ _ hi)
  unfold Encoding.project returned
  dsimp only
  change (window p f.writes _ _ _).toBytes = _
  rw [cursor]
  exact window_bytes _ _ _ _ _ _ (fun _ _ => rfl)

theorem accepted_bytes {ws : List Patch} {n : Nat}
    (f : { f : Encoding // f.writes = ws ∧ f.width = n }) (slot : Nat) (m : ByteArray) :
    (f.val.project slot m).toBytes = returned slot ws n m := by
  rw [Encoding.project_bytes,f.property.1,f.property.2]

theorem cursor_of_width {p q n : UInt256} (width : UInt256.sub (UInt256.add p n) q = n) : q = p := by
  have aligned := sub_add_cancel (UInt256.add p n) q
  rw [width,add_comm n q] at aligned
  have cancel := congrArg (fun w => UInt256.sub w n) aligned
  simpa only [add_sub_cancel] using cancel

def Encoding.canonical (f : Encoding) : ByteArray :=
  ⟨#[8,195,121,160]⟩ ++ IR.be32 32 ++ IR.be32 (UInt256.ofNat f.message.utf8ByteSize) ++
    f.message.toUTF8 ++ ⟨Array.replicate f.padding 0⟩

/-- Certify exactly the byte prefix supplied by writes at an observed base
    and every unchanged byte after it. The actual last-writer query is used
    here too, so no contiguous-address assumption is needed. -/
def Encoding.prefixAt (f : Encoding) (start : Nat) : Option { k : Nat // ∀ i < f.width,
    newest (UInt256.ofNat start) (start+i) f.writes =
      if i < k then some (f.canonical[i]?.getD 0) else none } := do
  let k := if f.body == .copied then 68+f.message.utf8ByteSize else f.width
  let packet := f.canonical
  if valid : (List.range f.width).all (fun i =>
      decide (newest (UInt256.ofNat start) (start+i) f.writes =
        if i < k then some (packet[i]?.getD 0) else none)) then
    return ⟨k,fun i hi => of_decide_eq_true (List.all_eq_true.mp valid i (List.mem_range.mpr hi))⟩
  else none

theorem Encoding.observed_byte (f : Encoding) (m : ByteArray) (slot start : Nat)
    (sample : MachineState.readWord
      (applyWrites (MachineState.readWord m slot) m f.writes) slot = UInt256.ofNat start)
    (width : UInt256.sub (UInt256.add (MachineState.readWord m slot) (UInt256.ofNat f.width))
      (UInt256.ofNat start) = UInt256.ofNat f.width)
    (startFits : start < UInt256.size) (widthFits : f.width < UInt256.size)
    {k : Nat} (checked : ∀ i < f.width, newest (UInt256.ofNat start) (start+i) f.writes =
      if i < k then some (f.canonical[i]?.getD 0) else none)
    {i : Nat} (hi : i < f.width) :
    (f.project slot m).at i =
      if i < k then f.canonical[i]?.getD 0 else m[start+i]?.getD 0 := by
  have cursor := cursor_of_width width
  have sNat : (UInt256.ofNat start).toNat = start := Nat.mod_eq_of_lt startFits
  have nNat : (UInt256.ofNat f.width).toNat = f.width := Nat.mod_eq_of_lt widthFits
  rw [← MemoryBytes.Sequence.toBytes_at,Encoding.project_bytes]
  unfold returned
  dsimp only
  rw [sample,width,sNat,nNat,Proof.Memory.read_byte _ _ _ _ hi,newest_byte,← cursor,checked i hi]
  split <;> rfl

inductive Term where
  | literal (n : UInt256)
  | address (offset : UInt256)
  | reload
  | size (offset : UInt256)
  deriving Inhabited

def Term.eval (p q : UInt256) : Term → UInt256
  | .literal n => n
  | .address k => UInt256.add p k
  | .reload => q
  | .size k => UInt256.sub (UInt256.add p k) q

theorem add_zero (v : UInt256) : UInt256.add v 0 = v := by
  apply congrArg UInt256.mk; apply Fin.ext
  change (v.toNat + 0) % UInt256.size = v.toNat
  rw [Nat.add_zero]
  exact Nat.mod_eq_of_lt v.val.isLt

private theorem same_sub (p a b : UInt256) :
    UInt256.sub (UInt256.add p a) (UInt256.add p b) = UInt256.sub a b := by
  rw [add_comm p a,add_comm p b,sub_parallel]
  have zero : UInt256.sub p p = 0 := by simpa [add_zero,add_comm] using add_sub_cancel (0 : UInt256) p
  rw [zero,add_zero]

private theorem shift_left (p x y : UInt256) :
    UInt256.add p (UInt256.add x y) = UInt256.add y (UInt256.add p x) :=
  (add_assoc p x y).symm.trans (add_comm _ _)

private theorem shift_size (p q x y : UInt256) :
    UInt256.sub (UInt256.add p (UInt256.add x y)) q =
      UInt256.add y (UInt256.sub (UInt256.add p x) q) := by
  rw [shift_left p x y,add_sub_assoc]

def plus (a b : Term) : Option { v : Term // ∀ p q,
    v.eval p q = UInt256.add (a.eval p q) (b.eval p q) } :=
  match a,b with
  | .literal x,.literal y => some ⟨.literal (UInt256.add x y),by intros; rfl⟩
  | .address x,.literal y => some ⟨.address (UInt256.add x y),fun p _ => (add_assoc p x y).symm⟩
  | .literal y,.address x => some ⟨.address (UInt256.add x y),fun p _ => shift_left p x y⟩
  | .size x,.literal y => some ⟨.size (UInt256.add x y),fun p q => (shift_size p q x y).trans (add_comm _ _)⟩
  | .literal y,.size x => some ⟨.size (UInt256.add x y),fun p q => shift_size p q x y⟩
  | _,_ => none

def minus (a b : Term) : Option { v : Term // ∀ p q,
    v.eval p q = UInt256.sub (a.eval p q) (b.eval p q) } :=
  match a,b with
  | .literal x,.literal y => some ⟨.literal (UInt256.sub x y),by intros; rfl⟩
  | .address x,.address y => some ⟨.literal (UInt256.sub x y),fun p _ => (same_sub p x y).symm⟩
  | .address x,.reload => some ⟨.size x,by intros; rfl⟩
  | _,_ => none

structure SourceWrite where
  pc : Nat
  opcode : UInt8
  patch : Patch

structure Frame where
  encoding : Encoding
  firstPC : Nat
  reloadPC : Nat
  slot : Nat
  entry : Nat
  halt : Nat
  sourceWrites : List SourceWrite
  sourceWidth : Nat
  checked : encoding.writes = sourceWrites.map (·.patch) ∧ encoding.width = sourceWidth

def Frame.value (f : Frame) (before : ByteArray) := f.encoding.project f.slot before

/-- The operand emitted for this accepted frame returns the source patch
    sequence's bytes, for an arbitrary entry memory and source cursor slot. -/
theorem Frame.value_source (f : Frame) (before : ByteArray) :
    (f.value before).toBytes = returned f.slot (f.sourceWrites.map (·.patch)) f.sourceWidth before :=
  accepted_bytes ⟨f.encoding,f.checked⟩ f.slot before

private structure Scan where
  terms : Std.HashMap SSA.Ref Term := {}
  anchor : Option (Nat × Nat) := none
  reread : Option Nat := none
  writes : Array SourceWrite := #[]
  deriving Inhabited

private def asLiteral : Term → Option UInt256 | .literal x => some x | _ => none

/-- Fold the modular word coordinates used by cursor-based memory builders. -/
def Term.fold? (op : UInt8) (args : List Term) : Option Term := do
  match op,args with
  | 1,[a,b] => return (← plus a b).val
  | 3,[a,b] => return (← minus a b).val
  | _,_ => return .literal (← Word.eval op (← args.mapM asLiteral))

/-- Input bindings come from the source block's SSA, so DUP/SWAP consume no
    second sample. No input from an earlier block may invent a field value. -/
private def scan (source : ByteArray) (block : Graph.Block) : Option Frame := do
  let last ← block.lines.back?
  guard (last.instruction.opcode == 0xfd && block.lines.size ≤ 192)
  let mut s : Scan := {}
  for row in block.lines do
    let op := row.instruction.opcode
    let term (i : Nat) := (row.inputs[i]?).bind (s.terms[·]?)
    if op == 0x5b then
      guard (row.pc == block.pc)
    else if op == 0x50 || (0x80 ≤ op && op ≤ 0x9f) then continue
    else if 0x5f ≤ op && op ≤ 0x7f then
      let r ← row.output
      s := {s with terms := s.terms.insert r (.literal (UInt256.ofNat row.instruction.pushedValue))}
    else if op == 0x51 then
      let .literal slot ← term 0 | none
      let r ← row.output
      if let some (_,old) := s.anchor then
        guard (s.reread.isNone && old == slot.toNat && !s.writes.isEmpty)
        s := {s with terms := s.terms.insert r .reload, reread := some row.pc}
      else
        s := {s with terms := s.terms.insert r (.address 0), anchor := some (row.pc,slot.toNat)}
    else if op == 0x52 || op == 0x53 || op == 0x39 then
      guard (s.reread.isNone)
      let .address delta ← term 0 | none
      let .literal value ← term 1 | none
      guard (delta.toNat ≤ 324)
      let bytes ← if op == 0x52 then some (IR.be32 value)
        else if op == 0x53 then some ⟨#[UInt8.ofNat value.toNat]⟩
        else do
          let .literal size ← term 2 | none
          guard (size.toNat ≤ 256)
          pure (MachineState.readPadded source value.toNat size.toNat)
      s := {s with writes := s.writes.push ⟨row.pc,op,⟨delta.toNat,bytes⟩⟩}
    else if op == 0xfd then
      let .reload ← term 0 | none
      let .size width ← term 1 | none
      let (first,slot) ← s.anchor
      let reread ← s.reread
      let encoding ← encoding? (s.writes.toList.map (·.patch)) width.toNat
      return ⟨encoding.val,first,reread,slot,block.pc,row.pc,s.writes.toList,width.toNat,encoding.property⟩
    else
      let r ← row.output
      let v ← Term.fold? op (← row.inputs.mapM (s.terms[·]?))
      s := {s with terms := s.terms.insert r v}
  none

/-- Instructions before the cursor sample can have observable effects. When
    the entire block is not a frame, accept only a self-contained suffix
    starting with the source definition of the cursor-slot operand. -/
private def terminalSuffix (source : ByteArray) (block : Graph.Block) : Option Frame := do
  guard (block.lines.back?.any (·.instruction.opcode == 0xfd))
  if let some frame := scan source block then return frame
  let start := block.lines.size-192
  for row in block.lines.extract start block.lines.size do
    if row.instruction.opcode != 0x51 then continue
    let some (SSA.Ref.word pc) := (row.inputs[0]? : Option SSA.Ref) | continue
    let i := block.lines.findIdx (·.pc == pc)
    if i < start || pc ≤ block.pc || i ≥ block.lines.size then continue
    let part := {block with pc,lines := block.lines.extract i block.lines.size}
    if let some frame := scan source part then return frame
  none

def analyze (img : Graph.Image) : Std.HashMap Nat Frame :=
  img.blocks.foldl (fun acc block =>
    match terminalSuffix img.code block with
    | some f => acc.insert block.pc f
    | none => acc) {}


/-- Solidity often shares the cursor reload and REVERT between several
    message builders. Carry the stack aliases over short constant transfers
    to propose a frame. This is only a hint for the structured producer.
    The original HIR scanner above remains local to one physical block. -/
private def sharedSuffix (img : Graph.Image) (head : Graph.Block) : Option Frame := do
  let last ← head.lines.back?
  guard (last.instruction.opcode == 0x56 && head.lines.any (·.instruction.opcode == 0x51) &&
    head.lines.any (·.instruction.opcode == 0x52))
  let mut lines := head.lines.pop
  let mut stack := head.exitStack
  let mut jump := last
  let mut seen := [head.pc]
  -- Nested ABI string encoders can cross the length helper, the
  -- writer and each saved return label before reaching the reload.
  for _ in [:16] do
    let .word producer ← jump.inputs[0]? | none
    let literal ← img.ops[← img.index[producer]?]?
    guard (0x60 ≤ literal.opcode && literal.opcode ≤ 0x7f)
    let dest := literal.pushedValue
    guard (img.labels.contains dest && !seen.contains dest)
    seen := dest::seen
    let tail ← img.blocks[← img.blockIndex[dest]?]?
    guard (tail.lines.size ≤ 192 && lines.size + tail.lines.size ≤ head.lines.size + 192)
    for row in tail.lines do
      if row.instruction.opcode == 0x5b then continue
      let (bound,after) := IndexedSSA.bind row.pc stack row.instruction
      stack := after
      if row.instruction.opcode == 0x56 then jump := bound
      else lines := lines.push bound
    let stop ← tail.lines.back?
    if stop.instruction.opcode == 0xfd then
      return ← terminalSuffix img.code {head with lines, exitStack := stack, nextPC := tail.nextPC}
    guard (stop.instruction.opcode == 0x56)
  none

/-- Index a proposed error at its first load. Even for two builders
    with the same exit PC each proposal has its own ordered writes. -/
def structured (img : Graph.Image) : Std.HashMap Nat Frame :=
  img.blocks.foldl (fun acc block =>
    match terminalSuffix img.code block <|> sharedSuffix img block with
    | some f => acc.insert f.firstPC f
    | none => acc) {}

end Decompiler.MemoryPresentation.ErrorFrame
