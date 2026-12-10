import Decompiler.Memory.WordMoves
import Decompiler.Memory.ObjectFrames
import Decompiler.Memory.PackedHashScan

namespace Decompiler.MemoryObjects.DynamicABI

open EvmSemantics SSA MemoryBytes MemoryPresentation

structure Packet where
  base : Ref
  slot : UInt256
  fields : List PackedHash.Field
  reload : Nat
  header : Nat
  cursor : Nat
  read : Nat
  patch : Nat
  selector : UInt256
  value : Ref
  deriving Inhabited

def Packet.width (p : Packet) := 4 + 32*p.fields.length

structure Result where
  after : Sequence
  header : UInt256
  headerWord : UInt256
  next : UInt256
  selectorWord : UInt256

def Packet.apply (f : Packet) (env : Ref → UInt256) (before : Sequence) : Result :=
  let p := env f.base
  let fields := PackedHash.fieldImage p env f.fields before
  let q := PackedHash.wordAt fields f.slot.toNat
  let written := UInt256.sub (PackedHash.offsetWord p f.width) q
  let next := PackedHash.offsetWord p (32+f.width)
  let allocated := putWord (putWord fields q written) f.slot next
  let at_ := UInt256.add q 32
  let word := UInt256.lor f.selector (UInt256.land WordMoves.low28 (PackedHash.wordAt allocated at_.toNat))
  ⟨putWord allocated at_ word,q,written,next,word⟩

/-- The selector is installed *after* the header and cursor stores. In
    particular earlier argument bytes overwritten by an aliased header do
    not get resurrected by an ordinary ABI encoding. -/
theorem Packet.apply_source (f : Packet) (env : Ref → UInt256) {before : Sequence} {mem : ByteArray}
    (ok : PackedHash.Matches before mem) :
    let p := env f.base
    let fields := PackedHash.fieldStores p env f.fields mem
    let q := MachineState.readWord fields f.slot.toNat
    let len := UInt256.sub (PackedHash.offsetWord p f.width) q
    let next := PackedHash.offsetWord p (32+f.width)
    let allocated := MachineState.writeBytes (MachineState.writeBytes fields (IR.be32 len) q.toNat) (IR.be32 next) f.slot.toNat
    let at_ := UInt256.add q 32
    let word := UInt256.lor f.selector (UInt256.land WordMoves.low28 (MachineState.readWord allocated at_.toNat))
    let out := f.apply env before
    out.header = q ∧ out.headerWord = len ∧ out.next = next ∧ out.selectorWord = word ∧
      PackedHash.Matches out.after (MachineState.writeBytes allocated (IR.be32 word) at_.toNat) := by
  dsimp only
  have fields := PackedHash.fields_match (env f.base) env f.fields ok
  simp only [apply,PackedHash.read_matches fields,true_and]
  have writes := putWord_matches (putWord_matches fields (MachineState.readWord (PackedHash.fieldStores (env f.base) env f.fields mem) f.slot.toNat) (UInt256.sub (PackedHash.offsetWord (env f.base) f.width)
    (MachineState.readWord (PackedHash.fieldStores (env f.base) env f.fields mem) f.slot.toNat))) f.slot
    (PackedHash.offsetWord (env f.base) (32+f.width))
  rw [PackedHash.read_matches writes]
  exact ⟨rfl,putWord_matches writes _ _⟩

/-- A dynamic ABI head ends with the offset of the first tail. The actual
    length load and tail store immediately follow this group; either may
    alias it. The ordered field image preserves the whole outgoing memory. -/
structure Head where
  base : Ref
  fields : List PackedHash.Field
  lengthStore : Nat
  deriving Inhabited

def Head.apply (h : Head) (env : Ref → UInt256) := PackedHash.fieldImage (env h.base) env h.fields

theorem Head.apply_source (h : Head) (env : Ref → UInt256) {before : Sequence} {m : ByteArray}
    (ok : PackedHash.Matches before m) :
    PackedHash.Matches (h.apply env before) (PackedHash.fieldStores (env h.base) env h.fields m) :=
  PackedHash.fields_match _ _ _ ok

inductive Role where | field | reload | header | cursor | selectorRead | patch
  deriving Inhabited, BEq

structure Plan where
  packets : Std.HashMap Nat Packet := {}
  roles : Std.HashMap Nat (Nat × Role) := {}
  heads : Std.HashMap Nat Head := {}
  headStores : Std.HashMap Nat Nat := {}
  deriving Inhabited

private def packet? (b : Graph.Block) (syms : Values) (events : List Line) (store : Line)
    (dst : Ref) (selector : UInt256) : Option Packet := do
  let read :: cur :: header :: reload :: rest := events | none
  guard (read.instruction.opcode == 0x51 && read.inputs[0]? == some dst &&
    cur.instruction.opcode == 0x52 && header.instruction.opcode == 0x52 && reload.instruction.opcode == 0x51)
  let q ← reload.output
  let slot ← (lookup syms (← reload.inputs[0]?)).literal
  guard (header.inputs[0]? == some q && (lookup syms (← cur.inputs[0]?)).literal == some slot &&
    (lookup syms dst).same ((lookup syms q).add (.val 32)))
  let (writes,prior) := rest.span (·.instruction.opcode == 0x52)
  let anchor ← prior.head?
  guard (anchor.instruction.opcode == 0x51 && (lookup syms (← anchor.inputs[0]?)).literal == some slot &&
    !writes.isEmpty && writes.length ≤ 32)
  let base ← anchor.output
  let terms := PackedHash.relativeTerms b anchor.pc reload.pc
  let .size width ← terms[← header.inputs[1]?]? | none
  let .address next ← terms[← cur.inputs[1]?]? | none
  guard (width.toNat == 4+32*writes.length && next.toNat == 32+width.toNat)
  let mut fields : List PackedHash.Field := []
  for (w,i) in writes.reverse.zipIdx do
    let .address off ← terms[← w.inputs[0]?]? | none
    guard (off.toNat == 36+i*32)
    let r ← w.inputs[1]?
    fields := ⟨w.pc,off.toNat,32,((lookup syms r).literal.map PackedHash.Operand.literal).getD (.word r)⟩::fields
  return ⟨base,slot,fields.reverse,reload.pc,header.pc,cur.pc,read.pc,store.pc,selector,← store.inputs[1]?⟩

private def head? (b : Graph.Block) (syms : Values) (events : List Line) (store : Line) : Option Head := do
  let read :: rest := events | none
  guard (read.instruction.opcode == 0x51 && store.inputs[1]? == read.output)
  let (writes,_) := rest.span (·.instruction.opcode == 0x52)
  -- An allocation in the same block can immediately precede the selector.
  -- Try only real selector origins; unrelated prior stores remain separate.
  let forward := writes.reverse
  for i in [:min 33 forward.length] do
    let candidate := forward.drop i
    if candidate.length < 2 || candidate.length > 32 then continue
    let some first := candidate.head? | continue
    let some base := first.inputs[0]? | continue
    let .word anchor := base | continue
    let some selector := first.inputs[1]? | continue
    let literal := (lookup syms selector).literal
    let leftAligned := literal.any (fun w => UInt256.land w WordMoves.low28 == 0) ||
      (b.lines.find? (fun l => l.output == some selector)).any (fun l =>
        l.instruction.opcode == 0x1b && l.inputs[0]?.any (fun r => (lookup syms r).literal == some 224))
    if !leftAligned then continue
    let ts := PackedHash.relativeTerms b anchor b.nextPC
    let mut fields : List PackedHash.Field := []
    let mut good := true
    for (w,index) in candidate.zipIdx do
      let some [.word ptr,r] := some w.inputs | good := false; break
      let n := if index == 0 then 0 else 4+32*(index-1)
      if !(lookup syms (.word ptr)).same ((lookup syms base).add (.val (UInt256.ofNat n))) then good := false; break
      let fixed := match ts[r]? with | some (.literal word) => some word | _ => (lookup syms r).literal
      if index+1 == candidate.length && fixed != some (UInt256.ofNat (32*(candidate.length-1))) then good := false; break
      fields := ⟨w.pc,n,if index == 0 then 4 else 32,(fixed.map PackedHash.Operand.literal).getD (.word r)⟩ :: fields
    let some ptr := store.inputs[0]? | continue
    if good && (lookup syms ptr).same ((lookup syms base).add (.val (UInt256.ofNat (4+32*(candidate.length-1))))) then return ⟨base,fields.reverse,store.pc⟩
  none

def analyze (img : Graph.Image) (moves : WordMoves.Plan) (visible free : Nat → Bool) : Plan := Id.run do
  let mut p : Plan := {}
  for b in img.blocks do
    if !b.lines.any (fun r => r.instruction.opcode == 0x52 && visible r.pc) then continue
    let syms := symbols b.lines
    let mut events := []
    for l in b.lines do
      let op := l.instruction.opcode
      if op == 0x52 then
        if let some (.selector dst w) := moves.moves[l.pc]? then
          if let some f := packet? b syms events l dst w then
            if f.fields.all (fun fld => free fld.site) && [f.header,f.cursor,f.reload].all free then
              let mut roles := p.roles
              for field in f.fields do roles := roles.insert field.site (f.patch,.field)
              for (pc,role) in [(f.header,Role.header),(f.cursor,.cursor),(f.reload,.reload),(f.read,.selectorRead),(f.patch,.patch)] do
                roles := roles.insert pc (f.patch,role)
              p := {p with packets := p.packets.insert f.patch f,roles}
        else if let some h := head? b syms events l then
          if h.fields.all (fun f => free f.site && !p.roles.contains f.site) && h.fields.any (fun f => visible f.site) then
            if let some last := h.fields.getLast? then
              let sites := h.fields.foldl (fun m f => m.insert f.site last.site) p.headStores
              p := {p with heads := p.heads.insert last.site h,headStores := sites}
      if !neutralForStores op then events := l::events
  return p

end Decompiler.MemoryObjects.DynamicABI
