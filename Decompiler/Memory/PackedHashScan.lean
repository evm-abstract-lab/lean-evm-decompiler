import Decompiler.Memory.PackedHash

namespace Decompiler.MemoryPresentation.PackedHash

open EvmSemantics SSA ErrorFrame

inductive Role where
  | field | reload | header | cursor | length | hash
  deriving BEq, Inhabited

structure Plan where
  sites : Std.HashMap Nat (Nat × Role) := {}
  packets : Std.HashMap Nat Packet := {}
  anchors : Std.HashSet Nat := {}
  fixedBases : Std.HashMap Nat (Std.HashMap Nat Nat) := {}
  entryBounds : Std.HashMap Nat (Array MemoryRange.Range) := {}
  firstPacket : Std.HashMap Nat Nat := {}
  exportedWords : Std.HashSet Nat := {}
  deriving Inhabited

def Plan.atSite (plan : Plan) (pc : Nat) : Option (Packet × Role) := do
  let (hash,role) ← plan.sites[pc]?
  return (← plan.packets[hash]?,role)

private def Plan.insert (plan : Plan) (f : Packet) : Plan := Id.run do
  let mut sites := plan.sites
  for s in f.fields do sites := sites.insert s.site (f.hash,.field)
  for (pc,r) in [(f.reload,Role.reload),(f.headerStore,.header),(f.cursorStore,.cursor),
      (f.lengthLoad,.length),(f.hash,.hash)] do sites := sites.insert pc (f.hash,r)
  return {plan with
    sites
    packets := plan.packets.insert f.hash f
    anchors := plan.anchors.insert f.anchor
    firstPacket := if f.headOffset == 0 then plan.firstPacket.insert f.anchor f.hash else plan.firstPacket}

private abbrev Constants := Std.HashMap Ref UInt256
private abbrev Rows := Std.HashMap Ref Line
private abbrev Terms := Std.HashMap Ref Term

private def scalarOp (op : UInt8) := (Word.unary op).isSome || (Word.binary op).isSome || op == 8 || op == 9

def relativeTerms (block : Graph.Block) (anchor reload : Nat) : Terms := Id.run do
  let mut values : Terms := {}
  for row in block.lines do
    let some r := row.output | continue
    let op := row.instruction.opcode
    let v := if row.pc == anchor then some (Term.address 0)
      else if row.pc == reload then some Term.reload
      else if 0x5f ≤ op && op ≤ 0x7f then some (.literal (UInt256.ofNat row.instruction.pushedValue))
      else if scalarOp op then (row.inputs.mapM (values[·]?)).bind (Term.fold? op)
      else none
    if let some t := v then values := values.insert r t
  return values

private def arg (r : Line) (i : Nat) := r.inputs[i]?
private def atTerm (vals : Terms) (r : Line) (i : Nat) := (arg r i).bind (vals[·]?)
private def lit (consts : Constants) (r : Line) (i : Nat) := (arg r i).bind (consts[·]?)

private def sourceField (rows : Rows) (consts : Constants) (value : Ref) (width : Nat) : Option Operand := do
  if let some w := consts[value]? then
    guard (w.toNat % 256^(32-width) == 0)
    return .literal w
  if width == 32 then return .word value
  let expr ← rows[value]?
  let count := shiftCount width
  let mask := fieldMask width
  let (r,m) ← if expr.instruction.opcode == 0x16 then do
      if lit consts expr 0 == some mask then pure (← arg expr 1,some true)
      else if lit consts expr 1 == some mask then pure (← arg expr 0,some false)
      else none
    else some (value,none)
  let shifted ← rows[r]?
  guard (shifted.instruction.opcode == 0x1b && lit consts shifted 0 == some (UInt256.ofNat count))
  return .shifted (← arg shifted 1) width m

private def candidate (block : Graph.Block) (rows : Rows) (constants : Constants)
    (prev : Plan) (events : List Line) (hash anchor : Line) : Option Packet := do
  let n::cursor::header::reload::earlier := events | none
  guard (n.instruction.opcode == 0x51 && cursor.instruction.opcode == 0x52 &&
    header.instruction.opcode == 0x52 && reload.instruction.opcode == 0x51)
  let q ← reload.output
  guard (arg n 0 == some q && arg header 0 == some q && arg hash 1 == n.output)
  let slot ← lit constants anchor 0
  guard (lit constants reload 0 == some slot && lit constants cursor 0 == some slot)
  let hashAddr ← rows[← arg hash 0]?
  guard (hashAddr.instruction.opcode == 1 && ((arg hashAddr 0 == some q && lit constants hashAddr 1 == some 32) ||
    (arg hashAddr 1 == some q && lit constants hashAddr 0 == some 32)))
  let vals := relativeTerms block anchor.pc reload.pc
  let .address end_ ← atTerm vals cursor 1 | none
  let .size diff ← atTerm vals header 1 | none
  guard (32 ≤ end_.toNat && end_.toNat ≤ 4096 && diff.toNat == end_.toNat-32)
  let (writes,before) := earlier.span (fun row => row.instruction.opcode == 0x52)
  guard (!writes.isEmpty && writes.length ≤ 32)
  let mut right := end_.toNat
  let mut fields := []
  for wr in writes do
    let .address offset ← atTerm vals wr 0 | none
    guard (offset.toNat < right && right-offset.toNat ≤ 32)
    let width := right-offset.toNat
    let operand ← sourceField rows constants (← arg wr 1) width
    fields := ⟨wr.pc,offset.toNat,width,operand⟩ :: fields
    right := offset.toNat
  guard (32 ≤ right)
  let head := right-32
  let preceding ← before.head?
  if preceding.pc == anchor.pc then guard (head == 0)
  else
    let last ← prev.packets[preceding.pc]?
    guard (last.anchor == anchor.pc && last.slot == slot.toNat && last.endOffset == head)
  let anchorIndex := block.lines.findIdx (·.pc == anchor.pc)
  guard (0 < anchorIndex && anchorIndex < block.lines.size)
  let prior ← block.lines[anchorIndex-1]?
  return ⟨block.pc,anchor.pc,prior.pc,slot.toNat,head,end_.toNat,
    fields,reload.pc,header.pc,cursor.pc,n.pc,hash.pc⟩

private def collect (block : Graph.Block) (initial : Plan) : Plan := Id.run do
  if block.lines.size > 512 || !block.lines.any (·.instruction.opcode == 0x20) then return initial
  let mut consts : Constants := {}
  let mut rows : Rows := {}
  let mut events := []
  let mut anchors := []
  let mut out := initial
  for row in block.lines do
    let op := row.instruction.opcode
    if let some r := row.output then
      rows := rows.insert r row
      if 0x5f ≤ op && op ≤ 0x7f then consts := consts.insert r (UInt256.ofNat row.instruction.pushedValue)
      else if scalarOp op then
        if let some w := (row.inputs.mapM (consts[·]?)).bind (Word.eval op) then consts := consts.insert r w
    if op == 0x20 then
      if let some f := anchors.findSome? (candidate block rows consts out events row ·) then out := out.insert f
    if op == 0x51 && (lit consts row 0).isSome then anchors := (row :: anchors).take 16
    if !(scalarOp op || (0x5f ≤ op && op ≤ 0x9f) || op == 0x50 || op == 0x5b) then events := row :: events
  return out

def analyze (img : Graph.Image) : Plan := img.blocks.foldl (fun p b => collect b p) {}

/-- Preserve an already recovered hash byte value. An alias-aware allocation
    may need entry-memory bytes, so it may only replace a residual input for
    which the producer's physical demand was retained. -/
def Plan.residualOnly (plan : Plan) (resolved : Nat → Bool) : Plan :=
  plan.packets.fold (init := {}) fun keep pc f =>
    if resolved pc then keep else keep.insert f

def Plan.replacesValue (plan : Plan) (pc : Nat) : Bool :=
  (plan.sites[pc]?).any fun (_,role) => role == .reload || role == .length || role == .hash

def Plan.withRanges (f : Plan) (r : MemoryRangeFlow.Plan) (g : ResidualControl.Plan r)
    (otherOwners : Std.HashSet Nat := {}) : Plan := Id.run do
  if f.anchors.isEmpty then return f
  let body := r.body
  let mut fixed := f.fixedBases
  let mut bounds := f.entryBounds
  let owners := f.packets.fold (init := otherOwners) (fun s _ p => s.insert p.owner)
  for (key,id) in g.keys.toList.zipIdx do
    if owners.contains key.1 then
      if let some state := r.states[key]? then bounds := bounds.insert id (state.stack.map (·.range)).toArray
    if !f.anchors.contains key.1 then continue
    let some state := r.states[key]? | continue
    let some range := MemoryRangeFlow.resultRangeAt body key.1 state | continue
    if range.lo == range.hi then fixed := fixed.insert key.1 ((fixed.getD key.1 {}).insert id range.lo)
  return {f with fixedBases := fixed,entryBounds := bounds}

def compatible (bounds : Array MemoryRange.Range) (literals : List (Nat × UInt256)) : Bool :=
  literals.all fun (d,w) => (bounds[d]?).all (fun r => r.accepts w.toNat)

def Plan.select (plan : Plan) (nodes : List Nat) (literals : List (Nat × UInt256)) : List Nat :=
  nodes.filter (fun n => (plan.entryBounds[n]?).all (compatible · literals))

/-- Ground literals from the layout can exclude only a context inconsistent
    with the entry stack. Missing bounds keep every such instance. -/
theorem Plan.select_covers (plan : Plan) (nodes : List Nat) (literals : List (Nat × UInt256))
    {n : Nat} (member : n ∈ nodes)
    (agree : ∀ bounds, plan.entryBounds[n]? = some bounds → ∀ item ∈ literals,
      ∀ r, bounds[item.1]? = some r → r.holds item.2) : n ∈ plan.select nodes literals := by
  refine List.mem_filter.mpr ⟨member,?_⟩
  cases h : plan.entryBounds[n]? with
  | none => rfl
  | some b =>
    apply List.all_eq_true.mpr
    intro ⟨d,w⟩ found
    cases atSlot : b[d]? with
    | none => simp [atSlot]
    | some r =>
      simpa only [atSlot,Option.all_some] using (MemoryRange.Range.accepts_iff r w.toNat).mpr (agree b h (d,w) found r atSlot)

end Decompiler.MemoryPresentation.PackedHash
