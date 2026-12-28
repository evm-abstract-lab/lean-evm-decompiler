import Decompiler.Memory.ObjectScan

namespace Decompiler.MemoryObjects
open EvmSemantics SSA MemoryPresentation

inductive FrameRole where | field | reload | consumer
  deriving Inhabited, BEq

structure FramePlan where
  frames : Std.HashMap Nat WordFrame := {}
  roles : Std.HashMap Nat (Nat × FrameRole) := {}
  deriving Inhabited

def FramePlan.atSite (p : FramePlan) (pc : Nat) : Option (WordFrame × FrameRole) := do
  let (key,role) ← p.roles[pc]?
  return (← p.frames[key]?,role)

/-- Physical predecessors admitted by the source-matched graph. A shared
    consumer must be covered on all of these incoming arms. -/
def allParents (img : Graph.Image) (ranges : Option MemoryRangeFlow.Plan) : Std.HashMap Nat (List Nat) := Id.run do
  let some range := ranges | return {}
  if range.source != img.code then return {}
  let mut result : Std.HashMap Nat (List Nat) := {}
  for b in img.blocks do
    let some last := b.lines.back? | continue
    for dest in range.edges[last.pc]?.getD [] do
      let sources := result.getD dest []
      if !sources.contains b.pc then result := result.insert dest (b.pc::sources)
  return result

def uniqueParents (all_ : Std.HashMap Nat (List Nat)) : Std.HashMap Nat (Option Nat) :=
  all_.map (fun _ ps => match ps with | [single] => some single | _ => none)

def corridor (img : Graph.Image) (pred : Std.HashMap Nat (Option Nat)) (last : Graph.Block)
    (depth : Nat := 5) : Array Graph.Block := Id.run do
  let mut out := [last]
  let mut current := last
  let mut total := last.lines.size
  for _ in [:depth] do
    let some pc := pred[current.pc]?.join | break
    let some b := img.blockIndex[pc]?.bind (img.blocks[·]?) | break
    if pc ≥ current.pc || total+b.lines.size > 400 then break
    out := b :: out
    total := total+b.lines.size
    current := b
  return out.toArray

/-- Rebind across actual selected source edges. The physical row at a field
    store remains available separately for the name in its own block. -/
def corridorRows (blocks : Array Graph.Block) : Array Line := Id.run do
  let some first := blocks[0]? | return #[]
  let mut stack : Stack := ⟨first.pc,0,[]⟩
  let mut rows := #[]
  for b in blocks do
    for row in b.lines do
      let (l,s) := IndexedSSA.bind row.pc stack row.instruction
      rows := rows.push l
      stack := s
  return rows

def neutralForStores (op : UInt8) : Bool :=
  stackArithmetic op || [0x30,0x32,0x33,0x34,0x35,0x36,0x38,0x3a,0x3d,0x41,0x42,0x43,0x44,0x45,0x46,0x47,0x48,0x54].contains op

def mayWrite (op : UInt8) := [0x37,0x39,0x3c,0x3e,0x52,0x53,0x5e,0xf0,0xf1,0xf2,0xf4,0xf5,0xfa].contains op

private def checkedFrame (blocks : Array Graph.Block) (rows : Array Line) (atPC : Std.HashMap Nat Line)
    (forms : Values) (bounds : Std.HashMap Nat MemoryRange.Range) (endRow : Line) : Option WordFrame := do
  let op := endRow.instruction.opcode
  let index ← if op == 0xf3 then some 0 else (Graph.callOutputIndex? op).map (·-2)
  let .word reloadPC ← endRow.inputs[index]? | none
  let reload ← atPC[reloadPC]?
  guard (reload.instruction.opcode == 0x51)
  let slot ← (lookup forms (← reload.inputs[0]?)).literal
  let owner ← blocks.find? (fun b => b.pc ≤ reloadPC && reloadPC < b.nextPC)
  let mut after := false
  for l in rows do
    if l.pc == endRow.pc then break
    if after && mayWrite l.instruction.opcode then none
    if l.pc == reloadPC then after := true
  guard after
  let mut writes : List Line := []
  let mut anchor : Option Line := none
  for l in (owner.lines.toList.takeWhile (·.pc < reloadPC)).reverse do
    if l.instruction.opcode == 0x52 then writes := l::writes
    else if l.instruction.opcode == 0x51 && !writes.isEmpty then
      anchor := some l
      break
    else if !neutralForStores l.instruction.opcode then none
  let baseRow ← anchor
  let base ← baseRow.output
  guard ((lookup forms (← baseRow.inputs[0]?)).literal == some slot && !writes.isEmpty && writes.length ≤ 33)
  let mut ts : Std.HashMap Ref ErrorFrame.Term := {}
  for l in rows do
    if l.pc == endRow.pc then break
    let some r := l.output | continue
    let o := l.instruction.opcode
    let t := if r == base then some (ErrorFrame.Term.address 0) else if l.pc == reloadPC then some .reload
      else if 0x5f ≤ o && o ≤ 0x7f then some (.literal (UInt256.ofNat l.instruction.pushedValue))
      else (l.inputs.mapM (ts[·]?)).bind (ErrorFrame.Term.fold? o)
    if let some v := t then ts := ts.insert r v
  let .size n ← ts[← endRow.inputs[index+1]?]? | none
  let tuple := op == 0xf3
  let width := if tuple then writes.length*32 else 4+(writes.length-1)*32
  guard (n.toNat == width)
  let mut fields := []
  let mut offset := 0
  let mut selector := none
  for w in writes do
    let l ← atPC[w.pc]?
    let .address off ← ts[← l.inputs[0]?]? | none
    guard (off.toNat == offset)
    let original ← w.inputs[1]?
    let input ← l.inputs[1]?
    let value := (lookup forms input).literal <|> (match input with
      | .word pc => bounds[pc]?.bind Reading.CallData.singleton?
      | _ => none)
    let size := if !tuple && offset == 0 then 4 else 32
    if size == 4 then
      let w ← value
      guard (w.toNat % 2^224 == 0)
      selector := some w
    let operand := (value.map PackedHash.Operand.literal).getD (.word original)
    fields := ⟨w.pc,offset,size,operand⟩ :: fields
    offset := offset+size
  guard (tuple || selector.isSome)
  let capacity := do
    guard (!tuple && endRow.inputs[index+2]? == some (.word reloadPC))
    (lookup forms (← endRow.inputs[index+3]?)).literal
  return ⟨owner.pc,base,slot,selector,fields.reverse,reloadPC,endRow.pc,tuple,capacity⟩

/-- Several calls in one block use the same physical predecessors.
    Rebind one path once, but check each consumer at its own source PC. -/
private structure CorridorIndex where
  path : Array Graph.Block
  rows : Array Line
  byPC : Std.HashMap Nat Line
  forms : Values

private def prepare (path : Array Graph.Block) : CorridorIndex :=
  let rows := corridorRows path
  ⟨path,rows,Std.HashMap.ofList (rows.toList.map fun row => (row.pc,row)),symbols rows⟩

private def along (path : CorridorIndex) (pc : Nat) (bounds : Std.HashMap Nat MemoryRange.Range) :
    Option WordFrame := do
  checkedFrame path.path path.rows path.byPC path.forms bounds (← path.byPC[pc]?)

def framePlan (img : Graph.Image) (all_ : Std.HashMap Nat (List Nat))
    (pred : Std.HashMap Nat (Option Nat)) (bounds : Std.HashMap Nat MemoryRange.Range) : FramePlan := Id.run do
  let mut plan : FramePlan := {}
  for b in img.blocks do
    let uses := b.lines.filter (fun row =>
      row.instruction.opcode == 0xf3 || (Graph.callOutputIndex? row.instruction.opcode).isSome)
    if uses.isEmpty then continue
    let single := prepare (corridor img pred b)
    -- Multi-parent paths are only needed after a failed primary match.
    -- All of them must pass for the particular consumer being considered.
    let others : Thunk (Option (List CorridorIndex)) := ⟨fun _ => do
      let ps := all_.getD b.pc []
      guard (b.pc != 0 && 1 < ps.length && ps.length ≤ 8)
      ps.mapM fun parent => do
        let source ← img.blockIndex[parent]?.bind (img.blocks[·]?)
        let path := corridor img pred source
        guard (!(path.any (·.pc == b.pc)))
        return prepare (path.push b)⟩
    for row in uses do
      let primary := along single row.pc bounds
      let candidates := (primary.map List.singleton) <|> do
        (← others.get).mapM (fun path => along path row.pc bounds)
      let some fs := candidates | continue
      if fs.any (fun f => plan.roles.contains f.reload || f.fields.any (fun w => plan.roles.contains w.site)) then continue
      for f in fs do
        let mut roles := plan.roles.insert f.reload (f.reload,.reload)
        roles := roles.insert f.consumer (f.reload,.consumer)
        for field in f.fields do roles := roles.insert field.site (f.reload,.field)
        plan := ⟨plan.frames.insert f.reload f,roles⟩
  return plan

end Decompiler.MemoryObjects
