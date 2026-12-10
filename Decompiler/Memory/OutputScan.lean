import Decompiler.Memory.OutputBuffer

namespace Decompiler.MemoryObjects.OutputBuffer

open EvmSemantics SSA

structure Builder where
  call : Nat
  init : Nat
  initial : Ref
  slot : UInt256
  writes : List Nat
  cursorReads : List Nat
  deriving Inhabited

structure Plan where
  consumers : Std.HashMap Nat Builder := {}
  starts : Std.HashMap Nat Builder := {}
  writes : Std.HashMap Nat Nat := {}
  cursors : Std.HashMap Nat Nat := {}
  deriving Inhabited

private def candidate (img : Graph.Image) (parents : Std.HashMap Nat (List Nat)) (moves : WordMoves.Plan)
    (dyn : DynamicABI.Plan) (recordable wanted : Nat → Bool) (ix : Nat) : Option Builder := do
  guard (ix > 0)
  let pre ← img.blocks[ix-1]?
  let head ← img.blocks[ix]?
  let body ← img.blocks[ix+1]?
  let tail ← head.lines.back?
  guard (tail.instruction.opcode == 0x57 && (parents.getD head.pc []).length == 2 &&
    (parents.getD head.pc []).contains pre.pc && (parents.getD head.pc []).contains body.pc &&
    parents[body.pc]? == some [head.pc] &&
    body.lines.any (fun row => (moves.moves[row.pc]?).any fun | .copy .. => true | _ => false))
  let mut area := #[pre]
  let mut target : Option Line := none
  for b in img.blocks.extract ix (ix+10) do
    area := area.push b
    if let some stop := b.lines.find? (fun l => (Graph.callOutputIndex? l.instruction.opcode).isSome ||
        l.instruction.opcode == 0xf3 || l.instruction.opcode == 0xf0 || l.instruction.opcode == 0xf5) then
      guard (wanted stop.pc)
      target := some stop
      break
  let call ← target
  -- All entries into the carried memory version pass the initializer, even
  -- when the body is skipped or a padding branch has two predecessors.
  let final ← area.back?
  let members := Std.HashSet.ofList (area.toList.map (·.pc))
  guard (!area.any (fun b => b.pc != pre.pc && !(parents.getD b.pc []).all (fun pc => members.contains pc && pc != final.pc)))
  let byBlock := area.map (fun b => (b,symbols b.lines))
  let vals := symbols pre.lines
  for init in pre.lines.reverse do
    let op := init.instruction.opcode
    if op != 0x51 && op != 0x52 then continue
    let some ptr := init.inputs[0]? | continue
    let some slot := (lookup vals ptr).literal | continue
    let some initial := (if op == 0x51 then init.output else init.inputs[1]?) | continue
    let mut reads := []
    let mut writes := []
    let mut clean := true
    for (b,expressions) in byBlock do
      for r in b.lines do
        if r.pc ≤ init.pc || r.pc ≥ call.pc then continue
        let opcode := r.instruction.opcode
        if opcode == 0x52 then
          -- The constructor with deferred effects and the selector patch
          -- have their own memory versions. Start only after those groups.
          if dyn.roles.contains r.pc || !recordable r.pc then clean := false
          writes := r.pc::writes
        else if mayWrite opcode then clean := false
        else if opcode == 0x51 && body.nextPC ≤ r.pc then
          if r.inputs[0]?.any (fun a => (lookup expressions a).literal == some slot) then reads := r.pc::reads
    if writes.any (fun pc => (dyn.headStores[pc]?).any (fun k =>
        (dyn.heads[k]?).any (fun h => !h.fields.all (fun f => writes.contains f.site)))) then continue
    if clean && !reads.isEmpty && !writes.isEmpty then
      -- A jump back into the initializer block would reset the register.
      -- Such a path is a new initialization and invalidates no subsequent query.
      return ⟨call.pc,init.pc,initial,slot,writes,reads⟩
  none

def analyze (img : Graph.Image) (parents : Std.HashMap Nat (List Nat)) (moves : WordMoves.Plan)
    (dyn : DynamicABI.Plan) (recordable wanted : Nat → Bool) : Plan := Id.run do
  let mut p : Plan := {}
  for i in [:img.blocks.size] do
    let some b := candidate img parents moves dyn recordable wanted i | continue
    if p.consumers.contains b.call || p.starts.contains b.init || b.writes.any p.writes.contains then continue
    p := ⟨p.consumers.insert b.call b,p.starts.insert b.init b,
      b.writes.foldl (fun t pc => t.insert pc b.call) p.writes,
      b.cursorReads.foldl (fun t pc => t.insert pc b.call) p.cursors⟩
  return p

end Decompiler.MemoryObjects.OutputBuffer
