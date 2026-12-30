import Decompiler.Graph

/-!
Proposals for storage address calculations. Neither a use as a key nor
a shape in this pass establishes a storage layout. The packed producer
replays the complete byte image and proves the numeric slot equation.
-/
namespace Decompiler.High.Flow.StorageKeys

structure Candidate where
  secondStore : Option Nat
  digest : Nat

abbrev Schedule := Std.HashMap Nat Candidate

private def storage (op : UInt8) : Bool :=
  op == 0x54 || op == 0x55 || op == 0x5c || op == 0x5d

/-- Track only the result of this hash, its duplicates and word offsets.
    A fallthrough label may be a loop header. Other entries still have to
    compile independently with their actual operands. -/
private def feedsStorage (img : Graph.Image) (pc : Nat) : Bool := Id.run do
  let some i := img.index[pc]? | return false
  let mut refs := [SSA.Ref.word pc]
  let mut stack : SSA.Stack := ⟨pc,0,refs⟩
  for j in [i+1:min (i+17) img.ops.size] do
    let some op := img.ops[j]? | return false
    let some here := img.offsets[j]? | return false
    let (row,after) := IndexedSSA.bind here stack op
    if storage op.opcode && row.inputs.head?.any refs.contains then return true
    if IndexedSSA.boundaryAfter op then return false
    if op.opcode == 0x01 && row.inputs.any refs.contains then
      refs := .word here::refs
    if !after.words.any refs.contains then return false
    stack := after
  return false

/-- A mapping root may itself be the hash of an earlier key. Walk
    writers backwards to find both levels. A slot proposal never jumps
    across a possible intervening memory mutation or another block. -/
def analyze (img : Graph.Image) : Schedule := Id.run do
  let mut schedule : Schedule := {}
  for block in img.blocks do
    if !block.lines.any (·.instruction.opcode == 0x20) then continue
    let mut wanted : Std.HashSet SSA.Ref := {}
    let mut pending : Option Candidate := none
    for j in [:block.lines.size] do
      let some row := block.lines[block.lines.size-1-j]? | continue
      let op := row.instruction.opcode
      if op == 0x20 then
        pending := if wanted.contains (.word row.pc) || feedsStorage img row.pc then
            some ⟨none,row.pc⟩ else none
      else if let some hint := pending then
        if hint.digest - row.pc ≥ 96 then pending := none
        else if op == 0x52 then
          if let some value := row.inputs[1]? then wanted := wanted.insert value
          schedule := schedule.insert row.pc hint
          pending := if hint.secondStore.isSome then none else some ⟨some row.pc,hint.digest⟩
        else if !(1 ≤ op && op ≤ 0x1e) && !(0x5f ≤ op && op ≤ 0x9f) && op != 0x50 &&
            (op < 0x30 || 0x4a < op || [0x37,0x39,0x3c,0x3e].contains op) then
          pending := none
  return schedule

end Decompiler.High.Flow.StorageKeys
