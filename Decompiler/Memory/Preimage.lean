import Decompiler.Graph

namespace Decompiler.MemoryAnalysis.Preimage
open EvmSemantics SSA
private abbrev Key := Graph.Address Ref

private def parts : Key → Option Key × Nat
  | .literal n => (none,n)
  | .offset a d => let (base,n) := parts a; (base,(n+d)%UInt256.size)
  | a => (some a,0)

/-- Signed distance on the 256-bit ring. The recipe checker compares actual
    natural byte intervals, including when a pointer addition wrapped. -/
private def distance (origin at_ : Key) : Option Int := do
  let (x,a) := parts origin
  let (y,b) := parts at_
  guard (x == y)
  let d := (b+UInt256.size-a)%UInt256.size
  return if d*2 < UInt256.size then Int.ofNat d else -Int.ofNat (UInt256.size-d)

private def literal : Key → Option Nat
  | .literal n => some n | _ => none

private structure Span where
  key : Key
  size : Nat
  pc : Nat
  word : Bool

private def recipe (spans : List Span) (start : Key) (length : Nat) : List IR.BytePiece := Id.run do
  if length == 0 || length > 512 then return []
  let ranges := spans.filterMap fun w => (distance start w.key).map fun d => (w,d)
  let mut pieces : Array IR.BytePiece := #[]
  for i in [:length] do
    let x := Int.ofNat i
    let some (w,d) := ranges.find? (fun (w,d) => d ≤ x && x < d + Int.ofNat w.size) | return []
    let off := (x-d).toNat
    if let some last := pieces.back? then
      if last.site == w.pc && last.offset+last.size == off then
        pieces := pieces.set! (pieces.size-1) {last with size := last.size+1}
        continue
    if pieces.size ≥ 32 then return []
    pieces := pieces.push ⟨w.pc,off,1,w.word⟩
  return pieces.toList

private def forget (known : List (Key × Key)) (key : Key) (width : Nat) : List (Key × Key) :=
  if width == 0 then known else known.filter fun (k,_) =>
    match distance k key with
    | none => true
    | some d => d ≥ 32 || d + Int.ofNat width ≤ 0

/-- Symbolic value numbering through a helper: immutable inputs, modular
    affine offsets, repeated loads and stored size/offset expressions.
    Different symbolic bases may alias: all resulting slices are proposals. -/
def specialize (block : Graph.Block) (numeric : Array IR.MemoryHint) (initial : Array IR.MemoryUse) (target : Option (Nat × Nat) := none) :
    Array IR.MemoryUse := Id.run do
  let mut result := initial
  let mut defs : Std.HashMap Ref Key := {}
  let mut known : List (Key × Key) := []
  let mut spans : List Span := []
  for row in block.lines do
    let op := row.instruction.opcode
    let arg := fun (n : Nat) =>
      let ref := row.inputs[n]?.getD (.entry block.pc n)
      defs.getD ref (.variable ref)
    let a := arg 0
    let b := arg 1
    let numericHint := numeric[row.pc]?.getD {}
    let load := op == 0x51
    let input := match op with
      | 0xf1 | 0xf2 => some 3 | 0xf4 | 0xfa => some 2 | 0xf0 | 0xf5 => some 1 | _ => none
    let start := (input.map arg).getD a
    let count := (input.map (fun i => arg (i+1))).getD b
    let consume := input.isSome || load || op == 0x20 || op == 0xf3 || op == 0xfd || (0xa0 ≤ op && op ≤ 0xa4)
    let demanded := target.all fun (lo,hi) => lo ≤ row.pc && row.pc < hi
    if demanded && consume && !spans.isEmpty then
      let lengths := if load then [32] else ((literal count).toList ++ numericHint.sizes).eraseDups
      for n in lengths do
        let pieces := recipe spans start n
        unless pieces.isEmpty do
          let old := result[row.pc]?.getD {}
          let redundant := !old.first.isEmpty && pieces.all (fun x => x.word && x.offset == 0 && x.size == 32) &&
            (pieces.length == 1 || (pieces.length == 2 && !old.second.isEmpty))
          unless redundant do
            if old.pieces.isEmpty then result := result.setIfInBounds row.pc {old with pieces}
            else if old.pieces != pieces && !old.alternatives.contains pieces && old.alternatives.length < 3 then
              result := result.setIfInBounds row.pc {old with alternatives := old.alternatives ++ [pieces]}
          break
    if let some r := row.output then
      let value : Key := Id.run do
        if 0x5f ≤ op && op ≤ 0x7f then return .literal row.instruction.pushedValue
        if op == 0x58 then return .literal row.pc
        if op == 0x51 then
          if let some (_,v) := known.find? (fun (k,_) => k == a) then return v
        if op == 0x35 then
          if let some off := literal a then return .calldata off
        if [0x30,0x32,0x33,0x34,0x36].contains op then return .environment op
        if op == 0x01 then
          if let some n := literal a then return b.add n
          if let some n := literal b then return a.add n
        if op == 0x03 then
          if let some diff := distance b a then return .literal (diff % Int.ofNat UInt256.size).toNat
          if let some n := literal b then return a.add (UInt256.size-n)
        if let some values := (List.range row.inputs.length).mapM (fun n => literal (arg n)) then
          if let some v := Word.eval op (values.map UInt256.ofNat) then return .literal v.toNat
        return .variable r
      defs := defs.insert r value
      if load then known := ((a,value)::(known.filter (·.1 != a))).take 48
    if op == 0x52 || op == 0x53 || [0x37,0x39,0x3c,0x3e,0x5e].contains op then
      let dst := if op == 0x3c then b else a
      let size := if op == 0x52 then some 32 else if op == 0x53 then some 1 else
        literal (arg (if op == 0x3c then 3 else 2))
      let n := size.getD UInt256.size
      known := forget known dst n
      if op == 0x52 then known := ((dst,b) :: known).take 48
      if n != 0 then spans := (⟨dst,n,row.pc,op == 0x52⟩ :: spans).take 48
    if [0xf1,0xf2,0xf4,0xfa].contains op then
      let o := if op == 0xf1 || op == 0xf2 then 5 else 4
      let n := (literal (arg (o+1))).getD UInt256.size
      if n != 0 then
        let dst := arg o
        known := forget known dst n
        spans := (⟨dst,n,row.pc,false⟩ :: spans).take 48
  return result

private def rebind : List Graph.Block → Ref → Ref
  | _, .word pc => .word pc
  | [], r => r
  | b :: rest, .entry _ depth => rebind rest (b.exitStack.peek depth)

/-- Bounded path partitioning for byte demands. Each path rebinds block
    parameters on its own edge; incompatible histories never become a single
    sequence of writes. Unknown predecessors still execute the residual. -/
def predecessors (img : Graph.Image) (parents : Array (List Nat)) (hints : Array IR.MemoryHint)
    (initial : Array IR.MemoryUse) : Array IR.MemoryUse := Id.run do
  let mut uses := initial
  for (block,id) in img.blocks.toList.zipIdx do
    unless block.lines.any (fun r => [0x20,0x51,0xa0,0xa1,0xa2,0xa3,0xa4,0xf0,0xf1,0xf2,0xf3,0xf4,0xf5,0xfa,0xfd].contains r.instruction.opcode) do continue
    let mut work := [([id],block.lines.size)]
    let mut emitted := 0
    for _ in [:24] do
      let (path,cost) :: tail := work | break
      work := tail
      let prev := (parents[path.head!]?.getD []).filter fun k =>
        !path.contains k && ((img.blocks[k]?.map (·.lines.size)).getD 512) + cost ≤ 256
      if path.length < 6 && !prev.isEmpty then
        for k in prev.take 3 do work := (k::path,cost+(img.blocks[k]?.map (·.lines.size)).getD 0) :: work
      else if path.length > 1 then
        let mut history := []
        let mut rows := #[]
        for k in path do
          let some b := img.blocks[k]? | continue
          for r in b.lines do rows := rows.push {r with inputs := r.inputs.map (rebind history)}
          history := b :: history
        uses := specialize {block with lines := rows} hints uses (some (block.pc,block.nextPC))
        emitted := emitted+1
        if emitted ≥ 4 then break
  return uses

end Decompiler.MemoryAnalysis.Preimage
