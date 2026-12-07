import Decompiler.Graph
import Decompiler.Expression
import Decompiler.Region
import Decompiler.Memory.RangeFlow

namespace Decompiler.MemoryBuffer

open EvmSemantics SSA

/-- Reading-only captures. The identifier is a checked loop header, not a
    memory address. A capture is assigned at each dynamic MSTORE occurrence;
    the matching tail read is dominated by at least one such occurrence. -/
structure Plan where
  loads : Std.HashMap Nat Nat := {}
  captures : Std.HashMap Nat Nat := {}
  deriving Inhabited

private structure Event where
  pc : Nat
  opcode : UInt8
  args : List Expr
  deriving Repr

private structure Sim where
  stack : List Expr
  events : List Event := []
  deriving Repr

private def scalar (op : UInt8) (args : List Expr) : Option Expr :=
  match args with
  | [a] => if (Word.unary op).isSome then some (Expr.foldUnary op a) else none
  | [a,b] => if (Word.binary op).isSome then some (Expr.foldBinary op a b) else none
  | [a,b,c] => if op == 8 || op == 9 then some (Expr.foldTernary op a b c) else none
  | _ => none

/-- Symbolically execute only the small, explicitly supported instruction
    vocabulary. Source block boundaries do not lose the actual stack aliases.
    A fresh read denotes its dynamic word; no load is evaluated twice. -/
private def step (s : Sim) (line : Line) : Option Sim := do
  let op := line.instruction.opcode
  if op == 0x5b then return s
  if 0x5f ≤ op && op ≤ 0x7f then
    return {s with stack := .lit (UInt256.ofNat line.instruction.pushedValue) :: s.stack}
  if 0x80 ≤ op && op ≤ 0x8f then
    let v ← s.stack[op.toNat-0x80]?
    return {s with stack := v :: s.stack}
  if 0x90 ≤ op && op ≤ 0x9f then
    let d := op.toNat-0x8f
    let a ← s.stack[0]?
    let b ← s.stack[d]?
    return {s with stack := (s.stack.set 0 b).set d a}
  if op == 0x50 then return {s with stack := (← s.stack.tail?)}
  let decoded ← EVM.Decode.opcodeOf op
  guard (decoded.availableInFork .Osaka)
  guard (decoded.popArity ≤ s.stack.length)
  let args := s.stack.take decoded.popArity
  let stack := s.stack.drop decoded.popArity
  if let some v := scalar op args then return {s with stack := v :: stack}
  if op == 0x51 then
    return ⟨.ref (.word line.pc) :: stack,s.events ++ [⟨line.pc,op,args⟩]⟩
  if op == 0x52 || op == 0x56 || op == 0x57 then
    return ⟨stack,s.events ++ [⟨line.pc,op,args⟩]⟩
  none

private def run (lines : Array Line) (stack : List Expr) : Option Sim :=
  lines.foldlM step ⟨stack,[]⟩

private def addParts (e a b : Expr) : Bool :=
  e == .binary 1 a b || e == .binary 1 b a

private def otherAdd (e a : Expr) : Option Expr :=
  match e with
  | .binary 1 x y => if x == a then some y else if y == a then some x else none
  | _ => none

private def remainder (e len : Expr) : Bool :=
  e == .binary 0x16 len (.lit 31) || e == .binary 0x16 (.lit 31) len

/-- A buffer base and its length must denote the same value on the last
    iteration and at loop exit. Merely comparing their syntax is unsound if
    that syntax contains the changing induction variable or a new read. -/
private def invariant (header : Nat) (index : Expr) : Expr → Bool
  | e@(.ref (.entry pc _)) => pc == header && e != index
  | .lit _ => true
  | .unary _ a => invariant header index a
  | .binary _ a b => invariant header index a && invariant header index b
  | .ternary _ a b c => invariant header index a && invariant header index b && invariant header index c
  | _ => false

private def exprAt (rows : Std.HashMap Nat Line) : Nat → Ref → Expr
  | 0,r => .ref r
  | n+1,r@(.word pc) =>
    match rows[pc]? with
    | none => .ref r
    | some line =>
      if 0x5f ≤ line.instruction.opcode && line.instruction.opcode ≤ 0x7f then
        .lit (UInt256.ofNat line.instruction.pushedValue)
      else (scalar line.instruction.opcode (line.inputs.map (exprAt rows n))).getD (.ref r)
  | _+1,r => .ref r

private structure Loop where
  pc : Nat
  testPC : Nat
  bodyPC : Nat
  backPC : Nat
  endPC : Nat

private def collect (pc : Nat) : Region → List Loop
  | .payloadCases _ r => collect pc r
  | .seq a b => collect pc a ++ collect (pc+a.size) b
  | .single k a => collect (pc+k.bytes+1) a
  | .diamond k w a b => collect (pc+k.bytes+1) a ++ collect (pc+k.bytes+1+a.size+w+3) b
  | .preLoop test k w body =>
    let branch := pc+1+instrBytes test+k.bytes
    let back := branch+1+body.size+w+1
    ⟨pc,branch,branch+1,back,back+1⟩ :: collect (branch+1) body
  | .postLoop _ body => collect (pc+1) body
  | _ => []

private def singleParent (parents : Array (List Nat)) (pc pred : Nat) : Bool :=
  (parents[pc]?.getD []).eraseDups == [pred]

private def boundedSlice (lines : Array Line) (first last : Nat) : Array Line :=
  lines.filter fun l => first ≤ l.pc && l.pc ≤ last

/-- The helper only accepts a syntactically checked word-copy loop and its
    guarded trailing-word read. Every interior entry is checked against the
    complete admitted CFG. A nearby opcode pattern alone is insufficient. -/
private def discover (lines : Array Line) (img : Graph.Image) (parents : Array (List Nat))
    (rows : Std.HashMap Nat Line) (loop : Loop) : Option (Nat × Nat) := do
  let entries := (parents[loop.pc]?.getD []).eraseDups
  guard (entries.contains loop.backPC)
  let [outside] := entries.filter (· != loop.backPC) | none
  let predecessor ← img.blocks.find? fun b => b.nextPC == loop.pc && b.lines.back?.any (·.pc == outside)
  -- This version needs the one physical fallthrough initializer. A jump into
  -- the header with a different stack, including an indirect entry, rejects it.
  let before ← rows[outside]?
  guard (outside+before.instruction.size == loop.pc && !SSA.boundaryAfter before.instruction)
  let initial := (List.range 32).map fun d => exprAt rows 16 (predecessor.exitStack.peek d)
  -- Equal initial SSA operands share a symbolic parameter. The back-edge
  -- check below must preserve every such alias, not merely matching ranges.
  let stack := initial.zipIdx.map fun (e,d) =>
    let first := ((initial.take (d+1)).findIdx? (· == e)).getD d
    Expr.ref (.entry loop.pc first)
  let header := boundedSlice lines loop.pc loop.testPC
  let condition ← run header stack
  let [test] := condition.events | none
  guard (test.pc == loop.testPC && test.opcode == 0x57)
  let [.lit dest,.unary 0x15 (.binary 0x10 index len)] := test.args | none
  guard (dest.toNat == loop.endPC)
  let .ref (.entry head depth) := index | none
  guard (head == loop.pc && initial[depth]? == some (.lit 0))
  guard (invariant loop.pc index len)
  let body := boundedSlice lines loop.bodyPC loop.backPC
  let copied ← run body condition.stack
  let [read,write,back] := copied.events | none
  guard (read.opcode == 0x51 && write.opcode == 0x52 && back.opcode == 0x56)
  let [src] := read.args | none
  let [dst,value] := write.args | none
  guard (value == .ref (.word read.pc) && back.args == [.lit (UInt256.ofNat loop.pc)])
  let sourceBase ← otherAdd src index
  let destinationBase ← otherAdd dst index
  guard (invariant loop.pc index sourceBase && invariant loop.pc index destinationBase)
  guard (copied.stack.length == stack.length)
  guard ((stack.zip copied.stack).all fun (old,new) =>
    if old == index then addParts new index (.lit 32) else new == old)
  -- Require a single linear entry at every interior physical instruction.
  -- The header's two predecessors and the exit jump are treated separately.
  let all := boundedSlice lines loop.pc loop.backPC
  for (prev,next) in all.toList.zip (all.toList.drop 1) do
    guard (prev.pc+prev.instruction.size == next.pc)
    guard (singleParent parents next.pc prev.pc)
  guard (singleParent parents loop.endPC loop.testPC)
  let mut s : Sim := ⟨condition.stack,[]⟩
  let mut previous := loop.testPC
  let mut cursor := loop.endPC
  let mut guarded := false
  let mut skip := 0
  -- A finite straight-line suffix is enough for ordinary ABI tail padding.
  -- Unknown control, effects or an additional entry cause a refusal.
  for _ in [:64] do
    let line ← rows[cursor]?
    guard (singleParent parents cursor previous)
    let next ← step s line
    let events := next.events.drop s.events.length
    for event in events do
      if event.opcode == 0x57 then
        guard (!guarded)
        let [.lit target,.unary 0x15 rem] := event.args | none
        guard (remainder rem len && line.pc+line.instruction.size < target.toNat)
        guarded := true
        skip := target.toNat
      else if event.opcode == 0x51 then
        guard (guarded && line.pc < skip)
        let [.binary 3 end_ rem] := event.args | none
        guard (remainder rem len && addParts end_ destinationBase len)
        return (write.pc,event.pc)
      else none
    previous := cursor
    cursor := cursor+line.instruction.size
    s := next
  none

/-- Recover a loop's last word, including modular destination addresses.
    This is reading metadata, not a new executable IR or a replacement for the
    fixed full-trace theorem. No contract selector, source PC or storage slot
    is used as a recognition key. Refused shapes retain their original reads. -/
def analyze (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan := none) : Plan := Id.run do
  let loops := collect 0 tree
  if loops.isEmpty then return {}
  let some rangePlan := ranges | return {}
  let body := IR.Body.compile (IR.Code.compile source) rangePlan.fork
  if !rangePlan.matchesBody body then return {}
  if lines.isEmpty || lines[0]?.any (·.pc != 0) then return {}
  let encoded : ByteArray := ⟨(lines.toList.flatMap (·.instruction.encode)).toArray⟩
  if encoded != source then return {}
  let some layout := tree.encode 0 | return {}
  if layout.ops != lines.map (·.instruction) then return {}
  let mut parents := Array.replicate source.size ([] : List Nat)
  for (next,pc) in rangePlan.edges.toList.zipIdx do
    for target in next do
      if target < parents.size then
        parents := parents.modify target fun old => if old.contains pc then old else pc::old
  let img := Graph.index source (lines.map (·.instruction)).toList
  -- The byte encoding alone would not detect forged SSA inputs or PCs.
  -- Rebind the actual physical source before trusting initializer aliases.
  if img.blocks.flatMap (·.lines) != lines then return {}
  let rows := Std.HashMap.ofList (lines.toList.map fun l => (l.pc,l))
  let mut plan : Plan := {}
  for loop in loops do
    if let some (write,read) := discover lines img parents rows loop then
      -- A shared physical site must not silently acquire two capture owners.
      if plan.captures[write]?.any (· != loop.pc) || plan.loads[read]?.any (· != loop.pc) then return {}
      plan := {loads := plan.loads.insert read loop.pc, captures := plan.captures.insert write loop.pc}
  return plan

end Decompiler.MemoryBuffer
