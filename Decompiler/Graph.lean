import Decompiler.SSA

/-! Joint discovery of CFG edges and abstract SSA block arguments. The worklist
    proposes dispatch cases; the DSL always retains the original dynamic fallback. -/
namespace Decompiler.Graph

open EvmSemantics SSA

abbrev Hints := Std.HashMap Nat (List Nat)
private abbrev Fact := Option (List Nat)
private def modulus := 2^256
private def cap := 8
private def tracked := 16

private def combine (xs ys : List Nat) : List Nat :=
  (xs ++ ys).eraseDups.mergeSort

private def join (a b : Fact) : Fact := do
  let all := combine (← a) (← b)
  guard (all.length ≤ cap)
  return all

private structure Frame where
  height : Option Nat
  top : Array Fact
  deriving BEq

private def Frame.merge (a b : Frame) : Frame :=
  ⟨if a.height == b.height then a.height else none,
   (List.range (max a.top.size b.top.size)).toArray.map fun i =>
     join (a.top[i]?.join) (b.top[i]?.join)⟩

private structure Block where
  pc : Nat
  nextPC : Nat
  lines : Array Line
  exitStack : Stack

private def blocks (ops : List Instr) : Std.HashMap Nat Block := Id.run do
  let mut all := {}
  let mut head := 0
  let mut pc := 0
  let mut names : Stack := ⟨0, 0, []⟩
  let mut lines := #[]
  for i in ops do
    if i.opcode == 0x5b && !lines.isEmpty then
      all := all.insert head ⟨head, pc, lines, names⟩
      head := pc
      names := ⟨pc, 0, []⟩
      lines := #[]
    let (line, next) := bind pc names i
    lines := lines.push line
    names := next
    pc := pc + i.size
    if boundaryAfter i then
      all := all.insert head ⟨head, pc, lines, names⟩
      head := pc
      names := ⟨pc, 0, []⟩
      lines := #[]
  if !lines.isEmpty then all := all.insert head ⟨head, pc, lines, names⟩
  return all

private def resultFact (line : Line) (value : Ref → Fact) (size : Nat) : Fact := do
  let i := line.instruction
  if 0x5f ≤ i.opcode && i.opcode ≤ 0x7f then return [i.pushedValue]
  if i.opcode == 0x58 then return [line.pc]
  if i.opcode == 0x38 then return [size]
  let a :: rest := line.inputs | none
  let xs ← value a
  if i.opcode == 0x15 then return (xs.map fun x => if x == 0 then 1 else 0).eraseDups
  let [b] := rest | none
  let ys ← value b
  let f : Nat → Nat → Nat ← match i.opcode with
    | 0x01 => some fun x y => (x+y) % modulus
    | 0x02 => some fun x y => (x*y) % modulus
    | 0x03 => some fun x y => (modulus+x-y) % modulus
    | 0x10 => some fun x y => if x < y then 1 else 0
    | 0x14 => some fun x y => if x == y then 1 else 0
    | 0x16 => some (· &&& ·)
    | _ => none
  let zs := (xs.flatMap (fun x => ys.map (f x))).eraseDups
  guard (zs.length ≤ cap)
  return zs

private def lookup (frame : Frame) (locals : Std.HashMap Nat (List Nat)) : Ref → Fact
  | .entry _ depth => frame.top[depth]?.join
  | .word pc => locals[pc]?

private structure Exit where
  frame : Frame
  target : Fact
  condition : Fact

private def evaluate (b : Block) (entry : Frame) (size : Nat) : Option Exit := Id.run do
  let mut locals : Std.HashMap Nat (List Nat) := {}
  let mut height := entry.height
  for line in b.lines do
    let some o := EVM.Decode.opcodeOf line.instruction.opcode | return none
    if !o.availableInFork .Osaka then return none
    if let some h := height then
      if h < o.popArity || h - o.popArity + o.pushArity > 1024 then return none
      height := some (h - o.popArity + o.pushArity)
    if let some (.word pc) := line.output then
      if let some vs := resultFact line (lookup entry locals) size then locals := locals.insert pc vs
  let value := lookup entry locals
  let some last := b.lines.back? | return none
  let top := (List.range (min (height.getD tracked) tracked)).toArray.map fun i =>
    value (b.exitStack.peek i)
  return some ⟨⟨height, top⟩, last.inputs[0]?.bind value, last.inputs[1]?.bind value⟩

private structure Work where
  frames : Std.HashMap Nat Frame := {}
  pending : List Nat := []
  queued : Std.HashSet Nat := {}
  hints : Hints := {}

private def propagate (w : Work) (to : Nat) (f : Frame) : Work := Id.run do
  let merged := w.frames[to]?.map (·.merge f) |>.getD f
  if w.frames[to]? == some merged then return w
  let w := {w with frames := w.frames.insert to merged}
  if w.queued.contains to then return w
  return {w with pending := to :: w.pending, queued := w.queued.insert to}

private def transfer (all : Std.HashMap Nat Block) (size : Nat) (w : Work) (pc : Nat) : Work := Id.run do
  let some b := all[pc]? | return w
  let some f := w.frames[pc]? | return w
  let some out := evaluate b f size | return w
  let some last := b.lines.back? | return w
  let op := last.instruction.opcode
  let mut w := w
  if op == 0x56 || op == 0x57 then
    if op == 0x56 || out.condition.any (·.any (· != 0)) || out.condition.isNone then
      let known := (out.target.getD []).filter fun dst =>
        (all[dst]?.bind (·.lines[0]?)).any (·.instruction.opcode == 0x5b)
      let targets := (combine (w.hints.getD last.pc []) known).take cap
      w := { w with hints := w.hints.insert last.pc targets }
      for dst in targets do w := propagate w dst out.frame
    if op == 0x57 && (out.condition.isNone || out.condition.any (·.contains 0)) then
      if all.contains b.nextPC then w := propagate w b.nextPC out.frame
  else if !boundaryAfter last.instruction && all.contains b.nextPC then
    w := propagate w b.nextPC out.frame
  return w

/-- Bounded discovery changes precision only. Saturation, unvisited paths and
    exhausted fuel cannot authorize removal of the residual jump. -/
def discover (ops : List Instr) : Hints := Id.run do
  let all := blocks ops
  let size := codeSize ops
  let mut w := propagate {} 0 ⟨some 0, #[]⟩
  for _ in [:16 * all.size + 1] do
    match w.pending with
    | [] => break
    | pc :: tail =>
      w := transfer all size {w with pending := tail, queued := w.queued.erase pc} pc
  return w.hints

end Decompiler.Graph
