import Decompiler.SSA
import Decompiler.Graph.Alias
import Decompiler.Dispatch

namespace Decompiler.Graph

open EvmSemantics SSA

abbrev Hints := Std.HashMap Nat (List Nat)
private def tracked := 16

structure Block where
  pc : Nat
  nextPC : Nat
  lines : Array Line
  exitStack : Stack

structure Image where
  code : ByteArray
  ops : Array Instr
  offsets : Array Nat
  index : Std.HashMap Nat Nat
  blocks : Array Block
  blockIndex : Std.HashMap Nat Nat
  labels : Std.HashSet Nat
  sortedLabels : Array Nat

def indexAt (start : Nat) (code : ByteArray) (ops : List Instr) : Image := Id.run do
  let mut heads : Std.HashMap Nat Nat := {}
  let mut all := #[]
  let mut head := start
  let mut pc := start
  let mut names : Stack := ⟨start,0,[]⟩
  let mut lines := #[]
  let mut offsets := #[]
  let mut positions : Std.HashMap Nat Nat := {}
  let mut labels : Std.HashSet Nat := {}
  let mut sortedLabels := #[]
  for i in ops do
    positions := positions.insert pc offsets.size
    offsets := offsets.push pc
    if i.opcode == 0x5b then
      labels := labels.insert pc
      sortedLabels := sortedLabels.push pc
      if !lines.isEmpty then
        heads := heads.insert head all.size
        all := all.push ⟨head,pc,lines,names⟩
        head := pc
        names := ⟨pc,0,[]⟩
        lines := #[]
    let (line, next) := bind pc names i
    lines := lines.push line
    names := next
    pc := pc+i.size
    if boundaryAfter i then
      heads := heads.insert head all.size
      all := all.push ⟨head,pc,lines,names⟩
      head := pc
      names := ⟨pc,0,[]⟩
      lines := #[]
  if !lines.isEmpty then
    heads := heads.insert head all.size
    all := all.push ⟨head,pc,lines,names⟩
  return ⟨code,ops.toArray,offsets.push pc,positions.insert pc offsets.size,all,heads,labels,sortedLabels⟩

def index (code : ByteArray) (ops : List Instr) : Image := indexAt 0 code ops

structure Frame where
  height : Option Nat
  top : Array Words
  heap : Heap := {}
  aliases : Aliases Nat := {}
  deriving BEq

private def combine (a b : Words) : Words := if a == b then a else a.join b

private def Frame.merge (a b : Frame) (widen : Bool) : Frame :=
  ⟨if a.height == b.height then a.height else none,
   (List.range (max a.top.size b.top.size)).toArray.map (fun i =>
      (if widen then Words.widen else combine) (a.top[i]?.getD .any) (b.top[i]?.getD .any)), a.heap.merge b.heap,a.aliases.merge b.aliases⟩

/-- Block copies distinguish stack heights and singleton continuation addresses.
    Once a site exhausts its context budget, new arrivals share an open context. -/
structure Context where
  height : Option Nat
  continuations : List (Nat × Nat)
  deriving BEq, Hashable, Repr, Inhabited

private def Frame.context (f : Frame) (labels : Std.HashSet Nat) : Context :=
  ⟨f.height, f.top.toList.zipIdx.filterMap fun (v,depth) => do
    let dest ← v.exactly
    guard (labels.contains dest)
    return (depth,dest)⟩

abbrev Key := Nat × Option Context

private def lookup (entry : Frame) (locals : Std.HashMap Nat Words) : Ref → Words
  | .entry _ depth => entry.top[depth]?.getD .any
  | .word pc => locals.getD pc .any

private def result (l : Line) (args : List Words) (heap : Heap) (size : Nat) : Words :=
  let i := l.instruction
  if 0x5f ≤ i.opcode && i.opcode ≤ 0x7f then .one i.pushedValue
  else if i.opcode == 0x58 then .one l.pc
  else if i.opcode == 0x38 then .one size
  else if [0x20,0x51,0x54,0x5c].contains i.opcode then heap.read i.opcode args
  else Words.transfer i.opcode args

private structure Exit where
  onTrue : Frame
  onFalse : Frame
  destination : Words
  condition : Words
  stackGuard : StackGuard
  revertData : Option (List UInt8)

/-- Restrict aliases of a condition, its ISZERO operand, or an equality against
    a literal separately along the two outgoing edges. -/
private def restrict (v : Words) (yes : Bool) : Words :=
  if !yes then .one 0 else match v with
  | .finite xs => .finite (xs.filter (· != 0))
  | _ => .interval (max 1 v.bounds.1) v.bounds.2

private def evaluate (image : Image) (b : Block) (entry : Frame) : Option Exit := Id.run do
  let mut locals : Std.HashMap Nat Words := {}
  let mut tests : Std.HashMap Nat (Ref × Bool × Option Nat) := {}
  let mut names : Std.HashMap Nat (Address Ref) := {}
  let mut aliases := entry.aliases.translate (·.mapM (fun d => some (Ref.entry b.pc d)))
  let mut height := entry.height
  let mut heap := entry.heap
  for line in b.lines do
    let some o := EVM.Decode.opcodeOf line.instruction.opcode | return none
    if !o.availableInFork .Osaka then return none
    if let some h := height then
      if h < o.popArity || h-o.popArity+o.pushArity > 1024 then return none
      height := some (h-o.popArity+o.pushArity)
    let opc := line.instruction.opcode
    let args := line.inputs.map (lookup entry locals)
    let name (r : Ref) := match r with
      | .word pc => names.getD pc (.variable r)
      | _ => .variable r
    let addr (i : Nat) := line.inputs[i]?.map fun r =>
      ((args[i]?.bind Words.exactly).map Address.literal).getD (name r)
    if let some (.word pc) := line.output then
      let value := result line args heap image.code.size
      let word := if value == .any then ((addr 0).map fun k => aliases.read opc k).getD .any else value
      match opc,line.inputs with
      | 0x30,_ | 0x32,_ | 0x33,_ | 0x34,_ | 0x36,_ => names := names.insert pc (.environment opc)
      | 0x35,_ =>
        if let some at_ := args[0]?.bind Words.exactly then names := names.insert pc (.calldata at_)
      | 0x01,[a,b] | 0x03,[a,b] =>
        if let some k := args[1]?.bind Words.exactly then
          names := names.insert pc ((name a).add (if opc == 1 then k else UInt256.size-k))
        else if opc == 1 then
          if let some k := args[0]?.bind Words.exactly then names := names.insert pc ((name b).add k)
      | _,_ => pure ()
      if word != .any then locals := locals.insert pc word
      if opc == 0x15 then
        if let [r] := line.inputs then tests := tests.insert pc (r,false,none)
      if opc == 0x14 then
        if let [a,b] := line.inputs then
          if let some n := (lookup entry locals b).exactly then tests := tests.insert pc (a,true,some n)
          else if let some n := (lookup entry locals a).exactly then tests := tests.insert pc (b,true,some n)
    aliases := aliases.write opc addr args
    heap := heap.step opc args image.code
  let value := lookup entry locals
  let some last := b.lines.back? | return none
  let condition := last.inputs[1]?
  let paramRefs := (List.range (min (height.getD tracked) tracked)).toArray.map (b.exitStack.peek ·)
  let outward := aliases.translate fun key => Id.run do
    if let some stable := key.mapM (fun _ => (none : Option Nat)) then return some stable
    for (r,d) in paramRefs.toList.zipIdx do
      let k := match r with | .word pc => names.getD pc (.variable r) | _ => .variable r
      if k == key then return some (.variable d)
    return key.mapM (fun r => paramRefs.toList.idxOf? r)
  let makeFrame (taken : Bool) : Frame := ⟨height, paramRefs.map (fun r => Id.run do
    let v := value r
    if condition == some r then return restrict v taken
    if let some (.word pc) := condition then
      if let some (ref, same, literal) := tests[pc]? then
        if r == ref then
          if let some x := literal then
            if taken then return .one x
            if let .finite xs := v then return .finite (xs.filter (· != x))
          else return restrict v (taken == same)
    return v), heap,outward⟩
  let normal : Frame := ⟨height,paramRefs.map value,heap,outward⟩
  let prior := last.inputs.map value ++ normal.top.toList
  let slots := prior.zipIdx.filterMap fun (v,i) => do
    let d ← v.exactly
    guard (image.labels.contains d)
    return (i,d)
  let stackGuard := ⟨height.map (·+last.inputs.length),slots.take 4⟩
  let revertData : Option (List UInt8) := do
    guard (last.instruction.opcode == 0xfd)
    let len ← (value (← last.inputs[1]?)).exactly
    if len == 0 then return []
    let addr ← (value (← last.inputs[0]?)).exactly
    heap.slice? addr len
  return some ⟨if last.instruction.opcode == 0x57 then makeFrame true else normal,
    if last.instruction.opcode == 0x57 then makeFrame false else normal,
    (last.inputs[0]?.map value).getD .any, (condition.map value).getD .any,stackGuard,revertData⟩

structure Analysis where
  image : Image
  hints : Hints := {}
  worklistDrained : Bool := true
  guards : Std.HashMap Nat (List DispatchArm) := {}
  payloads : Std.HashMap Nat (List (List UInt8)) := {}

private structure Work where
  frames : Std.HashMap Key Frame := {}
  pending : List Key := []
  queued : Std.HashSet Key := {}
  contexts : Std.HashMap Nat Nat := {}
  updates : Std.HashMap Key Nat := {}
  hints : Hints := {}
  guards : Std.HashMap Nat (List DispatchArm) := {}
  payloads : Std.HashMap Nat (List (List UInt8)) := {}

private def propagate (img : Image) (w : Work) (pc : Nat) (frame : Frame) (backEdge : Bool := false) : Work := Id.run do
  if !img.blockIndex.contains pc then return w
  let tag := (pc,some (frame.context img.labels))
  let count := w.contexts.getD pc 0
  let key := if count < 8 || w.frames.contains tag then tag else (pc,none)
  let existing := w.frames[key]?
  let updates := w.updates.getD key 0
  let merged := existing.map (·.merge frame (backEdge && updates ≥ 3)) |>.getD frame
  if existing == some merged then return w
  let contexts := if existing.isNone then w.contexts.insert pc (count+1) else w.contexts
  let w := {w with frames := w.frames.insert key merged, contexts, updates := w.updates.insert key (updates+1)}
  if w.queued.contains key then return w
  return {w with pending := key :: w.pending, queued := w.queued.insert key}

private def union (a b : List Nat) := (a++b).eraseDups.mergeSort.take 16

private def remember (arms : List DispatchArm) (g : StackGuard) (targets : List Nat) : List DispatchArm :=
  if arms.any (·.guard == g) then
    arms.map fun a => if a.guard == g then {a with targets := union a.targets targets} else a
  else if arms.length < 8 then arms ++ [⟨g,targets⟩] else arms

def Analysis.dispatch (a : Analysis) (pc : Nat) : DispatchInfo :=
  ⟨a.hints.getD pc [],a.guards.getD pc []⟩

private def targetChoices (img : Image) (word : Words) : List Nat := Id.run do
  match word with
  | .any => return []
  | .finite vs => return vs.filter img.labels.contains
  | _ =>
    let mut choices := []
    let (low,high) := word.bounds
    let mut lo := 0
    let mut hi := img.sortedLabels.size
    for _ in [:hi.log2+2] do
      if lo ≥ hi then break
      let mid := (lo+hi)/2
      if img.sortedLabels[mid]! < low then lo := mid+1 else hi := mid
    for j in [lo:min img.sortedLabels.size (lo+512)] do
      let pc := img.sortedLabels[j]!
      if pc > high then break
      if word.accepts pc then
        choices := pc :: choices
        if choices.length ≥ 16 then break
    return choices.reverse

private def transfer (img : Image) (w : Work) (key : Key) : Work := Id.run do
  let some b := img.blockIndex[key.1]?.bind (img.blocks[·]?) | return w
  let some entry := w.frames[key]? | return w
  let some out := evaluate img b entry | return w
  let some last := b.lines.back? | return w
  let opc := last.instruction.opcode
  let mut w := w
  if let some bs := out.revertData then
    let prior := w.payloads.getD last.pc []
    if !bs.isEmpty && prior.length < 4 && !prior.contains bs then
      w := {w with payloads := w.payloads.insert last.pc (bs :: prior)}
  if opc == 0x56 || opc == 0x57 then
    if opc == 0x56 || out.condition.mayNonzero then
      let targets := targetChoices img out.destination
      w := {w with
        hints := w.hints.insert last.pc (union (w.hints.getD last.pc []) targets)
        guards := w.guards.insert last.pc (remember (w.guards.getD last.pc []) out.stackGuard targets)}
      for dst in targets do w := propagate img w dst out.onTrue (dst ≤ b.pc)
    if opc == 0x57 && out.condition.mayZero then w := propagate img w b.nextPC out.onFalse
  else if !boundaryAfter last.instruction then w := propagate img w b.nextPC out.onTrue
  return w

def analyzeWithFuel (img : Image) (fuel : Nat) : Analysis := Id.run do
  -- Fresh-frame facts only propose candidates. Arbitrary entry states keep the
  -- checked operand and buffer alternatives in the installed DSL.
  let mut w := propagate img {} 0 ⟨some 0, #[], {zeroFrom := some 0}, {}⟩
  for _ in [:fuel] do
    let key :: rest := w.pending | break
    w := transfer img {w with pending := rest, queued := w.queued.erase key} key
  return ⟨img,w.hints,w.pending.isEmpty,w.guards,w.payloads⟩

def analyze (img : Image) : Analysis := analyzeWithFuel img (64*img.blocks.size+1)

def discover (ops : List Instr) : Hints :=
  let code : ByteArray := ⟨(ops.flatMap Instr.encode).toArray⟩
  (analyze (index code ops)).hints

end Decompiler.Graph
