import Decompiler.Graph.Flow
import Decompiler.Memory.Text
import Decompiler.Region
import Decompiler.Simplify
import Decompiler.Opcode
import Decompiler.Phi
import Decompiler.Payload
import Decompiler.Reading.WordSources
import Decompiler.BlockArguments
import Decompiler.Reading.Destinations

namespace Decompiler.Projection

open EvmSemantics SSA

def stackMove (op : UInt8) : Bool := op == 0x50 || (0x80 ≤ op && op ≤ 0x9f)
def literal (op : UInt8) : Bool := 0x5f ≤ op && op ≤ 0x7f

private def pureWord (op : UInt8) :=
  (Word.unary op).isSome || (Word.binary op).isSome || op == 0x08 || op == 0x09

private def environment (op : UInt8) : Option String :=
  match op with
  | 0x30 => some "address(this)"
  | 0x32 => some "tx.origin"
  | 0x33 => some "msg.sender"
  | 0x34 => some "msg.value"
  | 0x36 => some "evm.calldatasize()"
  | _ => none

structure Incoming where
  source : Nat
  stack : Stack

structure View where
  memoryMode : IR.MemoryMode := .concrete
  memoryWriters : Std.HashSet Nat := {}
  rows : Std.HashMap Nat Line := {}
  names : Std.HashMap Ref String := {}
  escapingParams : Std.HashSet Ref := {}
  incoming : Std.HashMap Nat (Array Incoming) := {}
  jumpStacks : Std.HashMap Nat Stack := {}
  live : Std.HashSet Ref := {}
  depths : Std.HashMap Nat (List Nat) := {}
  uses : Std.HashMap Ref Nat := {}
  values : Std.HashMap Nat (Expr × Nat) := {}
  locals : Std.HashMap Nat Expr := {}
  sourceLabels : Bool := true
  edgeMoves : Bool := false
  formalInputs : Bool := false
  nextValue : Nat := 1
  selected : Option (Nat × List Nat) := none
  assigned : Option Nat := none
  arrival : Option (Nat × Nat) := none
  arguments : Std.HashMap Nat Expr := {}
  sources : Std.HashMap Ref Expr := {}
  bindings : Std.HashMap Ref Expr := {}
  owners : Std.HashMap Nat Nat := {}
  blockEnds : Std.HashMap Nat Nat := {}
  inputAliases : Std.HashMap (Nat × Nat) Ref := {}
  allLive : Bool := false
  payloadCases : Std.HashMap Nat (List (List UInt8)) := {}

def expr (v : View) (r : Ref) : Expr :=
  match r with
  | .word pc => (v.values[pc]?.map (·.1)).getD (.ref r)
  | .entry .. => .ref r

private def predecessors (img : Graph.Image) (cases : Std.HashMap Nat (List Nat)) :
    Std.HashMap Nat (Array Incoming) := Id.run do
  let mut result : Std.HashMap Nat (Array Incoming) := {}
  for b in img.blocks do
    let some last := b.lines.back? | continue
    let op := last.instruction.opcode
    let mut targets := []
    if op == 0x56 || op == 0x57 then
      if let some (_,d) := b.literal? then
        if img.labels.contains d then targets := [d]
      else targets := (cases.getD last.pc []).filter img.labels.contains
    if op == 0x57 || !boundaryAfter last.instruction then
      if img.blockIndex.contains b.nextPC then targets := b.nextPC :: targets
    for d in targets.eraseDups do
      result := result.insert d ((result.getD d #[]).push ⟨last.pc,b.exitStack⟩)
  return result

/-- Trace demanded words backward through their producers and the incoming
    stack arguments. Omitted/unlisted predecessors still use the actual stack. -/
private def demand (v : View) (lines : Array Line) (discharged : Std.HashSet Nat) : View := Id.run do
  let mut work := []
  for l in lines do
    let op := l.instruction.opcode
    if !stackMove op && !literal op && !pureWord op && (environment op).isNone then
      work := (if discharged.contains l.pc then l.inputs.drop 1 else l.inputs) ++ work
  let mut v := v
  for _ in [:64*lines.size+1024] do
    let r :: rest := work | return v
    work := rest
    v := {v with uses := v.uses.insert r (v.uses.getD r 0 + 1)}
    if v.live.contains r then continue
    v := {v with live := v.live.insert r}
    match r with
    | .word pc =>
      if let some line := v.rows[pc]? then
        if pureWord line.instruction.opcode then work := line.inputs ++ work
    | .entry pc d =>
      if d < 1024 then
        v := {v with depths := v.depths.insert pc (d :: v.depths.getD pc [])}
        let entries := v.incoming.getD pc #[]
        if entries.size > 128 then v := {v with allLive := true}
        for incoming in entries.extract 0 128 do
          let arg := incoming.stack.peek d
          if arg matches .word _ then work := arg :: work
  return {v with allLive := v.allLive || !work.isEmpty}

/-- A word relayed through many block entries first leaves its defining block
    in the finite, explicit stack prefix. Keep those definitions and their
    local dependencies available without following stack-shifting cycles. -/
private def keepExportedWords (img : Graph.Image) (live : Std.HashSet Ref) : Std.HashSet Ref := Id.run do
  let mut needed := live
  for block in img.blocks do
    let some last := block.lines.back? | continue
    if SSA.boundaryAfter last.instruction && ![0x56,0x57].contains last.instruction.opcode then continue
    for r in block.exitStack.words do
      if r matches .word _ then needed := needed.insert r
    for line in block.lines.reverse do
      if pureWord line.instruction.opcode && needed.contains (.word line.pc) then
        for r in line.inputs do
          if r matches .word _ then needed := needed.insert r
  return needed

private def Expr.entryRefs : Expr → List Ref
  | .ref r@(.entry ..) => [r]
  | .ref _ | .lit _ => []
  | .unary _ a => Expr.entryRefs a
  | .binary _ a b => Expr.entryRefs a ++ Expr.entryRefs b
  | .ternary _ a b c => Expr.entryRefs a ++ Expr.entryRefs b ++ Expr.entryRefs c

/-- Source entries that a later block can read after local substitutions have
    gone out of scope. Terminal blocks export no words. -/
private def escaping (v : View) (img : Graph.Image) : Std.HashSet Ref := Id.run do
  let mut used := {}
  for b in img.blocks do
    let some last := b.lines.back? | continue
    if SSA.boundaryAfter last.instruction && ![0x56,0x57].contains last.instruction.opcode then continue
    for d in v.depths.getD b.pc [] do
      if b.exitStack.skipped ≤ d then used := used.insert (Ref.entry b.pc d)
    for ref in b.exitStack.words do
      for input in Expr.entryRefs (expr v ref) do used := used.insert input
  return used

def build (tree : Region) (lines : Array Line) (placed : Graph.Hints := {})
    (discharged : Std.HashSet Nat := {}) (mode : IR.MemoryMode := .concrete) : View := Id.run do
  let code := lines.map (·.instruction)
  let start := (lines[0]?.map (·.pc)).getD 0
  let img := Graph.indexAt start ⟨(code.toList.flatMap Instr.encode).toArray⟩ code.toList
  let cases := Std.HashMap.ofList (((tree.encode start).map (·.dispatch.toList) |>.getD []).map fun (pc,d) => (pc,d.targets))
  let cases := placed.fold (fun acc pc xs => acc.insert pc ((acc.getD pc [] ++ xs).eraseDups)) cases
  let mut v : View := {memoryMode := mode, memoryWriters := mode.writers, incoming := predecessors img cases, payloadCases := Std.HashMap.ofList tree.payloads}
  for b in img.blocks do
    v := {v with blockEnds := v.blockEnds.insert b.pc b.nextPC}
    if let some last := b.lines.back? then
      if [0x56,0x57].contains last.instruction.opcode then
        v := {v with jumpStacks := v.jumpStacks.insert last.pc b.exitStack}
    for l in b.lines do v := {v with owners := v.owners.insert l.pc b.pc}
  for line in lines do v := {v with rows := v.rows.insert line.pc line}
  v := demand v lines discharged
  v := {v with live := keepExportedWords img v.live}
  let mut owner := none
  let mut inputNames : Std.HashMap Nat Ref := {}
  for l in lines do
    let opc := l.instruction.opcode
    let block := v.owners[l.pc]?
    if block.isNone || block != owner then inputNames := {}
    owner := block
    let rule := mode.ruleAt l.pc
    for operand in rule.bytes.getD [] do
      if let .input p := operand then
        if let some r := inputNames[p]? then v := {v with inputAliases := v.inputAliases.insert (l.pc,p) r}
    inputNames := rule.recordInput l.inputs inputNames
    if pureWord opc || opc == 0x51 then
      if let some w := rule.word then
        if let .literal n := w then v := {v with values := v.values.insert l.pc (.lit n,1)}
        continue
    if literal opc then
      v := {v with values := v.values.insert l.pc (.lit (UInt256.ofNat l.instruction.pushedValue),1)}
    else if pureWord opc && (v.allLive || v.live.contains (.word l.pc)) then
      let args := l.inputs.map (expr v)
      let cost := 1 + l.inputs.foldl (fun n r => n + match r with
        | .word pc => (v.values[pc]?.map (·.2)).getD 1
        | _ => 1) 0
      let e := match args with
        | [a] => (Expr.reduceUnary opc a).val
        | [a,b] => (Expr.reduceBinary opc a b).val
        | [a,b,c] => Expr.foldTernary opc a b c
        | _ => Expr.ref (.word l.pc)
      if let .lit _ := e then v := {v with values := v.values.insert l.pc (e,1)}
      else if !v.allLive && cost ≤ 12 && v.uses.getD (.word l.pc) 0 ≤ 1 then
        v := {v with values := v.values.insert l.pc (e,cost)}
      else v := {v with locals := v.locals.insert l.pc e}
  return {v with escapingParams := escaping v img}

/-- Name block arguments from actual operand uses. Conflicting roles keep
    their source name. Number equal roles in physical order across the image. -/
def View.withReadingNames (v : View) (lines : Array Line) : View := Id.run do
  let mut roles : Std.HashMap Ref (Option String) := {}
  let add (roles : Std.HashMap Ref (Option String)) (r : Option Ref) (name : String) := Id.run do
    let some ref@(.entry ..) := r | return roles
    if let some previous := roles[ref]? then
      return if previous == some name then roles else roles.insert ref none
    return roles.insert ref (some name)
  for row in lines do
    let opc := row.instruction.opcode
    let a := row.inputs[0]?
    if opc == 0xf3 || opc == 0xfd then
      let role := if opc == 0xf3 then "return" else "revert"
      roles := add roles a (role ++ "Offset")
      roles := add roles row.inputs[1]? (role ++ "Size")
      if let some (Ref.word producer) := row.inputs[1]? then
        if let some sub := v.rows[producer]? then
          -- RETURN(base, SUB(end, base)) names the exclusive end offset.
          if sub.instruction.opcode == 0x03 && a.isSome && sub.inputs[1]? == a then
            roles := add roles sub.inputs[0]? (role ++ "End")
    else if opc == 0x56 || opc == 0x57 then roles := add roles a "jumpTarget"
    else if [0x51,0x52,0x53].contains opc then roles := add roles a "memoryOffset"
    else if opc == 0x54 || opc == 0x55 then roles := add roles a "storageKey"
  let mut names := {}
  let mut next : Std.HashMap String Nat := {}
  for row in lines do
    for depth in (v.depths.getD row.pc []).mergeSort do
      let ref := Ref.entry row.pc depth
      let incoming := v.incoming.getD row.pc #[]
      let merge := incoming[0]?.any fun e =>
        incoming.any (fun other => expr v (other.stack.peek depth) != expr v (e.stack.peek depth))
      let name := (roles[ref]?).join <|> (if merge || !v.escapingParams.contains ref then some "local" else none)
      if let some stem := name then
        let i := next.getD stem 0 + 1
        next := next.insert stem i
        names := names.insert ref (if i == 1 && stem != "local" then stem else stem ++ toString i)
  return {v with names}

def entryParam (v : View) (pc d : Nat) : String :=
  if v.edgeMoves || v.formalInputs then (BlockArguments.Parameter.mk (.block pc) d).mark else s!"in@{pc}[{d}]"

def opcodeParam (v : View) (pc d : Nat) : String :=
  if v.edgeMoves || v.formalInputs then (BlockArguments.Parameter.mk (.instruction pc) d).mark else s!"stack@{pc}[{d}]"

def refName (v : View) : Ref → String
  | r@(.entry b d) => v.names.getD r (entryParam v b d)
  | .word pc => Id.run do
    if let some w := (v.memoryMode.ruleAt pc).word then
      unless w matches .argument _ do return w.text
    return ((v.rows[pc]?).bind fun l => environment l.instruction.opcode).getD s!"v{pc}"

private def numeral (v : UInt256) : String :=
  if v.toNat < 10 then toString v.toNat else "0x" ++ (String.ofList (Nat.toDigits 16 v.toNat)).toLower

private def printExpr (v : View) : Expr → String
  | .ref r => refName v r
  | .lit n => numeral n
  | .unary op a =>
    if op == 0x15 then "iszero(" ++ printExpr v a ++ ")"
    else (instrName ⟨op,[]⟩).toLower ++ "(" ++ printExpr v a ++ ")"
  | .binary op a b =>
    let x := printExpr v a
    let y := printExpr v b
    let infixOp : Option String := match op with
      | 0x01 => some "+" | 0x02 => some "*" | 0x03 => some "-"
      | 0x10 => some "<" | 0x11 => some ">" | 0x14 => some "=="
      | 0x16 => some "&" | 0x17 => some "|" | 0x18 => some "^"
      | _ => none
    match infixOp with
    | some sym => "(" ++ x ++ " " ++ sym ++ " " ++ y ++ ")"
    | none => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++ x ++ ", " ++ y ++ ")"
  | .ternary op a b c => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++
      String.intercalate ", " [printExpr v a,printExpr v b,printExpr v c] ++ ")"

/-- Pin a pure producer only if an occurrence actually needs to refer to its
    result later. Loads and CALLs already have one source-addressed binding. -/
def View.pinWord (v : View) (pc : Nat) : View :=
  match v.values[pc]? with
  | some (.lit _,_) | none => v
  | some (e,_) => {v with values := v.values.erase pc,locals := v.locals.insert pc e}

def View.sourceExpr (v : View) : Reading.Operand.WordSource → Option Expr
  | .literal w => some (.lit w)
  | .producer pc => do
    if let some (e,_) := v.values[pc]? then
      if e matches .lit _ then return e
      failure
    let row ← v.rows[pc]?
    guard (row.output == some (.word pc) && (!pureWord row.instruction.opcode || v.locals.contains pc))
    return .ref (.word pc)

private def boundExpr (v : View) (e : Expr) :=
  if v.bindings.isEmpty then e else e.substitute (v.bindings[·]?)

def formatExpr (v : View) (e : Expr) : String := printExpr v (boundExpr v e)

private def reusable (start stop : Nat) : Expr → Nat
  | .ref (.entry b _) => if start == b then 100 else 1
  | .ref (.word pc) => if start ≤ pc && pc < stop then 100 else 1
  | .lit _ => 1
  | .unary _ a => 1+reusable start stop a
  | .binary _ a b => 1+reusable start stop a+reusable start stop b
  | .ternary _ a b c => 1+reusable start stop a+reusable start stop b+reusable start stop c

def View.generic (v : View) : View := {v with bindings := {},arrival := none, arguments := {}, sources := {}, selected := none, assigned := none}

/-- A placed, guarded destination may be absent from the discovery hints.
    Both jump opcodes have a single post-pop stack on all successful targets. -/
def View.edge? (v : View) (dest pred : Nat) : Option Incoming :=
  (v.incoming.getD dest #[]).find? (·.source == pred) <|> do
    guard ((v.rows[dest]?).any (·.instruction.opcode == 0x5b))
    return ⟨pred,← v.jumpStacks[pred]?⟩

/-- Existing, unique predecessor for this *occurrence*. A reference in the new
    block may be redefined before use, so such an argument must be bound at
    entry. Joins, public labels and loop headers start with generic arguments. -/
def View.atEdge (v : View) (pc : Nat) (source : Option Nat) : View := Id.run do
  let some pred := source | return v.generic
  let some incoming := v.edge? pc pred |
    if (v.owners[pred]?).any (fun owner => v.owners[pc]? == some owner) then return v else return v.generic
  let stop := v.blockEnds.getD pc pc
  let live := v.depths.getD pc []
  let limit := min 64 (max 24 (live.foldl max 0 + 1))
  let mut replacements := {}
  let mut arguments := {}
  for d in [:limit] do
    let r := SSA.Ref.entry pc d
    let value := boundExpr v (expr v (incoming.stack.peek d))
    if live.contains d then arguments := arguments.insert d value
    -- A local carried into other blocks still needs a visible definition
    -- when a join clears the current occurrence's substitutions.
    if v.names.contains r && v.escapingParams.contains r then continue
    let cost := reusable pc stop value
    if cost == 1 || (cost ≤ 5 && v.uses.getD r 0 ≤ 1) then
      replacements := replacements.insert r value
  return {v.generic with arrival := some (pred,pc), arguments, bindings := replacements}

/-- Only specialize an inlined occurrence when every returning edge supplies
    the same expression. Public entries continue to accept the physical stack. -/
def View.atOrigins (v : View) (pc : Nat) : Origins → View
  | .known [pred] => v.atEdge pc (some pred)
  | .known (a::b::rest) => Id.run do
    let pcs := a::b::rest
    let some edges := pcs.mapM (v.edge? pc) | return v.generic
    let v := v.generic
    let mut bindings := {}
    for d in v.depths.getD pc [] do
      if v.names.contains (Ref.entry pc d) && v.escapingParams.contains (.entry pc d) then continue
      let some rhs := SSA.common? (edges.map fun edge => expr v (edge.stack.peek d)) | continue
      if reusable pc (v.blockEnds.getD pc pc) rhs.val == 1 then
        bindings := bindings.insert (.entry pc d) rhs.val
    return {v with selected := some (pc,pcs),bindings}
  | _ => v.generic

/-- Sparse additional demands come from the selected structured listing.
    Chase another physical edge only for values the reader actually sees. -/
def View.demandArguments (v : View) (params : Std.HashSet BlockArguments.Parameter) : Option View := Id.run do
  let incoming := params.toList.filterMap fun p => match p.point with
    | .block pc => some (pc,p.slot)
    | _ => none
  let mut v := v
  let mut changed := false
  for (pc,slot) in incoming.mergeSort (fun a b => decide (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2)) do
    if slot ≥ 1024 || v.owners[pc]? != some pc then continue
    let ref := Ref.entry pc slot
    let ds := v.depths.getD pc []
    if !ds.contains slot then
      v := {v with depths := v.depths.insert pc (slot::ds)}
      changed := true
    if !v.names.contains ref then
      v := {v with
        names := v.names.insert ref s!"value{v.nextValue}"
        escapingParams := v.escapingParams.insert ref
        nextValue := v.nextValue+1}
      changed := true
  return if changed then some v else none

/-- Demand only formals that survive the concrete edge substitutions. Reuse
    definitions across rounds, retaining the smaller interface on budget exhaustion. -/
def View.emitArguments (v : View) (emit : View → Array BlockArguments.Fragment) : String := Id.run do
  let mut v := v
  let mut best := emit v
  let mut missing := BlockArguments.parameters best
  for _ in [:8] do
    if missing.isEmpty then break
    let some next := v.demandArguments missing | break
    let candidate := emit next
    let needs := BlockArguments.parameters candidate
    if needs.size ≥ missing.size then break
    best := candidate
    missing := needs
    v := next
  return BlockArguments.finish best

/-- These sources belong to this occurrence of a real block entry. A named
    value that must survive a join is captured on entry before any redefinition. -/
def View.withSources (v : View) (pc : Nat) (words : Reading.Operand.WordSources) : View := Id.run do
  if words.isEmpty || v.owners[pc]? != some pc then return v
  let stop := v.blockEnds.getD pc pc
  let mut v := v
  for (src,d) in words.toList.zipIdx do
    let some e := src.bind v.sourceExpr | continue
    let r := Ref.entry pc d
    v := {v with sources := v.sources.insert r e, arguments := v.arguments.insert d e}
    if reusable pc stop e == 1 && !(v.names.contains r && v.escapingParams.contains r) then
      v := {v with bindings := v.bindings.insert r e}
  return v

def View.afterMoves (v : View) (pc : Nat) (from_ : Origins) : View :=
  {v.generic.atOrigins pc from_ with assigned := some pc}

private def tuple : List String → String
  | [x] => x
  | xs => "(" ++ String.intercalate ", " xs ++ ")"

/-- Parallel block arguments on an actual source edge. Missing provenance binds
    the physical incoming stack. Omitting an identity on a backedge preserves it. -/
def moves (v : View) (dest : Nat) (pred : Option Nat) (initial := false)
    (provided : Std.HashMap Ref Expr := {}) (words : Reading.Operand.WordSources := #[]) : Option String := Id.run do
  let ds := (v.depths.getD dest []).mergeSort
  let edge : Option Incoming := pred.bind (v.edge? dest)
  let mut lhs := #[]
  let mut rhs := #[]
  let mut bindings := #[]
  let mut needsInput := false
  let stack : Stack := (edge.map Incoming.stack).getD ⟨dest,0,[]⟩
  for (d,r) in stack.arguments ds do
    let target := SSA.Ref.entry dest d
    if provided.contains target then continue
    let sampled := if initial && v.arrival == pred.map (·,dest) then v.arguments[d]? else none
    let origin := (Reading.Operand.lookup words d).bind v.sourceExpr
    let value := origin.getD (sampled.getD (boundExpr v (expr v r)))
    if !initial && edge.isSome && value == .ref target then continue
    let name := refName v target
    let resolved := edge.isSome || origin.isSome || sampled.isSome
    let arg := if resolved then printExpr v value else s!"stack@{dest}[{d}]"
    lhs := lhs.push name
    rhs := rhs.push arg
    if v.edgeMoves && edge.isNone then
      bindings := bindings.push (d,if resolved then name ++ " = " ++ arg else name)
      needsInput := needsInput || !resolved
  if lhs.isEmpty then return none
  if needsInput then return some (s!"receive @{dest}" ++ BlockArguments.signature bindings.toList)
  return some (tuple lhs.toList ++ " = " ++ tuple rhs.toList)

def operand (v : View) (pc index : Nat) : Expr :=
  let r := (v.rows[pc]?.bind fun l => l.inputs[index]?).getD (.entry pc index)
  expr v r

def condition (v : View) (pc : Nat) (want : Bool) : String :=
  let (e,sense) := (boundExpr v (operand v pc 1)).predicate want
  if let .binary op x y := e then
    let cmp : Option String := match op with
      | 0x10 => some (if sense then "<" else ">=")
      | 0x11 => some (if sense then ">" else "<=")
      | 0x14 => some (if sense then "==" else "!=")
      | _ => none
    if let some sym := cmp then returnText x sym y else fallback e sense
  else fallback e sense
where
  returnText (a : Expr) (sym : String) (b : Expr) := formatExpr v a ++ " " ++ sym ++ " " ++ formatExpr v b
  fallback (e : Expr) (sense : Bool) :=
    match e with
    | .lit w => toString ((w.toNat != 0) == sense)
    | _ => formatExpr v e ++ (if sense then " != 0" else " == 0")

/-- Default incoming values cover arbitrary entry and any undiscovered edge.
    Only actual source predecessors select a named phi argument. -/
def parameters (v : View) (pc : Nat) : List String := Id.run do
  if v.assigned == some pc then return []
  let depths := (v.depths.getD pc []).mergeSort.filter fun d => !v.bindings.contains (.entry pc d)
  if depths.isEmpty then return []
  if let some (from_,to) := v.arrival then
    if pc == to then
      if let some edge := v.edge? pc from_ then
        let lhs := depths.map fun d => refName v (.entry pc d)
        let rhs := depths.map fun d => printExpr v (v.arguments.getD d (expr v (edge.stack.peek d)))
        return [tuple lhs ++ " = " ++ tuple rhs]
  let (sampled,depths) := depths.partition (fun d => v.sources.contains (.entry pc d))
  let assignments := if sampled.isEmpty then [] else
    [tuple (sampled.map fun d => refName v (.entry pc d)) ++ " = " ++
     tuple (sampled.map fun d => printExpr v (v.sources[Ref.entry pc d]?.getD (.ref (.entry pc d))))]
  let chosen : Option (List Nat) := v.selected.bind fun (at_,pcs) => if pc == at_ then some pcs else none
  let edges := if let some pcs := chosen then pcs.filterMap (v.edge? pc) else (v.incoming.getD pc #[]).toList.take 16
  if edges.isEmpty then
    if v.edgeMoves || v.formalInputs then
      let params := depths.map fun d => (d,refName v (.entry pc d))
      return if params.isEmpty then assignments else assignments ++ [s!"receive @{pc}" ++ BlockArguments.signature params]
    return assignments ++ (depths.filterMap fun d => v.names[Ref.entry pc d]?.map fun name => s!"{name} = stack@{pc}[{d}]")
  let mut result := []
  for depth in depths do
    let groups := SSA.group (edges.map fun e => (e.source,e.stack.peek depth))
    let arms := groups.map fun (pcs,r) =>
      (String.intercalate " | " (pcs.map (fun x => s!"@{x}"))) ++ ": " ++ formatExpr v (expr v r)
    let other := if v.edgeMoves || v.formalInputs then entryParam v pc depth else s!"stack[{depth}]"
    let arms := if chosen.isSome then arms else arms ++ ["otherwise: " ++ other]
    result := s!"{refName v (.entry pc depth)} = phi({String.intercalate ", " arms})" :: result
  return assignments ++ result.reverse

/-- Render the frame exit after its prefix, keeping the observed byte for an
    invalid instruction and the actual memory slice for RETURN and REVERT. -/
def haltText (halt : HaltOp) (arg : Nat → String) (payloads : List (List UInt8) := []) : String :=
  match halt with
  | .stop => "stop"
  | .invalid b => "invalid(" ++ hex [b.val] ++ ")"
  | .selfdestruct => "evm.selfdestruct(" ++ arg 0 ++ ")"
  | .return_ | .revert_ =>
    let slice := "memory[" ++ arg 0 ++ ", length=" ++ arg 1 ++ "]"
    if halt == .return_ then "return_bytes(" ++ slice ++ ")"
    else if payloads.isEmpty then "revert_bytes(" ++ slice ++ ")"
    else "revert_bytes(match_bytes(" ++ slice ++ ", cases = [" ++
      String.intercalate ", " (payloads.map Payload.describe) ++ "], otherwise = original))"

def instruction (v : View) (l : Line) : Option String := Id.run do
  let op := l.instruction.opcode
  let args := l.inputs.map fun r => formatExpr v (expr v r)
  let rule := v.memoryMode.ruleAt l.pc
  if op == 0x51 || pureWord op then
    if let some value := rule.word then
      unless value matches .argument _ do return none
  if op == 0x52 && rule.internalStore && !v.memoryWriters.contains l.pc then return none
  let name := (instrName l.instruction).toLower
  let lhs := l.output.map (fun r => refName v r ++ " = ") |>.getD ""
  let specialized := if op == 0xfd && rule.bytes.isNone && !(v.payloadCases.getD l.pc []).isEmpty then none
    else v.memoryMode.accessText v.memoryWriters op l.pc args lhs (multilineCalls := true) fun w =>
      match w with
      | .input p => (v.inputAliases[(l.pc,p)]?).map (fun r => formatExpr v (expr v r)) |>.getD w.text
      | _ => w.text
  return if let some line := specialized then some line
  else if op == 0x5b then some s!"L{l.pc}:"
  else if let some halt := HaltOp.decode? op then
    some (haltText halt (fun n => args[n]?.getD "?") (v.payloadCases.getD l.pc []))
  else if op == 0x56 || op == 0x57 then
    let choose := Reading.matchDestination (args[0]?.getD "absent")
    some (if op == 0x57 then "if " ++ args[1]?.getD "absent" ++ " != 0 { " ++ choose ++ " }" else choose)
  else if stackMove op || literal op || (environment op).isSome then none
  else if pureWord op then (v.locals[l.pc]?).map fun e => s!"v{l.pc} = {formatExpr v e}"
  else
    some (lhs ++ "evm." ++ name ++ "(" ++ String.intercalate ", " args ++ ")")

end Decompiler.Projection
