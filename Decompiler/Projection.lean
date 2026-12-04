import Decompiler.Graph.Flow
import Decompiler.Region
import Decompiler.Simplify
import Decompiler.Opcode
import Decompiler.Phi
import Decompiler.Payload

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
  rows : Std.HashMap Nat Line := {}
  incoming : Std.HashMap Nat (Array Incoming) := {}
  live : Std.HashSet Ref := {}
  depths : Std.HashMap Nat (List Nat) := {}
  uses : Std.HashMap Ref Nat := {}
  values : Std.HashMap Nat (Expr × Nat) := {}
  locals : Std.HashMap Nat Expr := {}
  sourceLabels : Bool := true
  arrival : Option (Nat × Nat) := none
  bindings : Std.HashMap Ref Expr := {}
  owners : Std.HashMap Nat Nat := {}
  blockEnds : Std.HashMap Nat Nat := {}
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
private def demand (v : View) (lines : Array Line) : View := Id.run do
  let mut work := []
  for l in lines do
    let op := l.instruction.opcode
    if !stackMove op && !literal op && !pureWord op && (environment op).isNone then
      work := l.inputs ++ work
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
          -- An untouched suffix already has a total meaning as the incoming
          -- runtime stack. Naming every relay through a stack-changing cycle
          -- invents parameters no instruction reads. A concrete producer still
          -- needs its expression and its own real operands.
          if let .word producer := incoming.stack.peek d then work := .word producer :: work
  return {v with allLive := v.allLive || !work.isEmpty}

def build (tree : Region) (lines : Array Line) : View := Id.run do
  let code := lines.map (·.instruction)
  let start := (lines[0]?.map (·.pc)).getD 0
  let img := Graph.indexAt start ⟨(code.toList.flatMap Instr.encode).toArray⟩ code.toList
  let cases := Std.HashMap.ofList (((tree.encode start).map (·.dispatch.toList) |>.getD []).map fun (pc,d) => (pc,d.targets))
  let mut v : View := {incoming := predecessors img cases, payloadCases := Std.HashMap.ofList tree.payloads}
  for b in img.blocks do
    v := {v with blockEnds := v.blockEnds.insert b.pc b.nextPC}
    for l in b.lines do v := {v with owners := v.owners.insert l.pc b.pc}
  for line in lines do v := {v with rows := v.rows.insert line.pc line}
  v := demand v lines
  for l in lines do
    let opc := l.instruction.opcode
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
  return v

def refName (v : View) : Ref → String
  | .entry b d => s!"in@{b}[{d}]"
  | .word pc => ((v.rows[pc]?).bind fun l => environment l.instruction.opcode).getD s!"v{pc}"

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

def View.generic (v : View) : View := {v with bindings := {},arrival := none}

/-- Existing, unique predecessor for this *occurrence*. A reference in the new
    block may be redefined before use, so such an argument must be bound at
    entry. Joins, public labels and loop headers start with generic arguments. -/
def View.atEdge (v : View) (pc : Nat) (source : Option Nat) : View := Id.run do
  let some pred := source | return v.generic
  let some incoming := (v.incoming.getD pc #[]).find? (·.source == pred) |
    if (v.owners[pred]?).any (fun owner => v.owners[pc]? == some owner) then return v else return v.generic
  let stop := v.blockEnds.getD pc pc
  let live := v.depths.getD pc []
  let limit := min 64 (max 24 (live.foldl max 0 + 1))
  let mut replacements := {}
  for d in [:limit] do
    let r := SSA.Ref.entry pc d
    let value := boundExpr v (expr v (incoming.stack.peek d))
    let cost := reusable pc stop value
    if cost == 1 || (cost ≤ 5 && v.uses.getD r 0 ≤ 1) then
      replacements := replacements.insert r value
  return {v with arrival := some (pred,pc), bindings := replacements}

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
  let depths := (v.depths.getD pc []).mergeSort.filter fun d => !v.bindings.contains (.entry pc d)
  let edges := v.incoming.getD pc #[]
  if edges.isEmpty || depths.isEmpty then return []
  if let some (from_,to) := v.arrival then
    if pc == to then
      if let some edge := edges.find? (·.source == from_) then
        let lhs := depths.map fun d => refName v (.entry pc d)
        let rhs := depths.map fun d => formatExpr v (expr v (edge.stack.peek d))
        let tuple (xs : List String) := match xs with
          | [x] => x
          | _ => "(" ++ String.intercalate ", " xs ++ ")"
        return [tuple lhs ++ " = " ++ tuple rhs]
  let mut result := []
  for depth in depths do
    let groups := SSA.group ((edges.toList.take 16).map fun e => (e.source,e.stack.peek depth))
    let arms := groups.map fun (pcs,r) =>
      (String.intercalate " | " (pcs.map (fun x => s!"@{x}"))) ++ ": " ++ formatExpr v (expr v r)
    result := s!"in@{pc}[{depth}] = phi({String.intercalate ", " arms}, otherwise: stack[{depth}])" :: result
  return result.reverse

def instruction (v : View) (l : Line) : Option String :=
  let op := l.instruction.opcode
  let args := l.inputs.map fun r => formatExpr v (expr v r)
  let name := (instrName l.instruction).toLower
  if op == 0x5b then some s!"L{l.pc}:"
  else if op == 0x00 then some "stop"
  else if op == 0x56 || op == 0x57 then some ("evm { " ++ name ++ "(" ++ String.intercalate ", " args ++ ") }")
  else if name.startsWith "invalid" then some ("evm { invalid(" ++ hex [op] ++ ") }")
  else if op == 0xf3 || op == 0xfd then
    let slice := "memory[" ++ args[0]?.getD "?" ++ ", length=" ++ args[1]?.getD "?" ++ "]"
    let candidates := v.payloadCases.getD l.pc []
    if op == 0xf3 then some ("return_bytes(" ++ slice ++ ")")
    else if candidates.isEmpty then some ("revert_bytes(" ++ slice ++ ")")
    else some ("revert_bytes(match_bytes(" ++ slice ++ ", cases = [" ++
      String.intercalate ", " (candidates.map Payload.describe) ++ "], otherwise = original))")
  else if stackMove op || literal op || (environment op).isSome then none
  else if pureWord op then (v.locals[l.pc]?).map fun e => s!"v{l.pc} = {formatExpr v e}"
  else
    let lhs := l.output.map (fun r => refName v r ++ " = ") |>.getD ""
    some (lhs ++ "evm." ++ name ++ "(" ++ String.intercalate ", " args ++ ")")

end Decompiler.Projection
