import Decompiler.Projection
import Decompiler.Payload
import Decompiler.DSL

namespace Decompiler.RegionText

open Projection

def emit (out : Array String) (depth : Nat) (s : String) : Array String :=
  out.push (String.ofList (List.replicate (4*depth) ' ') ++ s)

def argsAt (v : View) (pc depth : Nat) (out : Array String) : Array String :=
  (parameters v pc).foldl (emit · depth ·) out

private def bodyRows (v : View) (pc depth : Nat) (ops : Array Instr) (out : Array String) :
    Array String := Id.run do
  let mut pos := pc
  let mut result := out
  for i in ops do
    if let some row := v.rows[pos]? then
      if i.opcode == 0x5b then
        if v.sourceLabels then result := emit result depth s!"L{pos}:"
        result := argsAt v pos depth result
      else
        result := argsAt v pos depth result
        if let some line := instruction v row then result := emit result depth line
    pos := pos+i.size
  return result

private def jumpWord (v : View) (pc : Nat) := formatExpr v (operand v pc 0)

/-- This alternative is executed only on the taken path. An unlisted word still
    transfers (or faults) with the source stack after the JUMP/JUMPI pops. -/
private def otherTarget (_v : View) (pc dest depth : Nat) (kind : BranchOperand)
    (out : Array String) : Array String :=
  match kind with
  | .literal _ => out
  | .computed _ | .stack =>
    let d := s!"stack@{pc}[0]"
    emit out depth ("if " ++ d ++ s!" != {dest} " ++ "{ evm.jump(" ++ d ++ ") }")

private def failureLiteral (ops : Array Instr) : Option String :=
  if Payload.forwardsReturnData ops then some "returndata[0, length=evm.returndatasize()]"
  else (Payload.bytes ops).map Payload.describe

private def edgeArgs (v : View) (source dest depth : Nat) (out : Array String) : Array String :=
  Id.run do
    let ds := (v.depths.getD dest []).mergeSort
    if ds.isEmpty then return out
    let some incoming := (v.incoming.getD dest #[]).find? (·.source == source) | return out
    let args := (incoming.stack.arguments ds).map fun (d,r) => s!"[{d}] = {formatExpr v (expr v r)}"
    return emit out depth ("edge L" ++ toString dest ++ "(" ++ String.intercalate ", " args ++ ")")

private def dispatchCase (v : View) (c : StateCase) (depth : Nat) (out : Array String) :
    Array String := Id.run do
  let some endOp := c.code.back? | return out
  let next := c.pc + instrBytes c.code
  let last := next-endOp.size
  let cond := endOp.opcode == 0x57
  let out := emit out depth s!"case @{c.pc}:"
  let d := depth+1
  if !cond && endOp.opcode != 0x56 then
    let out := bodyRows v c.pc d c.code out
    return if SSA.boundaryAfter endOp then out else emit out d s!"next @{next}"
  let mut out := bodyRows v c.pc d (c.code.extract 0 (c.code.size-1)) out
  if cond then out := emit out d ("if " ++ condition v last true ++ " {")
  let arm := if cond then d+1 else d
  let dest := jumpWord v last
  let prev := if c.code.size ≥ 2 then c.code[c.code.size-2]? else none
  if let some lit := prev.filter (fun i => Projection.literal i.opcode) then
    if (v.rows[lit.pushedValue]?).any (·.instruction == op 0x5b) then
      out := emit out arm s!"goto L{lit.pushedValue}"
    else out := emit out arm ("evm { jump(" ++ dest ++ ") }")
  else
    out := emit out arm ("match " ++ dest ++ " {")
    for target in c.dispatch.targets do out := emit out (arm+1) s!"{target} => goto L{target}"
    out := emit (emit out (arm+1) ("_ => evm { jump(" ++ dest ++ ") }")) arm "}"
  if cond then out := emit (emit out d "}") d s!"next @{next}"
  return out

/-- A checked ring has one internal successor per case. Print the branch that
    leaves the ring; the other continuation is the next case in the plan. -/
private def ringBlock (v : View) (c : StateCase) (inside depth : Nat) (out : Array String) :
    Array String := Id.run do
  let some last := c.code.back? | return out
  let next := c.fallthrough
  let j := next-last.size
  let hasLabel := c.code[0]? == some (op 0x5b)
  let begin_ := if hasLabel then 1 else 0
  let control := last.opcode == 0x56 || last.opcode == 0x57
  let code := c.code.extract begin_ (c.code.size-(if control then 1 else 0))
  let out := if hasLabel then argsAt v c.pc depth out else out
  let out := bodyRows v (c.pc+begin_) depth code out
  if last.opcode != 0x57 then return out
  let some target := c.literalDest | return out
  if target == next then return out
  if target == inside then
    return emit out depth ("if " ++ condition v j false ++ " { next " ++ s!"@{next}" ++ " }")
  let targetText := if (v.rows[target]?).any (·.instruction == op 0x5b) then s!"goto L{target}"
    else "evm.jump(" ++ toString target ++ ")"
  return emit out depth ("if " ++ condition v j true ++ " { " ++ targetText ++ " }")

private def splitListing (v : View) (cases : Array StateCase) (order : List Nat)
    (depth : Nat) (out : Array String) : Array String := Id.run do
  let some head := order.head? | return out
  let pairs := order.zip (order.drop 1 ++ [head])
  let mut out := emit out depth "split entries (source_pc) {"
  for c in cases do
    if !order.contains c.pc then
      out := dispatchCase v c (depth+1) out
      continue
    out := emit out (depth+1) s!"case @{c.pc}:"
    if c.code[0]? == some (op 0x5b) then out := emit out (depth+2) s!"L{c.pc}:"
    if c.pc != head then
      for (src,next) in pairs.dropWhile (·.1 != c.pc) do
        if let some copy := cases.find? (·.pc == src) then
          out := ringBlock v copy next (depth+2) out
    out := emit out (depth+2) s!"enter loop@{head}"
  out := emit out depth "}"
  out := emit out depth (s!"loop@{head}: " ++ "for (;;) {")
  for (src,next) in pairs do
    if let some c := cases.find? (·.pc == src) then out := ringBlock v c next (depth+1) out
  return emit out depth "}"

/-- Last source predecessor on a unique normal continuation (if known). -/
def normalPredecessor (pc : Nat) : Region → Option Nat
  | .payloadCases _ b => normalPredecessor pc b
  | .seq a b => normalPredecessor (pc+a.size) b
  | .ops ops => ops.back?.map fun i => pc+instrBytes ops-i.size
  | .jump _ w _ | .sharedGuard w _ | .cloneJump _ w _ => some (pc+w+1)
  | .computedJump _ producer _ => some (pc+instrBytes producer)
  | .indirect .. => some pc
  | .require_ k _ | .failPath k _ => some (pc+k.bytes)
  | .preLoop test k .. => some (pc+1+instrBytes test+k.bytes)
  | .postLoop k b => some (pc+1+b.size+k.bytes)
  | _ => none

private def edgeView (v : View) (pc : Nat) (pred : Option Nat) : View :=
  if v.sourceLabels then v else v.atEdge pc pred

def renderAt (v : View) (pc depth : Nat) (out : Array String) : Region → Array String
  | .payloadCases _ body => renderAt v pc depth out body
  | .ops ops => bodyRows v pc depth ops out
  | .seq a b =>
    let next := pc+a.size
    let boundary := match a with
      | .preLoop .. | .postLoop .. | .single .. | .diamond .. => v.generic
      | _ => v
    renderAt (edgeView boundary next (normalPredecessor pc a)) next depth (renderAt v pc depth out a) b
  | .switchWord _ cases => Id.run do
    let selector := formatExpr v (operand v pc 0)
    let mut out := emit (argsAt v pc depth out) depth ("match " ++ selector ++ " {")
    let mut pos := pc
    for c in cases do
      let key := if c.literal.immediate.isEmpty then "0" else hex c.literal.immediate
      out := emit out (depth+1) s!"{key} => goto L{c.dest}"
      pos := pos+c.size
    out := emit out (depth+1) s!"_ => next @{pos}"
    return emit out depth "}"
  | .splitCycle cs order => splitListing v cs order depth out
  | .dispatcher cases => Id.run do
    let mut out := emit out depth "dispatch source_pc {"
    for c in cases do out := dispatchCase v c (depth+1) out
    return emit out depth "}"
  | .cloneJump cond w copy => Id.run do
    let mut out := argsAt v pc depth out
    if cond then out := emit out depth ("if " ++ condition v (pc+w+1) true ++ " {")
    let d := if cond then depth+1 else depth
    out := emit out d ("enter " ++ s!"L{copy.target}" ++ " {")
    out := argsAt v copy.target (d+1) out
    out := bodyRows v (copy.target+1) (d+1) (copy.code.extract 1 copy.code.size) out
    out := emit out d "}"
    return if cond then emit out depth "}" else out
  | .computedJump cond code dest => Id.run do
    let j := pc+codeSize code.toList
    let mut out := argsAt v pc depth out
    if cond then out := emit out depth ("if " ++ condition v j true ++ " {")
    let d := if cond then depth+1 else depth
    out := otherTarget v j dest d (.computed code) out
    out := emit out d s!"goto L{dest}"
    return if cond then emit out depth "}" else out
  | .jump cond w dest =>
    let out := argsAt v pc depth out
    let line := if cond then
      "if " ++ condition v (pc+w+1) true ++ " { goto " ++ s!"L{dest}" ++ " }"
      else s!"goto L{dest}"
    emit out depth line
  | .indirect cond cases => Id.run do
    let mut out := argsAt v pc depth out
    if cond then out := emit out depth ("if " ++ condition v pc true ++ " {")
    let d := if cond then depth+1 else depth
    let word := jumpWord v pc
    if cases.targets.isEmpty then out := emit out d ("evm { jump(" ++ word ++ ") }")
    else
      out := emit out d ("match " ++ word ++ " {")
      for dest in cases.targets do out := emit out (d+1) s!"{dest} => goto L{dest}"
      out := emit out (d+1) ("_ => evm { jump(" ++ word ++ ") }")
      out := emit out d "}"
    return if cond then emit out depth "}" else out
  | .sharedGuard w copy => Id.run do
    let cond := condition v (pc+w+1) false
    let out := argsAt v pc depth out
    let code := copy.code.extract 1 (copy.code.size-1)
    if let some literal := failureLiteral code then
      return emit out depth s!"require({cond}, failure_data = {literal})"
    if v.sourceLabels then return emit out depth s!"require({cond}, on_fail = enter L{copy.target})"
    let out := emit out depth ("require(" ++ cond ++ ", on_fail {")
    return emit (bodyRows v copy.target (depth+1) copy.code out) depth "})"
  | .failPath k fail => Id.run do
    let j := pc+k.bytes
    let mut out := emit (argsAt v pc depth out) depth ("require(" ++ condition v j true ++ ", on_fail {")
    out := renderAt (edgeView v (j+1) (some j)) (j+1) (depth+1) out fail
    out := emit out depth "})"
    return otherTarget v j (j+1+fail.size) depth k out
  | .require_ k fail => Id.run do
    let j := pc+k.bytes
    let failPC := j+1
    let mut out := argsAt v pc depth out
    let cond := condition v j true
    if let some literal := failureLiteral fail then
      out := emit out depth s!"require({cond}, failure_data = {literal})"
    else
      out := emit out depth ("require(" ++ cond ++ ", on_fail {")
      out := bodyRows v failPC (depth+1) (fail.push (op 0xfd)) out
      out := emit out depth "})"
    return otherTarget v j (failPC+instrBytes fail+1) depth k out
  | .single k body => Id.run do
    let j := pc+k.bytes
    let mut out := emit (argsAt v pc depth out) depth ("if " ++ condition v j false ++ " {")
    out := renderAt (edgeView v (j+1) (some j)) (j+1) (depth+1) out body
    if !(k matches .literal _) then
      out := emit out depth "} else {"
      out := otherTarget v j (j+1+body.size) (depth+1) k out
    return emit out depth "}"
  | .diamond k w no yes => Id.run do
    let j := pc+k.bytes
    let yesPC := j+1+no.size+w+2
    let mut out := emit (argsAt v pc depth out) depth ("if " ++ condition v j true ++ " {")
    out := otherTarget v j yesPC (depth+1) k out
    let taken := edgeView v yesPC (some j)
    out := bodyRows taken yesPC (depth+1) #[op 0x5b] out
    out := renderAt taken (yesPC+1) (depth+1) out yes
    let join := yesPC+1+yes.size
    if let some edge := (v.incoming.getD join #[]).find? (fun e => (v.rows[e.source]?).any (fun l => e.source+l.instruction.size == join)) then
      out := edgeArgs v edge.source join (depth+1) out
    out := emit out depth "} else {"
    out := renderAt (edgeView v (j+1) (some j)) (j+1) (depth+1) out no
    out := edgeArgs v (yesPC-1) join (depth+1) out
    return emit out depth "}"
  | .preLoop test k w body => Id.run do
    let v := v.generic
    let j := pc+1+instrBytes test+k.bytes
    let mut out := if v.sourceLabels then emit out depth s!"L{pc}:" else out
    out := emit out depth "for (;;) {"
    out := argsAt {v with arrival := none} pc (depth+1) out
    out := bodyRows v (pc+1) (depth+1) test out
    out := emit out (depth+1) ("if " ++ condition v j true ++ " {")
    out := otherTarget v j (j+1+body.size+w+2) (depth+2) k out
    out := emit (emit out (depth+2) "break") (depth+1) "}"
    out := renderAt (edgeView v (j+1) (some j)) (j+1) (depth+1) out body
    return emit out depth "}"
  | .postLoop k body => Id.run do
    let v := v.generic
    let j := pc+1+body.size+k.bytes
    let mut out := if v.sourceLabels then emit out depth s!"L{pc}:" else out
    out := emit out depth "for (;;) {"
    out := argsAt {v with arrival := none} pc (depth+1) out
    out := renderAt v (pc+1) (depth+1) out body
    out := emit out (depth+1) ("if " ++ condition v j false ++ " { break }")
    out := otherTarget v j pc (depth+1) k out
    return emit out depth "}"

end Decompiler.RegionText

namespace Decompiler

def renderSourceRegion (tree : Region) (lines : Array SSA.Line) : String :=
  let start := (lines[0]?.map (·.pc)).getD 0
  let result := RegionText.renderAt (Projection.build tree lines) start 0 #[] tree
  if result.isEmpty && lines.isEmpty then "stop  // implicit end of code"
  else if result.isEmpty then
    String.intercalate "\n" (["evm {"] ++ lines.toList.map (fun l => s!"    @{l.pc} {instrName l.instruction}") ++ ["}"])
  else String.intercalate "\n" result.toList

end Decompiler
