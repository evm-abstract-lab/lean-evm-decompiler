import Decompiler.Projection
import Decompiler.Payload
import Decompiler.DSL
import Decompiler.Reading.Executable

namespace Decompiler.RegionText

open Projection

def emit (out : Array String) (depth : Nat) (s : String) : Array String :=
  let indent := String.ofList (List.replicate (4*depth) ' ')
  if s.contains '\n' then (s.splitOn "\n").foldl (fun result line => result.push (indent ++ line)) out
  else out.push (indent ++ s)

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
private def otherTarget (v : View) (pc dest depth : Nat) (kind : BranchOperand)
    (out : Array String) : Array String :=
  match kind with
  | .literal _ => out
  | .computed _ | .stack =>
    let d := opcodeParam v pc 0
    emit out depth ("if " ++ d ++ s!" != {dest} " ++ "{ " ++ Reading.matchDestination d ++ " }")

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
    else out := emit out arm (Reading.matchDestination dest)
  else
    out := emit out arm ("match " ++ dest ++ " {")
    for target in c.dispatch.targets do out := emit out (arm+1) s!"{target} => goto L{target}"
    out := emit (emit out (arm+1) ("_ => " ++ Reading.matchDestination dest)) arm "}"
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
    else Reading.matchDestination (toString target)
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

/-- A terminator before any internal transfer has no normal fallthrough in
    this frame. Open transfers remain conservative. -/
def fallsNormally : Region → Bool
  | .ops xs => !(xs.find? SSA.boundaryAfter).any (fun i => ![0x56,0x57].contains i.opcode)
  | .seq a b => fallsNormally a && fallsNormally b
  | .diamond _ _ a b => fallsNormally a || fallsNormally b
  | .postLoop _ b | .payloadCases _ b => fallsNormally b
  | _ => true

/-- Last source instructions on normal exit. A diamond's untaken arm jumps
    over its taken arm. Empty arms still execute the original branch or label. -/
def normalOrigins (pc : Nat) : Region → SSA.Origins
  | .payloadCases _ b => normalOrigins pc b
  | .seq a b => if !fallsNormally a then .known [] else if b.size == 0 then normalOrigins pc a else normalOrigins (pc+a.size) b
  | .single k body =>
    let j := pc+k.bytes
    if body.size == 0 then .known [j] else (SSA.Origins.known [j]).join (normalOrigins (j+1) body)
  | .diamond k w no yes =>
    let label := pc+k.bytes+1+no.size+w+2
    let taken := if yes.size == 0 then .known [label] else normalOrigins (label+1) yes
    if fallsNormally no then (SSA.Origins.known [label-1]).join taken else taken
  | r => if fallsNormally r then ((normalPredecessor pc r).map fun p => .known [p]).getD .unknown else .known []

def assignsJoin : Region → Bool
  | .single .. | .diamond .. => true
  | .payloadCases _ b => assignsJoin b
  | .seq a b => if b.size == 0 then assignsJoin a else assignsJoin b
  | _ => false

private def moveAt (v : View) (src : Option Nat) (dest depth : Nat) (out : Array String)
    (initial := false) (provided : Std.HashMap SSA.Ref Expr := {}) : Array String :=
  (moves v dest src initial provided).map (emit out depth) |>.getD out

private def loopEntry (v : View) (pc depth : Nat) (out : Array String) : Array String :=
  if v.edgeMoves && v.assigned != some pc then
    moveAt v ((v.arrival.filter (·.2 == pc)).map Prod.fst) pc depth out true
  else out

private def edgeView (v : View) (pc : Nat) (pred : Option Nat) : View :=
  if v.edgeMoves then (v.atEdge pc pred).atBlock pc else v

def renderAt (v : View) (pc depth : Nat) (out : Array String) : Region → Array String
  | .payloadCases _ body => renderAt v pc depth out body
  | .ops ops => bodyRows v pc depth ops out
  | .seq a b =>
    let next := pc+a.size
    let boundary := match a with
      | .preLoop .. | .postLoop .. | .single .. | .diamond .. => v.generic
      | _ => v
    let entry := if !v.edgeMoves then v else if assignsJoin a then v.afterMoves next (normalOrigins pc a)
      else boundary.atOrigins next (normalOrigins pc a)
    renderAt (entry.atBlock next) next depth (renderAt v pc depth out a) b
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
    let entry := edgeView v copy.target (some (pc+w+1))
    out := argsAt entry copy.target (d+1) out
    out := bodyRows entry (copy.target+1) (d+1) (copy.code.extract 1 copy.code.size) out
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
    if cases.targets.isEmpty then out := emit out d (Reading.matchDestination word)
    else
      out := emit out d ("match " ++ word ++ " {")
      for dest in cases.targets do out := emit out (d+1) s!"{dest} => goto L{dest}"
      out := emit out (d+1) ("_ => " ++ Reading.matchDestination word)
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
    let entry := edgeView v copy.target (some (pc+w+1))
    return emit (bodyRows entry copy.target (depth+1) copy.code out) depth "})"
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
      out := bodyRows (edgeView v failPC (some j)) failPC (depth+1) (fail.push (op 0xfd)) out
      out := emit out depth "})"
    return otherTarget v j (failPC+instrBytes fail+1) depth k out
  | .single k body => Id.run do
    let j := pc+k.bytes
    let join := j+1+body.size
    let mut out := emit (argsAt v pc depth out) depth ("if " ++ condition v j false ++ " {")
    let entered := edgeView v (j+1) (some j)
    out := renderAt entered (j+1) (depth+1) out body
    let provided := if v.edgeMoves then (v.afterMoves join (normalOrigins pc (.single k body))).bindings else {}
    if v.edgeMoves && fallsNormally body && !assignsJoin body then
      let last := if body.size == 0 then some j else normalPredecessor (j+1) body
      let origin := if last.any (fun p => v.owners[p]? == v.owners[j+1]?) then entered else v.generic
      out := moveAt origin last join (depth+1) out (provided := provided)
    let skipped := if v.edgeMoves then moves v join (some j) (provided := provided) else none
    if !(k matches .literal _) || skipped.isSome then
      out := emit out depth "} else {"
      out := otherTarget v j join (depth+1) k out
      if let some line := skipped then out := emit out (depth+1) line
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
    let provided := if v.edgeMoves then (v.afterMoves join (normalOrigins pc (.diamond k w no yes))).bindings else {}
    if v.edgeMoves then
      if fallsNormally yes && !assignsJoin yes then
        let last := if yes.size == 0 then some yesPC else normalPredecessor (yesPC+1) yes
        let origin := if last.any (fun p => v.owners[p]? == v.owners[yesPC]?) then taken else v.generic
        out := moveAt origin last join (depth+1) out (provided := provided)
    else if let some edge := (v.incoming.getD join #[]).find? (fun e => (v.rows[e.source]?).any (fun l => e.source+l.instruction.size == join)) then
      out := edgeArgs v edge.source join (depth+1) out
    out := emit out depth "} else {"
    let skipped := edgeView v (j+1) (some j)
    out := renderAt skipped (j+1) (depth+1) out no
    let origin := if v.owners[j+1]? == v.owners[yesPC-1]? then skipped else v.generic
    out := if v.edgeMoves then (if fallsNormally no then moveAt origin (some (yesPC-1)) join (depth+1) out (provided := provided) else out)
      else edgeArgs v (yesPC-1) join (depth+1) out
    return emit out depth "}"
  | .preLoop test k w body => Id.run do
    let out := loopEntry v pc depth out
    let v := v.generic
    let j := pc+1+instrBytes test+k.bytes
    let mut out := if v.sourceLabels then emit out depth s!"L{pc}:" else out
    if let some summary := v.memoryDisplay.content.loops[pc]? then
      -- The generated byte value is sampled once at entry. It describes the
      -- whole checked recurrence; putting it inside the repeated header would
      -- re-sample storage and change its meaning.
      if let some capture := byteCapture v pc then out := emit out depth capture
      if !v.memoryDisplay.memory.contains summary.writePC &&
          !v.memoryDisplay.buffers.captures.contains summary.writePC then
        -- The checker preserves every other stack value. Keep the final
        -- induction value for downstream SSA edge arguments, even when the
        -- physical memory materialization has no remaining consumer.
        let index := SSA.Ref.entry pc summary.indexDepth
        let finalIndex := Expr.foldBinary 2 summary.count (.lit (EvmSemantics.UInt256.ofNat summary.indexStep))
        return emit out depth (refName v index ++ " = " ++ formatExpr v finalIndex)
    out := emit out depth "for (;;) {"
    if !v.edgeMoves then out := argsAt v pc (depth+1) out
    out := bodyRows v (pc+1) (depth+1) test out
    out := emit out (depth+1) ("if " ++ condition v j true ++ " {")
    out := otherTarget v j (j+1+body.size+w+2) (depth+2) k out
    out := emit (emit out (depth+2) "break") (depth+1) "}"
    let entered := edgeView v (j+1) (some j)
    out := renderAt entered (j+1) (depth+1) out body
    if v.edgeMoves then
      let back := j+1+body.size+w+1
      let atBack := if v.owners[j+1]? == v.owners[back]? then entered else v
      out := moveAt atBack (some back) pc (depth+1) out
    return emit out depth "}"
  | .postLoop k body => Id.run do
    let out := loopEntry v pc depth out
    let v := v.generic
    let j := pc+1+body.size+k.bytes
    let mut out := if v.sourceLabels then emit out depth s!"L{pc}:" else out
    out := emit out depth "for (;;) {"
    if !v.edgeMoves then out := argsAt v pc (depth+1) out
    out := renderAt v (pc+1) (depth+1) out body
    out := emit out (depth+1) ("if " ++ condition v j false ++ " { break }")
    out := otherTarget v j pc (depth+1) k out
    if v.edgeMoves then out := moveAt v (some j) pc (depth+1) out
    return emit out depth "}"

end Decompiler.RegionText

namespace Decompiler

def sourceRegionText (tree : Region) (lines : Array SSA.Line) (view : Projection.View) : String :=
  let start := (lines[0]?.map (·.pc)).getD 0
  let result := RegionText.renderAt view start 0 #[] tree
  if result.isEmpty && lines.isEmpty then "stop  // implicit end of code"
  else if result.isEmpty then
    let bytes : ByteArray := ⟨(lines.toList.flatMap (fun l => l.instruction.encode)).toArray⟩
    Reading.executableRows (IR.Body.ofBytes bytes)
  else String.intercalate "\n" result.toList

def renderSourceRegion (tree : Region) (lines : Array SSA.Line) (edgeMoves := false) (mode : IR.MemoryMode := .concrete) (flow : IR.DefUse := {})
    (ranges : Option MemoryRangeFlow.Plan := none)
    (display : Option (MemoryPresentation.Plan × IR.DefUse) := none) : String := Id.run do
  let view := Projection.build tree lines (mode := mode) (flow := flow) (ranges := ranges) (display := display)
  if !edgeMoves then return sourceRegionText tree lines view
  let view := {view.withReadingNames lines with edgeMoves := true}
  return view.emitArguments (fun v => BlockArguments.fragments (sourceRegionText tree lines v))

end Decompiler
