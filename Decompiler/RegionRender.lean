import Decompiler.Projection
import Decompiler.Payload
import Decompiler.DSL
import Decompiler.Reading.Executable
import Decompiler.Reading.Auxdata
import Decompiler.Reading.LoopDemand
import Decompiler.Reading.CaptureRegions

namespace Decompiler.RegionText

open Projection

def emit (out : Array String) (depth : Nat) (s : String) : Array String :=
  let indent := String.ofList (List.replicate (4*depth) ' ')
  if s.contains '\n' then (s.splitOn "\n").foldl (fun result line => result.push (indent ++ line)) out
  else out.push (indent ++ s)

def argsAt (v : View) (pc depth : Nat) (out : Array String) : Array String :=
  (regionParameters v pc ++ parameters v pc).foldl (emit · depth ·) out

/-- A straight source fragment, ending at its actual REVERT. Only stack
    arithmetic and memory construction may be folded into the terminal bytes.
    A jump destination inside the fragment can have an independent caller. -/
private def terminalValue (v : View) (pc : Nat) (ops : Array Instr) : Option String := do
  guard (ops.back?.any (·.opcode == 0xfd) && ops.size > 1)
  let prefixOps := ops.extract 0 (ops.size-1)
  guard (prefixOps.all fun i =>
    let op := i.opcode
    (1 ≤ op && op ≤ 0x1d) || (0x5f ≤ op && op ≤ 0x9f) ||
      [0x39,0x50,0x51,0x52,0x53].contains op)
  let halt := pc+instrBytes prefixOps
  if let some msg := v.memoryDisplay.terminalBytes[halt]?.bind MemoryPresentation.ConstantWindow.errorString? then
    return "revert Error(" ++ reprStr msg ++ ")"
  let table ← v.memoryDisplay.contextWindows
  guard (table.messages.contains halt || table.ranges.contains halt)
  let edge := halt-(← prefixOps.back?).size
  let within ← table.follow v.memoryPath pc edge halt
  if let some msg := table.message (some within) halt then return "revert Error(" ++ reprStr msg ++ ")"
  let group ← table.ranges[halt]?
  let fixed ← MemoryPresentation.ContextWindow.agreed group within.nodes
  let (start,width) := fixed.val
  let owner ← v.owners[halt]?
  let frame ← v.memoryDisplay.errorFrames[owner]?
  guard (frame.entry == pc && width == frame.encoding.width && start < EvmSemantics.UInt256.size)
  let k := (← frame.encoding.prefixAt start).val
  if k == width then return "revert Error(" ++ reprStr frame.encoding.message ++ ")"
  let address := "0x" ++ (String.ofList (Nat.toDigits 16 (start+k))).toLower
  return s!"revert_bytes(concat(slice(abi.encodeWithSignature(\"Error(string)\", {reprStr frame.encoding.message}), 0, {k}), memory[{address}, length={width-k}]))"

def memoryEdge (v : View) (pc edge target : Nat) : View :=
  {v with memoryPath := v.memoryDisplay.contextWindows.bind fun t =>
    t.follow v.memoryPath pc edge target}

/-- A fully known packet may have dirty padding. Spell the exact suffix;
    decoding the string alone would change the value observed by the caller. -/
private def knownFrame (f : MemoryPresentation.ErrorFrame.Frame) (data : ByteArray) : String := Id.run do
  if let some name := MemoryPresentation.ConstantWindow.errorString? data then
    return "revert Error(" ++ reprStr name ++ ")"
  let dataEnd := 68+f.encoding.message.utf8ByteSize
  let clean := EvmSemantics.MachineState.readPadded
    (MemoryPresentation.ErrorFrame.applyWrites 0 .empty f.encoding.writes) 0 f.encoding.width
  if data.size == clean.size && data.extract 0 dataEnd == clean.extract 0 dataEnd then
    let tail := hex (data.extract dataEnd data.size).toList
    return s!"revert_bytes(concat(slice(abi.encodeWithSignature(\"Error(string)\", {reprStr f.encoding.message}), 0, {dataEnd}), {tail}))"
  return "revert_bytes(" ++ hex data.toList ++ ")"

private def frameText (v : View) (f : MemoryPresentation.ErrorFrame.Frame) : String := Id.run do
  if let some data := v.memoryDisplay.terminalBytes[f.halt]? then return knownFrame f data
  let slot := "0x" ++ (String.ofList (Nat.toDigits 16 f.slot)).toLower
  let body := match f.encoding.body with
    | .copied => s!"copy, padding=preserve({f.encoding.padding})"
    | .words => "words, padding=zero"
  return s!"revert_bytes(abi.errorFrame({reprStr f.encoding.message}, cursor_slot={slot}, body={body}, background=memory))"

private def bodyRows (v : View) (pc depth : Nat) (ops : Array Instr) (out : Array String) :
    Array String := Id.run do
  if let some rendered := terminalValue v pc ops then return emit out depth rendered
  let mut pos := pc
  let mut result := out
  for i in ops do
    if let some row := v.rows[pos]? then
      if i.opcode == 0x5b then
        if v.sourceLabels then result := emit result depth s!"L{pos}:"
        result := argsAt v pos depth result
      else if let some f := (v.owners[pos]?.bind (v.memoryDisplay.errorFrames[·]?)).filter (fun f =>
          f.entry ≤ pos && (v.memoryDisplay.terminalBytes.contains f.halt ||
            (!v.memoryDisplay.content.consumers.contains f.halt && (v.memoryRule f.halt).bytes.isNone))) then
        if pos == f.halt then result := emit result depth (frameText v f)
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

/-- A recovered byte-producing recurrence still defines its final scalar cursors. Updates
    are simultaneous so the new destination cannot change a source expression
    that must be evaluated using the old loop-entry stack. -/
private def loopFinalValues (v : View) (summary : MemoryByteLoops.Summary)
    (depth : Nat) (out : Array String) : Array String :=
  let needed := v.loopResults.map (·.getD summary.header []) |>.getD summary.changedDepths
  let changes := summary.changedDepths.filterMap fun d => do
    guard (needed.contains d)
    let value ← summary.exitStack[d]?
    return (SSA.Ref.entry summary.header d,value)
  match changes with
  | [] => out
  | _ => emit out depth (formatAssignment v changes)

/-- Only source snapshots made at this loop's entry can become direct SLOADs
    in its displayed body. A conditional capture is kept as a conditional
    producer, rather than eagerly reading both alternatives before the loop. -/
private def storageBuilderValue (header : Nat) : MemoryBytes.Value → Bool
  | .storageWords site _ _ => site == header
  | .select _ yes no => storageBuilderValue header yes && storageBuilderValue header no
  | _ => false

private def collapsible (v : View) (summary : MemoryByteLoops.Summary) : Bool :=
  !v.memoryDisplay.content.regionPhis.any (·.slot.reference.header == summary.header) &&
  !v.memoryDisplay.memory.contains summary.writePC &&
    !v.memoryDisplay.buffers.captures.contains summary.writePC &&
    (v.memoryDisplay.content.captures[summary.header]?).any fun value =>
      summary.sourceKind == .memory || storageBuilderValue summary.header value

/-- A storage sequence is built by the visible loop itself. The summary
    admits no intervening storage mutation, so these per-iteration reads use
    exactly its entry storage state. Keys retain their modular arithmetic;
    the admitted count is a non-wrapping number of complete 32-byte words. -/
private def storageBuilder (v : View) (header depth : Nat) (out : Array String) :
    MemoryBytes.Value → Array String
  | .select condition yes no =>
    let out := emit out depth ("if " ++ byteScalarText v condition ++ " != 0 {")
    let out := storageBuilder v header (depth+1) out yes
    let out := emit out depth "} else {"
    let out := storageBuilder v header (depth+1) out no
    emit out depth "}"
  | .storageWords _ firstKey count =>
    let firstKey := byteScalarExpr v firstKey
    let count := byteScalarExpr v count
    -- Already bound words and literals can be used directly. A sampled or
    -- compound key/count still receives its one loop-entry evaluation.
    let bound := fun expression => match expression with
      | .lit _ | .ref (.entry ..) => true
      | .ref (.word pc) => !v.inlineSamples.contains pc
      | _ => false
    let key := if bound firstKey then formatExpr v firstKey else s!"firstKey{header}"
    let words := if bound count then formatExpr v count else s!"wordCount{header}"
    let index := s!"i{header}"
    let bytes := v.captureName header
    let out := if bound firstKey then out else emit out depth (key ++ " = " ++ formatExpr v firstKey)
    let out := if bound count then out else emit out depth (words ++ " = " ++ formatExpr v count)
    let out := if v.capturePlacement.targets.contains header then out else
      emit out depth (bytes ++ " = empty")
    let out := emit out depth ("for (" ++ index ++ " = 0; " ++ index ++ " < " ++ words ++ "; " ++ index ++ " += 1) {")
    let out := emit out (depth+1) (bytes ++ " = " ++ bytes ++
      " ++ be32(evm.sload(add256(" ++ key ++ ", " ++ index ++ ")))")
    emit out depth "}"
  | _ => out -- `collapsible` rejects every other storage capture shape.

/-- A storage loop still produces its bytes one read at a time. A pure copy
    of a complete, immutable whole-word value instead has the value of its
    source: `ByteQuery.wordSized_sound` supplies the length premise of
    `Builder.copy_byLength`. This removes an identity copy, not the source's
    producing loop. The checked source snapshot, destination placement/wrap,
    final stack and physical EVM effects remain in their existing analyses.
    An unproved length retains the explicit append loop below. -/
private def byteBuilder (v : View) (summary : MemoryByteLoops.Summary)
    (depth : Nat) (out : Array String) : Array String :=
  if v.capturePlacement.joins.contains summary.header ||
      (v.identityByteCopy summary && v.readingDeadCaptures.contains summary.header) then out else
  match v.memoryDisplay.content.captures[summary.header]? with
  | none => out
  | some value =>
    if summary.sourceKind == .storage then storageBuilder v summary.header depth out value
    else if v.identityByteCopy summary then
      emit out depth (byteAssignment v summary.header value (v.captureName summary.header))
    else
      let source := s!"sourceBytes{summary.header}"
      let words := s!"wordCount{summary.header}"
      let index := s!"i{summary.header}"
      let bytes := v.captureName summary.header
      let chunk := s!"chunk{summary.header}"
      let out := emit out depth (byteAssignment v summary.header value source)
      let out := emit out depth (words ++ " = length(" ++ source ++ ") / 32")
      let out := emit out depth (bytes ++ " = empty")
      let out := emit out depth ("for (" ++ index ++ " = 0; " ++ index ++ " < " ++ words ++ "; " ++ index ++ " += 1) {")
      let out := emit out (depth+1) (chunk ++ " = pad_slice(" ++ source ++ ", 32 * " ++ index ++ ", 32)")
      let out := emit out (depth+1) (bytes ++ " = " ++ bytes ++ " ++ " ++ chunk)
      emit out depth "}"

/-- The final tuple has already advanced the header cursors by the complete
    recurrence. A post-loop's physical exit stack names the *last iteration's*
    ADD producers. Bind those values to the final cursor instead of inlining
    another single-step ADD against the already updated header variable. -/
private def afterCollapsed (v : View) (summary : MemoryByteLoops.Summary) : View := Id.run do
  let mut result := ({v with collapsed := v.collapsed.insert summary.header summary} : View).rebaseReadingAliases
  if summary.kind == .post then
    if let some edge := v.edge? summary.exitPC summary.backPC then
      let needed := v.loopResults.map (·.getD summary.header []) |>.getD summary.changedDepths
      for depth in summary.changedDepths.filter needed.contains do
        let final := SSA.Ref.entry summary.header depth
        match edge.stack.peek depth with
        | .word pc => result := {result with values := result.values.insert pc (.ref final,1)}
        | ref@(.entry ..) => result := result.withReadingAlias ref final
  -- Discovery checks a unique loop exit predecessor and unchanged stack
  -- height. Exit slots therefore name the final header slots. This also
  -- handles an enclosing diamond's implicit JUMP, whose block parameters
  -- otherwise refer to definitions in the now absent loop body.
  let exitDepths := v.depths.getD summary.exitPC []
  let needed := if v.loopResults.isSome then v.depths.getD summary.header [] else
    (v.depths.getD summary.header [] ++ exitDepths ++ summary.changedDepths).eraseDups
  result := {result with depths := (result.depths.erase summary.exitPC).insert summary.header needed}
  -- `View.entryRef` resolves the removed exit through `collapsed` in both
  -- dependency analysis and printing. A stale string name is not evidence
  -- that this physical exit still has its own materialized interface.
  return result

/-- Prepare every actually collapsed recurrence before either listing walks
    control flow. Keeping these exact aliases in the shared view covers exits
    through nested branches and independently placed reading pieces as well
    as ordinary sequential regions. Physical loops retain their original SSA. -/
def withCollapsedExits (v : View) : View := Id.run do
  if v.readingFallback then return v
  let summaries := v.memoryDisplay.content.loops.toList.filter (fun (_,s) => collapsible v s)
  if summaries.isEmpty then return v
  let mut result := v
  -- An implicit outer JUMP or a pure preheader may relay a block parameter
  -- without using it in an opcode. Close those entry-to-entry dependencies
  -- before aliasing the exit, so every printed source-order name is bound.
  let mut todo := v.depths.toList.flatMap fun (pc,ds) => ds.map (SSA.Ref.entry pc)
  for (_,summary) in summaries do
    todo := summary.changedDepths.map (SSA.Ref.entry summary.header) ++ todo
  let mut seen : Std.HashSet SSA.Ref := {}
  let mut spent := 0
  let budget := min 32768 (64*v.rows.size+1024)
  for _ in [:budget] do
    let ref :: rest := todo | break
    todo := rest
    if seen.contains ref then continue
    seen := seen.insert ref
    spent := spent+1
    if spent > budget then break
    match ref with
    | .entry pc depth =>
      if depth ≥ 1024 && !result.sourceBoundary pc depth then
        return {v with readingFallback := true,finalizeReport := {v.finalizeReport with
          status := .incomplete,limited := true,unresolved := 1}}
      let ds := result.depths.getD pc []
      if !ds.contains depth then result := {result with depths := result.depths.insert pc (depth::ds)}
      let some sources := result.entrySources pc depth |
        return {v with readingFallback := true,finalizeReport := {v.finalizeReport with
          status := .incomplete,limited := true,unresolved := 1}}
      for source in sources do
        spent := spent+1
        if spent > budget then break
        todo := source :: todo
    | .word pc =>
      let value := (result.values[pc]?.map Prod.fst) <|> result.locals[pc]?
      if let some value := value then todo := scalarRefs value ++ todo
  if !todo.isEmpty || spent > budget then
    -- No partially traversed graph authorizes deleting a loop or retaining a
    -- byte consumer whose producer would disappear. Select one complete plan.
    return {v with readingFallback := true,finalizeReport := {v.finalizeReport with
      status := .incomplete,limited := true,unresolved := 1}}
  let original := result
  let limit := v.rows.size+1
  for round in [:limit] do
    let before := result
    let some demand := Reading.LoopDemand.analyze result (summaries.map Prod.snd) |
      -- No unknown source value is supplied to repair a failed recurrence.
      -- Preserve the original complete interfaces on this conservative path.
      return {original with readingFallback := true,finalizeReport := {original.finalizeReport with
        status := .incomplete,limited := true,rounds := round+1,unresolved := 1}}
    let mut depths := if result.finalizeReport.status == .closed then demand.entries else result.depths
    for (pc,needed) in demand.entries.toList do
      depths := depths.insert pc ((depths.getD pc [] ++ needed).eraseDups.mergeSort)
    for (_,summary) in summaries do
      depths := (depths.insert summary.header ((demand.entries.getD summary.header []).mergeSort)).insert
        summary.exitPC ((demand.entries.getD summary.exitPC []).mergeSort)
    result := {result with depths,loopResults := some demand.results}
    for (_,summary) in summaries do result := afterCollapsed result summary
    result := result.finalize
    result := {result with finalizeReport := {result.finalizeReport with
      limited := result.finalizeReport.limited || !demand.boundaries.isEmpty
      unresolved := max result.finalizeReport.unresolved demand.boundaries.size}}
    if result.sameFinalRelations before then return result
  return {original with readingFallback := true,finalizeReport := {original.finalizeReport with
    status := .incomplete,limited := true,rounds := limit,unresolved := 1}}
where
  scalarRefs : Expr → List SSA.Ref
    | .ref ref => [ref]
    | .unary _ a | .sampledUnary _ _ a => scalarRefs a
    | .binary _ a b => scalarRefs a ++ scalarRefs b
    | .ternary _ a b c => scalarRefs a ++ scalarRefs b ++ scalarRefs c
    | _ => []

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
    let entry := {(edgeView v (j+1) (some j)) with memoryPath := (memoryEdge v pc j (j+1)).memoryPath}
    out := renderAt entry (j+1) (depth+1) out fail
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
      let entry := {(edgeView v failPC (some j)) with memoryPath := (memoryEdge v pc j failPC).memoryPath}
      out := bodyRows entry failPC (depth+1) (fail.push (op 0xfd)) out
      out := emit out depth "})"
    return otherTarget v j (failPC+instrBytes fail+1) depth k out
  | .single k body => Id.run do
    let j := pc+k.bytes
    let join := j+1+body.size
    let mut out := argsAt v pc depth out
    for target in v.capturePlacement.initializers.getD j [] do
      out := emit out depth (s!"bytes{target}" ++ " = empty")
    if v.emptyBranches.contains j then return out
    out := emit out depth ("if " ++ condition v j false ++ " {")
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
    let mut out := argsAt v pc depth out
    if v.emptyBranches.contains j then return out
    out := emit out depth ("if " ++ condition v j true ++ " {")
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
      if !v.edgeMoves then out := moveAt v (some summary.entryPC) pc depth out true
      if collapsible v summary then
        -- The checker preserves every other stack value. Keep the final
        -- induction value for downstream SSA edge arguments after the
        -- visible value-building loop has produced its captured bytes.
        return loopFinalValues v summary depth (byteBuilder v summary depth out)
      -- A still-materializing loop needs the complete entry snapshot for its
      -- per-iteration recovered reads. Do not turn that auxiliary capture
      -- into a second set of runtime storage reads inside the original loop.
      if let some capture := byteCapture v pc then out := emit out depth capture
    out := emit out depth "for (;;) {"
    if !v.edgeMoves then out := argsAt v pc (depth+1) out
    else out := (regionParameters v pc).foldl (emit · (depth+1) ·) out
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
    if let some summary := v.memoryDisplay.content.loops[pc]? then
      if !v.edgeMoves then out := moveAt v (some summary.entryPC) pc depth out true
      if collapsible v summary then
        return loopFinalValues v summary depth (byteBuilder v summary depth out)
      if let some capture := byteCapture v pc then out := emit out depth capture
    out := emit out depth "for (;;) {"
    if !v.edgeMoves then out := argsAt v pc (depth+1) out
    else out := (regionParameters v pc).foldl (emit · (depth+1) ·) out
    out := renderAt v (pc+1) (depth+1) out body
    out := emit out (depth+1) ("if " ++ condition v j false ++ " { break }")
    out := otherTarget v j pc (depth+1) k out
    if v.edgeMoves then out := moveAt v (some j) pc (depth+1) out
    return emit out depth "}"

end Decompiler.RegionText

namespace Decompiler

private def readingPrefix (size : Nat) (tree : Region) : Option Region :=
  if size == tree.size then some tree else if size == 0 then some (.ops #[]) else
  match tree with
  | .seq a b =>
      if size ≤ a.size then readingPrefix size a
      else (readingPrefix (size-a.size) b).map (.seq a ·)
  | .payloadCases cases body => (readingPrefix size body).map (.payloadCases cases ·)
  | .ops ops => do
      let mut pos := 0
      let mut kept := #[]
      for instruction in ops do
        if pos == size then return .ops kept
        guard (pos+instruction.size ≤ size)
        kept := kept.push instruction
        pos := pos+instruction.size
      guard (pos == size)
      return .ops kept
  | _ => none

/-- Annotate a literal suffix only after checking the physical image: its
    first instruction follows a closed fallthrough, it has no JUMPDEST, and
    the CBOR trailer starts at an instruction boundary. The retained region
    is re-encoded and compared with the original prefix before rendering.
    Executable/SSA views continue to expose every original byte. -/
private def detachedReadingSuffix (tree : Region) (lines : Array SSA.Line) :
    Option (Region × List String) := do
  guard (!lines.isEmpty && lines[0]?.any (·.pc == 0))
  let ops := lines.map (·.instruction)
  let layout ← tree.encode 0
  guard (layout.ops == ops)
  let mut pos := 0
  for line in lines do
    guard (line.pc == pos)
    pos := pos+line.instruction.size
  let bytes : ByteArray := ⟨(ops.toList.flatMap Instr.encode).toArray⟩
  let aux ← Reading.Auxdata.parse bytes
  let auxIndex ← lines.findIdx? (·.pc == aux.start)
  -- Find the earliest detached start after the last legal jump target. This
  -- also preserves literal-pool bytes preceding the recognized trailer.
  let mut floor := 1
  for (instruction,k) in ops.toList.zipIdx do
    if instruction.opcode == 0x5b then floor := k+1
  let lo ← (List.range (auxIndex+1)).find? fun k => floor ≤ k &&
    (ops[k-1]?).any (fun i => SSA.boundaryAfter i && i.opcode != 0x57)
  guard (Reading.detached ops lo ops.size)
  let first := (← lines[lo]?).pc
  let retained ← readingPrefix first tree
  let checked ← retained.encode 0
  guard (checked.ops == ops.extract 0 lo)
  let data := if first < aux.start then
    [s!"data [{first}, {aux.start}) = " ++ hex (bytes.extract first aux.start).toList] else []
  return (retained,data ++
    [s!"metadata [{aux.start}, {bytes.size}) " ++ "{ " ++ String.intercalate ", " aux.fields ++ " }"])

def sourceRegionText (tree : Region) (lines : Array SSA.Line) (view : Projection.View)
    (prepared := false) : String := Id.run do
  let view := if prepared then view else RegionText.withCollapsedExits view
  if view.readingFallback then
    let bytes : ByteArray := ⟨(lines.toList.flatMap (fun l => l.instruction.encode)).toArray⟩
    return Reading.executableRows (IR.Body.ofBytes bytes)
  let start := (lines[0]?.map (·.pc)).getD 0
  let (body,annotations) := (detachedReadingSuffix tree lines).getD (tree,[])
  let result := RegionText.renderAt view start 0 #[] body
  let result := if annotations.isEmpty then result else result ++ #[""] ++ annotations.toArray
  return if result.isEmpty && lines.isEmpty then "stop  // implicit end of code"
  else if result.isEmpty then
    let bytes : ByteArray := ⟨(lines.toList.flatMap (fun l => l.instruction.encode)).toArray⟩
    Reading.executableRows (IR.Body.ofBytes bytes)
  else String.intercalate "\n" result.toList

def renderSourceRegion (tree : Region) (lines : Array SSA.Line) (edgeMoves := false) (mode : IR.MemoryMode := .concrete) (flow : IR.DefUse := {})
    (ranges : Option MemoryRangeFlow.Plan := none)
    (display : Option (MemoryPresentation.Plan × IR.DefUse) := none)
    (profile : Reading.Profile := .unrestricted) : String := Id.run do
  let view := Projection.build tree lines (mode := mode) (flow := flow) (ranges := ranges) (display := display) (profile := profile)
  if !edgeMoves then return sourceRegionText tree lines view
  let view := {view.withReadingNames lines with edgeMoves := true}
  return view.emitArguments
    (fun v => BlockArguments.fragments (sourceRegionText tree lines v (prepared := true)))
    (prepare := fun v => RegionText.withCollapsedExits v.finalize)

end Decompiler
