import Decompiler.Graph.Flow
import Decompiler.Memory.Text
import Decompiler.Memory.Presentation
import Decompiler.Memory.BufferFlow
import Decompiler.Region
import Decompiler.Simplify
import Decompiler.IR.Mask
import Decompiler.IR.DefUse
import Decompiler.Opcode
import Decompiler.Phi
import Decompiler.Payload
import Decompiler.Reading.WordSources
import Decompiler.BlockArguments
import Decompiler.Reading.Destinations
import Decompiler.Reading.ByteText
import Decompiler.Reading.ScalarViews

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
  flow : IR.DefUse := {}
  memoryMode : IR.MemoryMode := .concrete
  memoryWriters : Std.HashSet Nat := {}
  memoryDisplay : MemoryPresentation.Plan := {}
  rows : Std.HashMap Nat Line := {}
  names : Std.HashMap Ref String := {}
  regionSources : Std.HashMap Nat Reading.Operand.WordSources := {}
  escapingParams : Std.HashSet Ref := {}
  demanded : Std.HashSet Ref := {}
  incoming : Std.HashMap Nat (Array Incoming) := {}
  jumpStacks : Std.HashMap Nat Stack := {}
  live : Std.HashSet Ref := {}
  depths : Std.HashMap Nat (List Nat) := {}
  /-- Reading-only result demand after replacing physical loops with byte
      producers. `none` retains every original cursor update conservatively. -/
  loopResults : Option (Std.HashMap Nat (List Nat)) := none
  uses : Std.HashMap Ref Nat := {}
  values : Std.HashMap Nat (Expr × Nat) := {}
  locals : Std.HashMap Nat Expr := {}
  /-- Nullary samples whose sole printed use is at a checked source position.
      The expression stays an SSA reference to the original checkpoint;
      this set only selects its reading spelling. -/
  inlineSamples : Std.HashSet Nat := {}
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
  hashInputs : Std.HashMap Nat (List (IR.Flow.Operand ⊕ Expr)) := {}
  allLive : Bool := false
  payloadCases : Std.HashMap Nat (List (List UInt8)) := {}

def View.memoryRule (v : View) (pc : Nat) : IR.Flow.Rule :=
  if v.memoryDisplay.aligned then v.memoryMode.ruleAt pc else {}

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
      if let some inputs := if v.flow.enabled then v.flow.operationInputs[l.pc]? else none then
        -- DefUse already removed replaced memory operands and reconciled
        -- a physical store RHS with the byte capture that evaluates it.
        -- Re-adding either here would revive the same false multiple use.
        -- A discharged JUMP/JUMPI target is the first input in this graph.
        work := (if discharged.contains l.pc then inputs.drop 1 else inputs) ++ work
      else
        let omitted := v.memoryDisplay.omitInputs l.pc op
        work := (l.inputs.zipIdx.filterMap fun (ref,k) =>
          if omitted.contains k || (discharged.contains l.pc && k == 0) then none
          else some ref) ++ v.memoryDisplay.contentUsesWithRows l.pc (v.rows[·]?) ++ work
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
        if let some original := v.flow.copies[pc]? then work := original :: work
        else if pureWord line.instruction.opcode then
          work := (if v.flow.enabled then v.flow.operationInputs.getD pc line.inputs
            else line.inputs) ++ work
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
    local dependencies available without following stack-shifting cycles.
    Later rendering can demand additional entry slots, so this availability
    includes conservative interface words whose physical memory use was
    replaced by a byte value. CALLDATALOAD and canonical copy sources need
    the same treatment as pure arithmetic. -/
private def keepExportedWords (img : Graph.Image) (flow : IR.DefUse)
    (live : Std.HashSet Ref) : Std.HashSet Ref := Id.run do
  let mut needed := live
  for block in img.blocks do
    let some last := block.lines.back? | continue
    if SSA.boundaryAfter last.instruction && ![0x56,0x57].contains last.instruction.opcode then continue
    for r in block.exitStack.words do
      if r matches .word _ then needed := needed.insert r
    for line in block.lines.reverse do
      if needed.contains (.word line.pc) then
        let inputs := match flow.copies[line.pc]? with
          | some ref => [ref]
          | none => if IR.DefUse.immutable line.instruction.opcode then line.inputs else []
        for r in inputs do
          if r matches .word _ then needed := needed.insert r
  return needed

private def Expr.entryRefs : Expr → List Ref
  | .ref r@(.entry ..) => [r]
  | .ref _ | .lit _ | .sampledHash _ => []
  | .unary _ a | .sampledUnary _ _ a => Expr.entryRefs a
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

/-- Discharge a conservative live-out mark only when the physical stack
    wiring shows that every remaining copy is discarded before any use.
    Inspect actual literal successors, never guessed jump targets. Unknown
    destinations, backedges, another branch, or the scan budget retain the
    binding. A terminal is safe only after checking its input operands.

    This small reading check handles a common pattern: DUP a return-data
    size for a bounds guard, then POP the spare on success and REVERT with
    unrelated operands on failure. A global def-use budget may otherwise
    conservatively export that spare even though neither arm reads it. -/
private def discardedOnExit (v : View) (img : Graph.Image) (producer : Nat) : Bool := Id.run do
  let some owner := v.owners[producer]? | return false
  let some block := img.blockIndex[owner]?.bind (img.blocks[·]?) | return false
  let sampled (r : Ref) := v.flow.original r == .word producer
  if !block.exitStack.words.any sampled then return true
  let some last := block.lines.back? | return false
  if (HaltOp.decode? last.instruction.opcode).isSome then return true
  let mut successors := []
  if last.instruction.opcode == 0x56 || last.instruction.opcode == 0x57 then
    let some (_,target) := block.literal? | return false
    if img.labels.contains target then successors := [target]
    if last.instruction.opcode == 0x57 then successors := block.nextPC :: successors
  else successors := [block.nextPC]
  for target in successors do
    -- Falling past the image terminates the frame. A missing interior
    -- block, however, is not evidence that the outgoing value is dead.
    if target ≥ img.offsets.back! then continue
    if target ≤ last.pc then return false
    let some next := img.blockIndex[target]?.bind (img.blocks[·]?) | return false
    let mut stack := block.exitStack
    let mut discarded := false
    for line in next.lines.toList.take 64 do
      let (actual,after) := SSA.bind line.pc stack line.instruction
      let op := line.instruction.opcode
      if !stackMove op && actual.inputs.any sampled then return false
      stack := after
      if !stack.words.any sampled || (HaltOp.decode? op).isSome then
        discarded := true
        break
      if op == 0x56 || op == 0x57 then break
    if !discarded then return false
  return true

/-- Inline a nullary sample only at a consumer that preserves its sampling
    position. GAS needs physical adjacency, including invisible PUSH/POP
    instructions. RETURNDATASIZE may cross ordinary instructions in the same
    block, but never a CALL/CREATE or an edge. Follow single-use expressions
    to their final consumer: checking only the first arithmetic use could
    otherwise move a sample beyond a later state change.

    This is reading metadata only. No instruction or gas checkpoint is
    removed from the executable HIR or its optimized execution plan. -/
private def inlineNullarySamples (v : View) (lines : Array Line) (img : Graph.Image) : View := Id.run do
  if !v.flow.enabled then return v
  let mut samples := v.inlineSamples
  for line in lines do
    let op := line.instruction.opcode
    if op != 0x5a && op != 0x3d then continue
    if v.flow.localUses.getD line.pc 0 != 1 || v.flow.captured.contains line.pc then continue
    if v.flow.liveOut.contains line.pc && !discardedOnExit v img line.pc then continue
    -- This is the same projected operand graph that established the count
    -- above. Physical operands can include an already removed memory
    -- address, or omit a new byte query's scalar dependency.
    let some consumer := v.flow.localConsumer[line.pc]? | continue
    let mut finalUse := consumer
    let mut complete := false
    for _ in [:lines.size+1] do
      let some next := v.flow.single[finalUse]? | complete := true; break
      if next ≤ finalUse then break
      finalUse := next
    -- `edgeSingle` can defer an exported pure expression without adding a
    -- `flow.single` edge. If this apparent endpoint is itself substituted,
    -- its real textual use may be in a successor block. Keep the sample;
    -- the same-block policy must cover that second inlining mechanism too.
    if !complete || v.values.contains finalUse || finalUse ≤ line.pc ||
        v.owners[line.pc]? != v.owners[consumer]? ||
        v.owners[line.pc]? != v.owners[finalUse]? then continue
    if op == 0x5a then
      if consumer != line.pc+line.instruction.size || finalUse != consumer then continue
    else if lines.any (fun other => line.pc < other.pc && other.pc < finalUse &&
        [0xf0,0xf1,0xf2,0xf4,0xf5,0xfa].contains other.instruction.opcode) then continue
    samples := samples.insert line.pc
  return {v with inlineSamples := samples}

def build (tree : Region) (lines : Array Line) (placed : Graph.Hints := {})
    (discharged : Std.HashSet Nat := {}) (mode : IR.MemoryMode := .concrete) (flow : IR.DefUse := {})
    (ranges : Option MemoryRangeFlow.Plan := none)
    (display : Option (MemoryPresentation.Plan × IR.DefUse) := none) : View := Id.run do
  let code := lines.map (·.instruction)
  let start := (lines[0]?.map (·.pc)).getD 0
  let source : ByteArray := ⟨(code.toList.flatMap Instr.encode).toArray⟩
  let img := Graph.indexAt start source code.toList
  let (memoryDisplay,flow) := match display with
    | some prepared => prepared
    | none =>
      let buffers := MemoryBuffer.analyze tree source lines ranges
      let content := MemoryBytes.analyze tree source lines ranges
      let plan := MemoryPresentation.build source lines mode ranges buffers content
      (plan,plan.flow source lines mode flow)
  let cases := Std.HashMap.ofList (((tree.encode start).map (·.dispatch.toList) |>.getD []).map fun (pc,d) => (pc,d.targets))
  let cases := placed.fold (fun acc pc xs => acc.insert pc ((acc.getD pc [] ++ xs).eraseDups)) cases
  let mut v : View := {flow,memoryMode := mode,memoryDisplay, memoryWriters := mode.writers, incoming := predecessors img cases, payloadCases := Std.HashMap.ofList tree.payloads}
  for b in img.blocks do
    v := {v with blockEnds := v.blockEnds.insert b.pc b.nextPC}
    if let some last := b.lines.back? then
      if [0x56,0x57].contains last.instruction.opcode then
        v := {v with jumpStacks := v.jumpStacks.insert last.pc b.exitStack}
    for l in b.lines do v := {v with owners := v.owners.insert l.pc b.pc}
  for line in lines do v := {v with rows := v.rows.insert line.pc line}
  v := demand v lines discharged
  let interfaceWords := keepExportedWords img flow {}
  -- The rewritten operation-use graph may discard an address calculation
  -- while a conservative block/loop interface still carries its value.
  -- Such an interface must have an expression or a source binding. Revive
  -- only its explicit exported producers and their local dependency closure,
  -- rather than restoring all removed raw memory operands. This also covers
  -- interfaces requested by a later `emitArguments` rendering round.
  let mut revived : Std.HashSet Ref := {}
  let mut dead := flow.dead
  for ref in interfaceWords.toList do
    if let .word pc := ref then
      if dead.contains pc then revived := revived.insert ref
      dead := dead.erase pc
  -- Restoring an interface producer can add a use of an otherwise inlined
  -- sample. Close only these newly restored roots, then retain their sample
  -- leaves at their original source sites. Without this step, a restored
  -- address expression could re-evaluate an SLOAD after a later SSTORE.
  for line in lines.reverse do
    if revived.contains (.word line.pc) then
      let inputs := match flow.copies[line.pc]? with
        | some ref => [ref]
        | none => if IR.DefUse.immutable line.instruction.opcode then line.inputs else []
      for ref in inputs do
        if ref matches .word _ then revived := revived.insert ref
  let mut flow := {flow with dead}
  for ref in revived.toList do
    if let .word pc := ref then
      if let some row := v.rows[pc]? then
        if !pureWord row.instruction.opcode && !literal row.instruction.opcode then
          flow := {flow with single := flow.single.erase pc,captured := flow.captured.insert pc}
  v := {v with flow,live := interfaceWords.fold (fun live ref => live.insert ref) v.live}
  for l in lines do
    let opc := l.instruction.opcode
    let rule := v.memoryRule l.pc
    if v.memoryDisplay.content.loads.contains l.pc then continue
    -- These identities were joined over every reached incoming state and
    -- published only after the byte frontend closed. Their source samples
    -- are pinned by Plan.flow; reusing the value therefore never repeats an
    -- SLOAD across effects or reconstructs a value from a different epoch.
    if let some alias := v.memoryDisplay.content.scalarAliases[l.pc]? then
      match alias with
      | .lit _ =>
        v := {v with values := v.values.insert l.pc (alias,1)}
        continue
      | .ref ref@(.word _) =>
        v := {v with values := v.values.insert l.pc (expr v (flow.original ref),1)}
        continue
      | _ => pure ()
    if let some rhs := flow.copies[l.pc]? then
      if !flow.liveOut.contains l.pc then
        v := {v with values := v.values.insert l.pc (expr v rhs,1)}
        continue
    let deadHere := flow.enabled && flow.dead.contains l.pc
    if opc == 0x20 && flow.single.contains l.pc then
      if let some ops := rule.bytes then
        let refs := flow.byteRefs.getD l.pc []
        let parts := ops.zipIdx.map fun (op,k) => match refs[k]?.join with
          | some ref => Sum.inr (expr v ref)
          | none => Sum.inl op
        v := {v with hashInputs := v.hashInputs.insert l.pc parts,values := v.values.insert l.pc (.sampledHash l.pc,1)}
        continue
    if (opc == 0x35 || IR.DefUse.ordered opc) && flow.single.contains l.pc then
      if let [r] := l.inputs then
        v := {v with values := v.values.insert l.pc (.sampledUnary l.pc opc (expr v r),2)}
        continue
    if pureWord opc || opc == 0x51 then
      if let some w := rule.word then
        if let .literal n := w then v := {v with values := v.values.insert l.pc (.lit n,1)}
        continue
    if literal opc then
      v := {v with values := v.values.insert l.pc (.lit (UInt256.ofNat l.instruction.pushedValue),1)}
    else if pureWord opc && (v.allLive || v.live.contains (.word l.pc)) && !deadHere then
      let args := l.inputs.map (expr v)
      let cost := 1 + l.inputs.foldl (fun n r => n + match r with
        | .word pc => (v.values[pc]?.map (·.2)).getD 1
        | _ => 1) 0
      let e := match args with
        | [a] => (Expr.reduceUnary opc a).val
        | [a,b] => (Expr.reduceBinary opc a b).val
        | [a,b,c] => Expr.foldTernary opc a b c
        | _ => Expr.ref (.word l.pc)
      let rec orderedSampleOK : Nat → Nat → Expr → Bool
        | 0,_,_ => false
        | _+1,_,(.ref _) | _+1,_,(.lit _) => true
        | n+1,limit,(.sampledHash pc) =>
          (v.hashInputs[pc]?.getD []).all fun
            | .inl _ => true
            | .inr a => orderedSampleOK n limit a
        | n+1,limit,(.sampledUnary site op a) =>
          (!IR.DefUse.ordered op || limit ≤ site) && orderedSampleOK n limit a
        | n+1,limit,(.unary _ a) => orderedSampleOK n limit a
        | n+1,limit,(.binary _ a b) => orderedSampleOK n limit a && orderedSampleOK n limit b
        | n+1,limit,(.ternary _ a b c) =>
          orderedSampleOK n limit a && orderedSampleOK n limit b && orderedSampleOK n limit c
      let ownerEffect := (v.owners[l.pc]?.bind (flow.blockEffect[·]?)).getD 0
      let edgeSingle := !v.allLive && cost ≤ 12 && v.uses.getD (.word l.pc) 0 ≤ 1 &&
        flow.localUses.getD l.pc 0 == 0 && flow.exportUses.getD l.pc 0 ≤ 1 && !flow.captured.contains l.pc &&
        orderedSampleOK (v.hashInputs.size + 16) ownerEffect e
      if let .lit _ := e then v := {v with values := v.values.insert l.pc (e,1)}
      else if (if flow.enabled then flow.single.contains l.pc || edgeSingle else !v.allLive && cost ≤ 12 && v.uses.getD (.word l.pc) 0 ≤ 1) then
        v := {v with values := v.values.insert l.pc (e,cost)}
      else v := {v with locals := v.locals.insert l.pc e}
  return inlineNullarySamples {v with escapingParams := escaping v img} lines img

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
  -- A recognized header expression carries a useful data role. Names still
  -- identify the actual producers; recognizing a representation never
  -- assumes a particular storage slot or an initialized contract state.
  for (pc,value) in v.locals.toList do
    if let some head := Reading.ScalarViews.packedLength? value then
      names := names.insert (.word pc) s!"length{pc}"
      if let .ref (.word producer) := head then
        names := names.insert (.word producer) s!"storageHead{producer}"
  for (pc,value) in v.locals.toList do
    if let .binary 4 (.binary 1 left right) (.lit divisor) := value then
      if divisor == 32 then
        let length := if left == .lit 31 then some right
          else if right == .lit 31 then some left else none
        if let some (.ref ref) := length then
          if (names[ref]?).any (·.startsWith "length") then
            names := names.insert (.word pc) s!"wordCount{pc}"
  for (pc,value) in v.locals.toList do
    if let .binary 2 left right := value then
      let count := if left == .lit 32 then some right
        else if right == .lit 32 then some left else none
      if let some (.ref ref) := count then
        if (names[ref]?).any (·.startsWith "wordCount") then
          names := names.insert (.word pc) s!"paddedLength{pc}"
  return {v with names}

def entryParam (v : View) (pc d : Nat) : String :=
  if v.edgeMoves || v.formalInputs then (BlockArguments.Parameter.mk (.block pc) d).mark else s!"in@{pc}[{d}]"

def opcodeParam (v : View) (pc d : Nat) : String :=
  if v.edgeMoves || v.formalInputs then (BlockArguments.Parameter.mk (.instruction pc) d).mark else s!"stack@{pc}[{d}]"

def refName (v : View) : Ref → String
  | r@(.entry b d) => v.names.getD r (entryParam v b d)
  | .word pc => Id.run do
    if let some name := v.names[Ref.word pc]? then return name
    if let some w := (v.memoryRule pc).word then
      unless w matches .argument _ do return w.text
    return ((v.rows[pc]?).bind fun l => environment l.instruction.opcode).getD s!"v{pc}"

private def numeral (v : UInt256) : String :=
  if v.toNat < 10 then toString v.toNat else "0x" ++ (String.ofList (Nat.toDigits 16 v.toNat)).toLower

private partial def printWith (v : View) (hash : Nat → String) (value : Expr) : String :=
  if let some header := Reading.ScalarViews.packedLength? value then
    let head := printWith v hash header
    "((" ++ head ++ " & 1) == 0 ? ((" ++ head ++ " & 0xff) / 2) : (" ++ head ++ " / 2))"
  else match value with
  | .ref r => match r with
    | .word pc =>
      if v.inlineSamples.contains pc then
        "evm." ++ ((v.rows[pc]?).map (fun l => (instrName l.instruction).toLower)).getD "sample" ++ "()"
      else refName v r
    | _ => refName v r
  | .lit n => numeral n
  | .sampledHash site => hash site
  | .sampledUnary _ op a => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++ printWith v hash a ++ ")"
  | .unary op a =>
    if op == 0x15 then "iszero(" ++ printWith v hash a ++ ")"
    else (instrName ⟨op,[]⟩).toLower ++ "(" ++ printWith v hash a ++ ")"
  | .binary op a b =>
    let x := printWith v hash a
    let y := printWith v hash b
    let infixOp : Option String := match op with
      | 0x01 => some "+" | 0x02 => some "*" | 0x03 => some "-"
      | 0x10 => some "<" | 0x11 => some ">" | 0x14 => some "=="
      | 0x16 => some "&" | 0x17 => some "|" | 0x18 => some "^"
      | _ => none
    match infixOp with
    | some sym => "(" ++ x ++ " " ++ sym ++ " " ++ y ++ ")"
    | none => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++ x ++ ", " ++ y ++ ")"
  | .ternary op a b c => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++
      String.intercalate ", " [printWith v hash a,printWith v hash b,printWith v hash c] ++ ")"

/-- Pin a pure producer only if an occurrence actually needs to refer to its
    result later. Loads and CALLs already have one source-addressed binding. -/
def View.pinWord (v : View) (pc : Nat) : View :=
  let rec go : Nat → Nat → View
    | 0,_ => v
    | n+1,p => match v.values[p]? with
      | some (.lit _,_) | none => v
      | some (.ref (.word src),_) => if src == p then v else go n src
      | some (.ref _,_) => v
      | some (e,_) => {v with values := v.values.erase p,locals := v.locals.insert p e}
  go 8 pc

def View.sourceExpr (v : View) : Reading.Operand.WordSource → Option Expr
  | .literal w => some (.lit w)
  | .producer pc => do
    if let some (e,_) := v.values[pc]? then
      if e matches .lit _ | .ref _ then return e
      failure
    let row ← v.rows[pc]?
    guard (row.output == some (.word pc) && (!pureWord row.instruction.opcode || v.locals.contains pc))
    return .ref (.word pc)

private def boundExpr (v : View) (e : Expr) :=
  let rhs := if v.bindings.isEmpty then e else e.substitute (v.bindings[·]?)
  rhs.propagateMasks v.flow.refMask

/-- Hash arguments belong to the same physical block. Expanding a sampled
    hash only formats its captured operands. Each nested hash precedes its use. -/
private def printExpr (v : View) (e : Expr) : String :=
  let rec show_ : Nat → Expr → String
    | 0,x => printWith v (fun p => s!"v{p}") x
    | n+1,x => printWith v (fun pc => Id.run do
        let some parts := v.hashInputs[pc]? | return s!"v{pc}"
        let data := parts.map fun
          | .inl op => op.text
          | .inr expr_ => show_ n (boundExpr v expr_)
        let bytes := if data.isEmpty then "empty" else String.intercalate " ++ " (data.map ("be32(" ++ · ++ ")"))
        return "keccak256(" ++ bytes ++ ")") x
  show_ (v.hashInputs.size+1) e

def formatExpr (v : View) (e : Expr) : String := printExpr v (boundExpr v e)

/-- Scalars embedded in captured byte values use the original producer
    substitutions as well as the surrounding edge/block bindings. Keep the
    convention shared by ordinary byte captures and explicit byte builders. -/
def byteScalarExpr (v : View) (value : Expr) : Expr :=
  boundExpr v (value.substitute fun r =>
    match r with | .word pc => (v.values[pc]?).map (·.1) | _ => none)

def byteScalarText (v : View) (value : Expr) : String :=
  printExpr v (byteScalarExpr v value)

/-- Byte operands use the same scalar bindings as the surrounding listing.
    Source arrays are mentioned only at their capture checkpoint; subsequent
    consumers name the saved value, so a CALL cannot change an old returndata
    expression underneath a later use. -/
def byteText (v : View) (value : MemoryBytes.Value) : String :=
  let showScalar := byteScalarText v
  let rec show_ : MemoryBytes.Value → String
    | .source .returndata _ offset size =>
      -- RETURNDATACOPY has a source bounds check even when size is zero.
      -- An ordinary padded slice would silently turn failure into bytes.
      "return_data_slice(" ++ showScalar offset ++ ", " ++ showScalar size ++ ")"
    | .source kind site offset size =>
      let source := match kind with
        | .externalCode =>
          let address := (v.rows[site]?.bind (·.inputs[0]?)).map (fun r => showScalar (expr v r)) |>.getD "?"
          "code_at(" ++ address ++ ")"
        | _ => kind.text
      source ++ "[" ++ showScalar offset ++ ", length=" ++ showScalar size ++ "]"
    | .concat a b => "(" ++ show_ a ++ " ++ " ++ show_ b ++ ")"
    | .slice a p n => "pad_slice(" ++ show_ a ++ ", " ++ showScalar p ++ ", " ++ showScalar n ++ ")"
    | .select condition yes no => "(" ++ showScalar condition ++ " != 0 ? " ++ show_ yes ++ " : " ++ show_ no ++ ")"
    | other => other.text showScalar
  show_ value

/-- Scalar names are a presentation choice; recover their already checked
    definitions before an interval or whole-word shape query. -/
def byteAnalysisValue (v : View) (pc : Nat) (value : MemoryBytes.Value) : MemoryBytes.Value :=
  let names := v.memoryDisplay.content.scalarNames.getD pc []
  value.substitute fun ref => match ref with
    | .word producer => (names.find? (·.2 == producer)).map (·.1)
    | _ => none

private def byteContext (v : View) (pc : Nat) : Reading.ByteText.Context :=
  let names := v.memoryDisplay.content.scalarNames.getD pc []
  let named := MemoryBytes.ScalarNames.scalar names
  {
    -- Reusing a computed name must not hide arithmetic relationships from
    -- the interval checker. Expand only the definitions available at this
    -- actual consumer; format the result through the same name table again.
    analyze := byteAnalysisValue v pc
    prepare := fun e => byteScalarExpr v (named e)
    scalarText := printExpr v
    legacyText := fun value => byteText v (MemoryBytes.ScalarNames.value names value)
    abiOffset := fun value => Id.run do
      if !(v.rows[pc]?).any (·.instruction.opcode == 0xf3) then return false
      let value := match value with
        | .saved producer size =>
          if size == MemoryBytes.numeral 32 then
            (v.memoryDisplay.content.captures[producer]?).getD .empty
          else .empty
        | other => other
      match value with
      | .word expression =>
        return MemoryBytes.normalize (byteScalarExpr v (named expression)) == MemoryBytes.numeral 32
      | _ => return false
    sourceText := fun kind site offset size =>
      match kind with
      | .returndata => "return_data_slice(" ++ offset ++ ", " ++ size ++ ")"
      | _ =>
        let source := match kind with
          | .externalCode =>
            let address := (v.rows[site]?.bind (·.inputs[0]?)).map
              (fun r => byteScalarText v (expr v r)) |>.getD "?"
            "code_at(" ++ address ++ ")"
          | _ => kind.text
        source ++ "[" ++ offset ++ ", length=" ++ size ++ "]"
  }

def byteCode (v : View) (pc : Nat) (value : MemoryBytes.Value) : Reading.ByteText.Code :=
  Reading.ByteText.render (byteContext v pc) pc value

def byteAssignment (v : View) (pc : Nat) (value : MemoryBytes.Value) (target : String) : String :=
  Reading.ByteText.renderAssignment (byteContext v pc) pc value target

def byteCapture (v : View) (pc : Nat) : Option String :=
  (v.memoryDisplay.content.captures[pc]?).map fun value =>
    byteAssignment v pc value s!"bytes{pc}"

private def byteConsumerWith (v : View) (pc : Nat) (op : UInt8) (args : List String)
    (lhs data : String) : Option String := do
  let arg (i : Nat) := args[i]?.getD "?"
  if op == 0x20 then return lhs ++ "keccak256(" ++ data ++ ")"
  if op == 0xf3 || op == 0xfd then
    let cases := v.payloadCases.getD pc []
    if op == 0xfd && !cases.isEmpty then
      -- Keep exact-byte payload annotations: noncanonical padding must still
      -- fall through to the original recovered bytes rather than an ABI value.
      return "revert_bytes(match_bytes(" ++ data ++ ", cases = [" ++
        String.intercalate ", " (cases.map Payload.describe) ++ "], otherwise = original))"
    return (if op == 0xf3 then "return_bytes(" else "revert_bytes(") ++ data ++ ")"
  if 0xa0 ≤ op && op ≤ 0xa4 then
    return "log" ++ toString (op.toNat-0xa0) ++ "(" ++ String.intercalate ", " (data :: args.drop 2) ++ ")"
  if op == 0xf0 || op == 0xf5 then
    return lhs ++ (if op == 0xf0 then "evm.create(" else "evm.create2(") ++
      "value=" ++ arg 0 ++ ", init_code=" ++ data ++
      (if op == 0xf5 then ", salt=" ++ arg 3 else "") ++ ")"
  let i ← MemoryBytes.consumerIndex op
  guard ([0xf1,0xf2,0xf4,0xfa].contains op)
  let name := if op == 0xf1 then "call" else if op == 0xf2 then "callcode"
    else if op == 0xf4 then "delegatecall" else "staticcall"
  let fields := ["gas=" ++ arg 0,"target=" ++ arg 1] ++
    (if i == 3 then ["value=" ++ arg 2] else []) ++
    ["input_data=" ++ data,"output_offset=" ++ arg (i+2),"output_size=" ++ arg (i+3)]
  return lhs ++ "evm." ++ name ++ "(\n    " ++ String.intercalate ",\n    " fields ++ "\n)"

private def byteConsumer (v : View) (pc : Nat) (op : UInt8) (args : List String)
    (lhs : String) (value : MemoryBytes.Value) : Option String := do
  let code := byteCode v pc value
  return code.finish (← byteConsumerWith v pc op args lhs code.value)

private def reusable (start stop : Nat) : Expr → Nat
  | .ref (.entry b _) => if start == b then 100 else 1
  | .ref (.word pc) => if start ≤ pc && pc < stop then 100 else 1
  | .lit _ => 1
  | .sampledHash _ => 100
  | .sampledUnary _ op a => (if IR.DefUse.ordered op then 100 else 1)+reusable start stop a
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
        demanded := v.demanded.insert ref
        nextValue := v.nextValue+1}
      changed := true
    else if !v.demanded.contains ref then
      v := {v with escapingParams := v.escapingParams.insert ref, demanded := v.demanded.insert ref}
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
    if reusable pc stop e == 1 && !v.demanded.contains r then
      v := {v with bindings := v.bindings.insert r e}
  return v

def View.atBlock (v : View) (pc : Nat) : View :=
  v.withSources pc (v.regionSources.getD pc #[])

def View.afterMoves (v : View) (pc : Nat) (from_ : Origins) : View :=
  {(v.generic.atOrigins pc from_).atBlock pc with assigned := some pc}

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
  let rule := v.memoryRule l.pc
  if v.inlineSamples.contains l.pc then return none
  if v.flow.dead.contains l.pc && !v.locals.contains l.pc &&
      !v.memoryDisplay.content.loads.contains l.pc then return none
  if v.values.contains l.pc && (v.flow.copies.contains l.pc || op == 0x20 || op == 0x35 || IR.DefUse.ordered op) then return none
  if op == 0x51 || pureWord op then
    if let some value := rule.word then
      unless value matches .argument _ do return none
  if op == 0x52 && v.memoryDisplay.hiddenStores.contains l.pc &&
      !v.memoryDisplay.buffers.captures.contains l.pc &&
      !v.memoryDisplay.content.captures.contains l.pc then return none
  let name := (instrName l.instruction).toLower
  let lhs := l.output.map (fun r => refName v r ++ " = ") |>.getD ""
  if let some value := v.memoryDisplay.content.loads[l.pc]? then
    let code := byteCode v l.pc value
    return some (code.finish (lhs ++ "decode32(" ++ code.value ++ ")"))
  if let some value := v.memoryDisplay.content.consumers[l.pc]? then
    if let some line := byteConsumer v l.pc op args lhs value then return some line
  if let some capture := v.memoryDisplay.buffers.loads[l.pc]? then
    -- This is the value sampled by the last iteration, not a fresh memory
    -- read or a repeated evaluation of the source expression.
    return some (lhs ++ s!"lastWord{capture}")
  if let some offset := v.memoryDisplay.loads[l.pc]? then
    return some (lhs ++ s!"mem{offset}")
  let captureNames := (v.memoryDisplay.stores[l.pc]?.map (fun p => s!"mem{p}")).toList ++
    (v.memoryDisplay.buffers.captures[l.pc]?.map (fun p => s!"lastWord{p}")).toList
  if let first :: rest := captureNames then
    -- Capture the value exactly once at the writing occurrence. If raw byte
    -- consumers still need the memory effect, write that capture rather than
    -- evaluating the RHS (which may contain SLOAD) for a second time.
    let capture := first ++ " = " ++ (args[1]?.getD "?") ++
      String.join (rest.map fun name => "\n" ++ name ++ " = " ++ first)
    let bytes := if v.memoryDisplay.content.captures.contains l.pc then
      s!"\nbytes{l.pc} = be32({first})" else ""
    let effect := if v.memoryDisplay.memory.contains l.pc then
      "\nmstore(" ++ (args[0]?.getD "?") ++ ", " ++ first ++ ")" else ""
    return some (capture ++ bytes ++ effect)
  if let some captured := byteCapture v l.pc then
    if !v.memoryDisplay.memory.contains l.pc then return some captured
    let effect := if op == 0x52 then
        let scalar := do
          let .word rhs ← v.memoryDisplay.content.captures[l.pc]? | none
          let bound := byteScalarExpr v rhs
          -- A literal or an already sampled word can feed the physical
          -- store directly. Do not expand a sampled operation twice merely
          -- to avoid decode32(be32(...)); its byte capture remains the one
          -- evaluation shared by this write and subsequent byte consumers.
          match bound with
          | .ref (.word pc) =>
            if v.inlineSamples.contains pc then none else some (printExpr v bound)
          | .lit _ | .ref (.entry ..) => some (printExpr v bound)
          | _ => none
        "mstore(" ++ (args[0]?.getD "?") ++ ", " ++
          scalar.getD s!"decode32(bytes{l.pc})" ++ ")"
      else if op == 0x53 then
        "mstore8(" ++ (args[0]?.getD "?") ++ s!", byte_at(bytes{l.pc}, 0))"
      else (v.memoryMode.accessText v.memoryWriters op l.pc args lhs (explicitMemory := true)).getD ""
    return some (captured ++ (if effect.isEmpty then "" else "\n" ++ effect))
  if v.memoryDisplay.hiddenStores.contains l.pc && v.memoryDisplay.content.writes.contains l.pc then
    -- Even an unused copy can fail its returndata source check. Its byte
    -- materialization is dead, but this semantic check is still visible.
    if op == 0x3e then
      return some ("check_return_data_range(" ++ (args[1]?.getD "?") ++ ", " ++ (args[2]?.getD "?") ++ ")")
    return none
  let specialized := if op == 0xfd && rule.bytes.isNone && !(v.payloadCases.getD l.pc []).isEmpty then none
    else v.memoryMode.accessText v.memoryWriters op l.pc args lhs (multilineCalls := true)
      (explicitMemory := v.memoryDisplay.memory.contains l.pc) fun idx w =>
      let ref := if op == 0x51 then v.flow.copies[l.pc]? else (v.flow.byteRefs.getD l.pc [])[idx]?.join
      (ref.map fun r => formatExpr v (expr v r)).getD w.text
  if let some line := specialized then
    if v.memoryDisplay.memory.contains l.pc then
      if op == 0x52 && v.memoryDisplay.writers.contains l.pc then
        return some (line ++ s!"  // @{l.pc}")
      if let some origins := v.memoryDisplay.origins[l.pc]? then
        let sites := String.intercalate ", " (origins.map fun pc => s!"@{pc}")
        return some (line ++ "  // reaching writes: " ++ sites)
    return some line
  return if op == 0x5b then some s!"L{l.pc}:"
  else if let some halt := HaltOp.decode? op then
    some (haltText halt (fun n => args[n]?.getD "?") (v.payloadCases.getD l.pc []))
  else if op == 0x56 || op == 0x57 then
    let choose := Reading.matchDestination (args[0]?.getD "absent")
    some (if op == 0x57 then "if " ++ args[1]?.getD "absent" ++ " != 0 { " ++ choose ++ " }" else choose)
  else if stackMove op || literal op || (environment op).isSome then none
  else if pureWord op then (v.locals[l.pc]?).map fun e =>
    refName v (.word l.pc) ++ " = " ++ formatExpr v e
  else
    some (lhs ++ "evm." ++ name ++ "(" ++ String.intercalate ", " args ++ ")")

end Decompiler.Projection
