import Decompiler.Memory.RangeFlow
import Decompiler.Memory.BufferFlow
import Decompiler.Memory.ByteFlow
import Decompiler.IR.Memory
import Decompiler.IR.DefUse
import Decompiler.Memory.Text
import Decompiler.Reading.LayoutFacts
import Decompiler.Reading.SharedWindow
import Decompiler.Reading.CaptureDefinitions
import Decompiler.Analysis.Cooperation
import Decompiler.Memory.ResidualDemandFacts
import Decompiler.Memory.ResidualControlFacts
import Decompiler.Memory.ConstantWindow
import Decompiler.Memory.ContextWindow
import Decompiler.Memory.ErrorFrame
import Decompiler.Memory.PackedHashScan
import Decompiler.Memory.ObjectFrames
import Decompiler.Memory.OutputScan
import Decompiler.Memory.JoinedBytes
import Decompiler.Memory.WordArrays
import Decompiler.Memory.WordMoves
import Decompiler.Memory.ReturnWords
import Decompiler.Memory.ObjectForward
import Decompiler.Reading.CallData
import Decompiler.Reading.SampledWords

namespace Decompiler.MemoryPresentation
open EvmSemantics IR MemoryRange MemoryRangeFlow

/-- Read forwarding and materializing a memory effect are separate decisions.
    `loads` reads a value captured at every reaching store in `stores`.
    A store may both capture that value and belong to `memory`: later byte
    consumers still need its physical effect. Neither decision invalidates
    an existing checked word/byte operand at another instruction. -/
structure Plan where
  memory : Std.HashSet Nat := {}
  loads : Std.HashMap Nat Nat := {}
  stores : Std.HashMap Nat Nat := {}
  hiddenStores : Std.HashSet Nat := {}
  origins : Std.HashMap Nat (List Nat) := {}
  writers : Std.HashSet Nat := {}
  buffers : MemoryBuffer.Plan := {}
  content : MemoryBytes.FlowPlan := {}
  /-- Source capture equations from the same closed byte analysis, before
      presentation removes unused bindings. This table authorizes no printed
      name: a consumer may only inline an equation after checking its dynamic
      availability, snapshot lifetime and the replacement's dependencies.
      In particular, layouts can still mention an omitted capture when a
      forwarded scalar load makes that capture unnecessary at its old site. -/
  captureDefinitions : Std.HashMap Nat MemoryBytes.Value := {}
  constantWindows : Std.HashMap Nat ByteArray := {}
  contextWindows : Option ContextWindow.Table := none
  errorFrames : Std.HashMap Nat ErrorFrame.Frame := {}
  packedHashes : PackedHash.Plan := {}
  copyObjects : MemoryObjects.CopyPlan := {}
  wordFrames : MemoryObjects.FramePlan := {}
  wordSites : Std.HashMap Nat (Nat × Nat) := {}
  forwarding : MemoryObjects.Forward.Plan := {}
  returnWords : MemoryObjects.ReturnWords.Plan := {}
  frameOutputs : Std.HashMap Nat MemoryObjects.ReturnWords.Output := {}
  arrays : MemoryObjects.WordArrays.Plan := {}
  moves : MemoryObjects.WordMoves.Plan := {}
  dynamicABI : MemoryObjects.DynamicABI.Plan := {}
  outputBuffers : MemoryObjects.OutputBuffer.Plan := {}
  joinedBytes : MemoryObjects.JoinedBytes.Plan := {}
  terminalBytes : Std.HashMap Nat ByteArray := {}
  localWords : Std.HashMap Nat Reading.SampledWords.Read := {}
  callShapes : Std.HashMap Nat Reading.CallData.Shape := {}
  /-- Layout decisions belong to the same analyzed source generation as the
      byte facts. Both final dependency recovery and text generation consume
      these exact structured plans. Inputs prevent reuse for a nested byte
      value that happens to be printed at the same physical checkpoint. -/
  layoutInputs : Std.HashMap Nat MemoryBytes.Value := {}
  layouts : Std.HashMap Nat Reading.LayoutFacts.Plan := {}
  cooperation : Option Analysis.Cooperation.Report := none
  /-- Actual residual-reader/writer dependencies and precision-loss events
      from this plan's production source-edge traversal. -/
  residual : ResidualDemand.Result := {}
  aligned : Bool := true
  complete : Bool := true
  deriving Inhabited

private def single (r : Range) : Option Nat := if r.lo == r.hi then some r.lo else none

private def nonempty (windows : List Window) : List Window := windows.filter (·.size.hi != 0)

private def flowWindow (w : Flow.Window) : Window :=
  ⟨(w.offset.map Range.exact).getD Range.top,(w.size.map Range.exact).getD Range.top⟩

/-- Missing range certificates preserve the original conservative byte
    representation. Literal source operands and existing checked operands
    still give exact windows; numeric candidate lists are never consulted. -/
private def fallback (body : Body) (lines : Array SSA.Line) (mode : MemoryMode) :
    Array Row × Array (List Nat) := Id.run do
  let mut rows := Array.replicate body.statements.size ({} : Row)
  let mut edges := Array.replicate body.statements.size ([] : List Nat)
  let mut constants : Std.HashMap SSA.Ref UInt256 := {}
  for line in lines do
    let i := body.atPC (UInt256.ofNat line.pc)
    let args := line.inputs.map fun r =>
      {range := (constants[r]?.map (Range.exact ∘ UInt256.toNat)).getD Range.top : Value}
    let s : State := {stack := args}
    let mut row := observe s i
    let rule := mode.ruleAt line.pc
    if let some p := rule.offset then
      if i.action == .state .memoryLoad then
        row := {row with offset := some p,range := Range.exact p,reads := [⟨Range.exact p,Range.exact 32⟩]}
      if i.action == .state .memoryStore then
        row := {row with offset := some p,range := Range.exact p,writes := [⟨Range.exact p,Range.exact 32⟩]}
      if i.action == .hash || i.action == .system .RETURN || i.action == .system .REVERT ||
          (0xa0 ≤ line.instruction.opcode && line.instruction.opcode ≤ 0xa4) then
        let width := (rule.size.map Range.exact).getD ((row.reads.head?.map (·.size)).getD Range.top)
        row := {row with offset := some p,range := Range.exact p,reads := [⟨Range.exact p,width⟩]}
    if let some call := rule.call then
      row := {row with reads := [flowWindow call.input],writes := [flowWindow call.output]}
    rows := rows.setIfInBounds line.pc row
    -- SSA inputs are uses, not a physical stack prefix: DUP has one input
    -- and SWAP has two even when their stack-depth requirement is larger.
    -- Testing stack height here would cut valid paths at DUP2/SWAP2, leaving
    -- later scalar reads disconnected from preceding explicit writes.
    let fall := ((UInt256.ofNat line.pc) + UInt256.ofNat i.span).toNat
    let next := match i.action with
      | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT
      | .system .SELFDESTRUCT | .system .INVALID => []
      | .branch cond => MemoryValue.branchTargets ⟨cond,fall⟩ body.image.targets
          (args[0]?.bind fun a => single a.range) (args[1]?.bind fun a => single a.range)
      | _ => [fall]
    edges := edges.setIfInBounds line.pc next
    if let some out := line.output then
      let value := match i.action with
        | .constant n => some n
        | .expression f => do
          let xs ← line.inputs.mapM (constants[·]?)
          match f,xs with
          | .unary op,[a] => some (op.apply a)
          | .binary op,[a,b] => some (op.apply a b)
          | .ternary op,[a,b,c] => some (op.apply a b c)
          | _,_ => none
        | _ => match rule.word with | some (.literal n) => some n | _ => none
      if let some n := value then constants := constants.insert out n
  return (rows,edges)

private def memoryOpcode (op : UInt8) : Bool :=
  [0x20,0x37,0x39,0x3c,0x3e,0x51,0x52,0x53,0x59,0x5e,
   0xa0,0xa1,0xa2,0xa3,0xa4,0xf0,0xf1,0xf2,0xf3,0xf4,0xf5,0xfa,0xfd].contains op

structure CheckedControl where
  ranges : MemoryRangeFlow.Plan
  graph : ResidualControl.Plan ranges
  bounds : Std.HashMap Nat Range
  windows : Option ConstantWindow.Results

private def demandGraph (ranges : Option MemoryRangeFlow.Plan) (windows : Bool) : Option CheckedControl := do
  let range ← ranges
  let graph ← ResidualControl.build range
  let results := if windows then some (ConstantWindow.analyzeContexts range graph) else none
  return ⟨range,graph,range.resultRanges,results⟩

/-- The shared task contains exactly the checked reverse graph for this
    immutable source range plan. Failed construction is an ordinary miss. -/
structure DemandGraph (ranges : Option MemoryRangeFlow.Plan) where
  windows : Bool
  task : Task (Option CheckedControl)
  correct : task.get = demandGraph ranges windows

@[noinline] def prepareDemandGraph (ranges : Option MemoryRangeFlow.Plan) (windows : Bool := false) : DemandGraph ranges :=
  ⟨windows,Task.spawn (fun _ => demandGraph ranges windows),rfl⟩

/-- Singleton result ranges concern the value produced by the MLOAD in
    every admitted context. An address range or a guessed allocation cursor
    cannot supply that value. -/
private def rangeLoads (content : MemoryBytes.FlowPlan) (lines : Array SSA.Line)
    (bounds : Std.HashMap Nat Range) : MemoryBytes.FlowPlan := Id.run do
  let mut result := content
  for line in lines do
    if line.instruction.opcode != 0x51 then continue
    let some w := bounds[line.pc]?.bind Reading.CallData.singleton? | continue
    let value := Expr.lit w
    result := {result with
      loads := result.loads.insert line.pc (.word value)
      scalarAliases := result.scalarAliases.insert line.pc value}
  return result

/-- Assemble only a fully covered absolute frame. Nonliteral words retain
    their original store captures and must be available at this consumer.
    All other candidates retain the physical input and its dynamic matcher. -/
private def staticFrames (content : MemoryBytes.FlowPlan) (shapes : Std.HashMap Nat Reading.CallData.Shape) :
    MemoryBytes.FlowPlan := Id.run do
  let mut result := content
  for (pc,shape) in shapes.toList do
    if shape.absoluteStart.isNone || result.consumers.contains pc then continue
    let available := content.availableCaptures.getD pc []
    if !shape.fields.all (fun f => f.literal.isSome || (available.contains f.site && content.writes.contains f.site)) then continue
    for field in shape.fields do
      if field.literal.isNone && !result.captures.contains field.site then
        result := {result with captures := result.captures.insert field.site (.word (.ref field.operand))}
    result := {result with consumers := result.consumers.insert pc shape.packet}
  return result

/-- A surviving legacy forward/preimage can refer to a dynamic word@PC
    snapshot from the packed writer. Its source binding still has to exist
    even though the allocation now performs the underlying memory effect. -/
private def exportedPackedWords (plan : Plan) (mode : MemoryMode) (lines : Array SSA.Line) : Std.HashSet Nat := Id.run do
  if plan.packedHashes.packets.isEmpty && plan.copyObjects.objects.isEmpty && plan.wordFrames.frames.isEmpty && plan.arrays.reserves.isEmpty && plan.moves.moves.isEmpty then return {}
  let mut needed := {}
  for row in lines do
    let pc := row.pc
    if plan.memory.contains pc || plan.packedHashes.sites.contains pc || plan.copyObjects.roles.contains pc ||
        plan.wordFrames.roles.contains pc || plan.loads.contains pc ||
        plan.buffers.loads.contains pc || plan.content.loads.contains pc || plan.content.consumers.contains pc ||
        plan.content.callResults.contains pc then continue
    let rule := mode.ruleAt pc
    if rule.word.isSome || rule.bytes.isSome || rule.call.any (fun w => w.input.size == some 0) then continue
    let use := mode.useAt pc
    for writer in use.first ++ use.second ++ (use.pieces :: use.alternatives).flatMap (fun xs => xs.map (·.site)) do
      if plan.packedHashes.sites.contains writer || plan.copyObjects.roles.contains writer || plan.wordFrames.roles.contains writer ||
          plan.arrays.headers.contains writer || plan.arrays.reserves.contains writer || plan.moves.moves.contains writer ||
          plan.dynamicABI.roles.contains writer || plan.dynamicABI.headStores.contains writer then
        needed := needed.insert writer
  return needed

/-- Preserve all old pointwise operands, then add captures for validated
    reaching definitions. Only unresolved byte consumers propagate a demand
    backwards through the directed control graph. A complete overwrite cuts
    older byte dependencies; there is no undirected region closure that can
    turn an already known word or byte sequence back into a memory read.

    Running out of the display budget retains every store, while preserving
    the old operands and the independently checked new captures. -/
def build (source : ByteArray) (lines : Array SSA.Line) (mode : MemoryMode)
    (ranges : Option MemoryRangeFlow.Plan := none) (buffers : MemoryBuffer.Plan := {})
    (content : MemoryBytes.FlowPlan := {}) (residualBudget : Option Nat := none)
    (prepared : Option (DemandGraph ranges) := none) : Plan := Id.run do
  -- Standalone source slices keep absolute PCs. They have no whole-program
  -- certificate and must not index a zero-based byte array by those PCs.
  if (lines[0]?.any (·.pc != 0)) || lines.any (·.pc ≥ source.size) then
    return {memory := Std.HashSet.ofList ((lines.toList.filter (fun l => memoryOpcode l.instruction.opcode)).map (·.pc)),
            aligned := false,complete := false}
  let fork := (ranges.map (·.fork)).getD .Osaka
  let img := Graph.index source (lines.toList.map (·.instruction))
  let body := Body.compile (Code.compile source) fork
  let certified := ranges.filter (·.matchesBody body)
  let aligned := img.blocks.flatMap (·.lines) == lines
  let adaptive := aligned && content.closed && content.complete && !content.contextualControl
  let control := if certified.isNone then none else
    match prepared with
    | some job => job.task.get
    | none => demandGraph certified false
  let bounds := match control with
    | some c => c.bounds
    | none => (certified.map (·.resultRanges)).getD {}
  let shapes := if aligned then Reading.CallData.analyze img certified bounds else {}
  let content := if adaptive then staticFrames (rangeLoads content lines bounds) shapes else content
  let (content,constantWindows,contextWindows) := Id.run do
    let some c := control | return (content,{},none)
    if !adaptive then return (content,{},none)
    let mut wanted : Std.HashSet Nat := {}
    for line in lines do
      let op := line.instruction.opcode
      if op == 0xfd || op == 0xf3 || ((MemoryBytes.consumerIndex op).isSome &&
          !content.consumers.contains line.pc) || (op == 0x51 && !content.loads.contains line.pc &&
          (mode.ruleAt line.pc).word.isNone) then wanted := wanted.insert line.pc
    let mut accepted : Std.HashMap Nat ByteArray := {}
    let mut result := content
    let candidates := match c.windows with
      | some values => values
      | none => ConstantWindow.analyzeContexts c.ranges c.graph (some wanted)
    for (pc,bytes) in candidates.absolute.toList do
      if !wanted.contains pc then continue
      let some literal := ConstantWindow.literal? bytes | continue
      if source[pc]? == some 0x51 then
        let .word word := literal.val | continue
        result := {result with
          loads := result.loads.insert pc literal.val
          scalarAliases := result.scalarAliases.insert pc word}
      else result := {result with consumers := result.consumers.insert pc literal.val}
      accepted := accepted.insert pc bytes
    return (result,accepted,(ContextWindow.ofGraph source c.graph.toData candidates.partialErrors candidates.terminalRanges).map (·.val))
  let localWords : Std.HashMap Nat Reading.SampledWords.Read := if content.closed && content.complete && aligned then
      (Reading.SampledWords.analyze img).filter fun pc _ =>
        !content.loads.contains pc && (mode.ruleAt pc).word.isNone && !buffers.loads.contains pc
    else {}
  let loads := localWords.fold (init := content.loads) fun table pc word =>
    table.insert pc word.segment.value
  let content := {content with loads}
  let raw := Std.HashSet.ofList (lines.toList.filterMap fun l =>
    if l.instruction.opcode == 0x51 && !content.loads.contains l.pc && (mode.ruleAt l.pc).word.isNone &&
        !buffers.loads.contains l.pc then some l.pc else none)
  let forwarding := (control.map fun c => MemoryObjects.Forward.analyze img c.ranges c.graph raw).getD {}
  -- Keep sampled loads as actual definitions. This prevents cross-loop
  -- reference cycles when two different source PCs can reach one another.
  let anchors := Std.HashSet.ofList (forwarding.values.toList.filterMap fun (_,o) =>
    match o with | .word src => some src | _ => none)
  let promoted := forwarding.values.filter (fun pc _ => !anchors.contains pc)
  let sourceRows := Std.HashMap.ofList (lines.toList.map fun l => (l.pc,l))
  let content := promoted.fold (init := content) fun out pc origin => Id.run do
    let mut out := out
    let v : MemoryBytes.Value ← match origin with
      | .literal w => pure (.word (.lit w))
      | .word r => pure (.word (.ref (.word r)))
      | .store site => do
        let some ref := (sourceRows[site]?).bind (·.inputs[1]?) | return out
        if !out.captures.contains site then out := {out with captures := out.captures.insert site (.word (.ref ref))}
        pure (.saved site (.lit 32))
    return {out with loads := out.loads.insert pc v}
  let forwarding := {forwarding with values := promoted}
  let captureDefinitions := content.captures
  -- Existing executable word/byte rules already have the smallest reading.
  -- The new content domain fills their gaps rather than wrapping every old
  -- scalar return in a fresh byte variable.
  let content := MemoryBytes.retainCaptures {content with
    consumers := Std.HashMap.ofList (content.consumers.toList.filter fun (pc,_) =>
      let rule := mode.ruleAt pc
      rule.bytes.isNone && !(rule.call.any fun c => c.input.size == some 0))
    loads := Std.HashMap.ofList (content.loads.toList.filter fun (pc,_) => (mode.ruleAt pc).word.isNone)}
  -- A complete loop byte value also supplies its tail word. Keeping the old
  -- per-iteration lastWord capture would force an otherwise eliminated copy
  -- loop to remain solely to define a superseded scalar. Keep that fallback
  -- whenever the complete content plan has no claim for its actual reader.
  let bufferLoads := Std.HashMap.ofList (buffers.loads.toList.filter fun (pc,header) =>
    !(content.loops.contains header && content.loads.contains pc))
  let usedBuffers := Std.HashSet.ofList (bufferLoads.toList.map Prod.snd)
  let buffers := {buffers with
    loads := bufferLoads
    captures := Std.HashMap.ofList (buffers.captures.toList.filter fun (_,header) => usedBuffers.contains header)}
  let (oldRows,oldEdges) := fallback body lines mode
  let (rows,edges) := match certified with
    | some p => (p.rows,p.edges)
    | none => (oldRows,oldEdges)
  let admitted := Std.HashSet.ofList
    ((certified.toList.flatMap (·.states.toList)).map (·.1.1))
  let n := body.statements.size
  let mut known : Std.HashMap Nat Row := {}
  let mut opcodes : Std.HashMap Nat UInt8 := {}
  for line in lines do
    let r := rows[line.pc]?.getD {}
    let old := oldRows[line.pc]?.getD {}
    -- Unreachable source islands have no certificate context. They still
    -- print their real memory effects rather than inheriting an empty row.
    let r := if r.reads.isEmpty && r.writes.isEmpty then old else r
    known := known.insert line.pc r
    opcodes := opcodes.insert line.pc line.instruction.opcode
  let scalarSources := fun (r : Row) =>
    r.offset.isSome && !r.sources.isEmpty && r.sources.all fun pc =>
      opcodes[pc]? == some 0x52 && (known[pc]?).any fun w =>
        w.offset == r.offset && w.writes == [⟨Range.exact (r.offset.getD 0),Range.exact 32⟩]
  let frames := if aligned then ErrorFrame.analyze img else {}
  let extra := if !adaptive && !frames.isEmpty then control.map fun c =>
    let wanted := Std.HashSet.ofList (frames.toList.map (fun (_, f) => f.halt))
    ConstantWindow.analyzeContexts c.ranges c.graph (some wanted)
    else none
  let terminalBytes := extra.map (·.absolute) |>.getD constantWindows
  let contextWindows := contextWindows <|> do
    let r ← extra
    let c ← control
    (ContextWindow.ofGraph source c.graph.toData r.partialErrors r.terminalRanges).map (·.val)
  let packedHashes := if aligned then (PackedHash.analyze img).residualOnly
    (fun pc => content.consumers.contains pc || (mode.ruleAt pc).bytes.isSome) else {}
  let copies := if aligned then MemoryObjects.copyPlan img else {}
  let objectParents := if aligned then MemoryObjects.allParents img certified else {}
  let packets := if aligned then MemoryObjects.framePlan img objectParents (MemoryObjects.uniqueParents objectParents) bounds else {}
  let (wordSites,owners) := Id.run do
    let mut sites : Std.HashMap Nat (Nat × Nat) := {}
    let mut owners : Std.HashSet Nat := {}
    for b in img.blocks do
      let mut prior := b.pc
      for l in b.lines do
        if l.instruction.opcode == 0x51 then
          sites := sites.insert l.pc (b.pc,prior)
          owners := owners.insert b.pc
        prior := l.pc
    return (sites,owners)
  let tracked := {packedHashes with anchors := wordSites.fold (init := packedHashes.anchors) (fun a k _ => a.insert k)}
  let packedHashes := (control.map (fun c => tracked.withRanges c.ranges c.graph owners)).getD packedHashes
  let contextWindows := contextWindows <|> do
    guard (!packedHashes.fixedBases.isEmpty)
    let c ← control
    (ContextWindow.ofGraph source c.graph.toData {} {} true).map (·.val)
  let mut plan : Plan := {buffers,content,captureDefinitions,localWords,constantWindows,contextWindows,terminalBytes,packedHashes,errorFrames := frames,callShapes := shapes,copyObjects := copies,wordFrames := packets,wordSites,forwarding}
  -- Old .argument operands also need real assignments, even if the same
  -- store is needed by a raw byte consumer. A visible mstore alone does not
  -- define the printed scalar name.
  for line in lines do
    let rule := mode.ruleAt line.pc
    if line.instruction.opcode == 0x52 then
      if let some p := rule.offset then
        if (mode.ruleAt (line.pc+1)).parameters.contains p then
          plan := {plan with stores := plan.stores.insert line.pc p}
  for line in lines do
    let r := known.getD line.pc {}
    if line.instruction.opcode == 0x51 && (mode.ruleAt line.pc).word.isNone && scalarSources r then
      if let some p := r.offset then
        -- Every dynamic occurrence of each writer must have this one fixed
        -- offset. A PC reused at another address cannot name this field.
        if r.sources.all (fun pc => (plan.stores[pc]?).all (· == p)) then
          plan := {plan with loads := plan.loads.insert line.pc p}
          for pc in r.sources do plan := {plan with stores := plan.stores.insert pc p}
  let mut accesses : Array ResidualDemand.Access := #[]
  for line in lines do
    let r := known.getD line.pc {}
    let reads := nonempty r.reads
    let writes := nonempty r.writes
    let op := line.instruction.opcode
    if !memoryOpcode op then continue
    let rule := mode.ruleAt line.pc
    let knownValue := (op == 0x51 && (rule.word.isSome || plan.loads.contains line.pc ||
      buffers.loads.contains line.pc || content.loads.contains line.pc)) ||
      content.consumers.contains line.pc ||
      (op == 0x5e && content.captures.contains line.pc) ||
      ((op == 0x20 || op == 0xf3 || op == 0xfd || (0xa0 ≤ op && op ≤ 0xa4)) && rule.bytes.isSome)
    let valueRead := reads.isEmpty || knownValue
    -- These operands come from the real closed ByteFlow transfer and are
    -- common to every incoming alternative. Missing arguments keep the raw
    -- SSA identity; presentation never reconstructs a second symbolic state.
    let argument (index : Nat) :=
      ((content.accessArgs[line.pc]?).bind (·[index]?)).join <|>
        (line.inputs[index]?).map Expr.ref
    let readIndex := if op == 0x51 then some 0 else if op == 0x5e then some 1
      else MemoryBytes.consumerIndex op
    let writeIndex := if [0x52,0x53,0x37,0x39,0x3e,0x5e].contains op then some 0
      else if op == 0x3c then some 1 else Graph.callOutputIndex? op
    let readBase := readIndex.bind argument
    let writeBase := writeIndex.bind argument
    accesses := accesses.push
      ⟨line.pc,op,reads,writes,r.offset,valueRead,readBase,writeBase,content.commonFacts.getD line.pc []⟩
    -- Non-word effects use explicit memory syntax. Known word/byte operands
    -- keep their value syntax, irrespective of which stores stay visible.
    if op != 0x52 && !knownValue then
      plan := {plan with memory := plan.memory.insert line.pc}
    if op == 0x51 && !valueRead && !r.sources.isEmpty then
      plan := {plan with origins := plan.origins.insert line.pc r.sources}
      for writer in r.sources do plan := {plan with writers := plan.writers.insert writer}
  let mut outputs : Array (Option SSA.Ref) := Array.replicate n none
  for line in lines do outputs := outputs.setIfInBounds line.pc line.output
  let mut parents := Array.replicate n ([] : List Nat)
  for pc in [:n] do
    -- A closed source-matching certificate's empty successor set is already
    -- meaningful: it may be a terminal or an unreachable source/data island.
    -- Filling that hole with a fallback dynamic JUMP can connect an embedded
    -- data byte to every real JUMPDEST and contaminate all residual readers.
    -- Missing certificates select the complete fallback graph above instead.
    let next := edges[pc]?.getD []
    for dst in next do
      if dst < n && !(parents[dst]!).contains pc then parents := parents.modify dst (pc :: ·)
  let budget := residualBudget.getD (max 100000 (min 8000000 (512*lines.size+1024)))
  let residual := match control with
    | some c => ResidualDemand.analyze accesses outputs c.graph.parents budget
        (c.graph.keys.map Prod.fst)
    | none => ResidualDemand.analyze accesses outputs parents budget
  plan := {plan with complete := residual.complete,residual}
  for a in accesses do
    if a.opcode != 0x52 && !content.writes.contains a.pc then continue
    -- Preserve the physical listing of unadmitted source islands without
    -- inventing edges from those islands into the certified reachable graph.
    let visible := (certified.isSome && !admitted.contains a.pc) || residual.writers.contains a.pc
    if visible then plan := {plan with memory := plan.memory.insert a.pc}
    else
      plan := {plan with memory := plan.memory.erase a.pc}
      if !plan.stores.contains a.pc then
        plan := {plan with hiddenStores := plan.hiddenStores.insert a.pc}
  let dataCopies := copies.objects.filter fun _ a =>
    plan.memory.contains a.copy || plan.memory.contains a.headerStore || plan.memory.contains a.cursorStore ||
      a.tailStore.any plan.memory.contains
  let copies := {copies with
    objects := dataCopies
    roles := copies.roles.filter (fun _ item => dataCopies.contains item.1)
    zeroFills := copies.zeroFills.filter plan.memory.contains}
  let usedCalls := packets.frames.fold (init := ({} : Std.HashSet Nat)) fun sites _ f =>
    if (!content.consumers.contains f.consumer && (mode.ruleAt f.consumer).bytes.isNone) ||
        f.fields.any (fun field => plan.memory.contains field.site) then sites.insert f.consumer else sites
  let calls := packets.frames.filter (fun _ f => usedCalls.contains f.consumer)
  let packets := {packets with frames := calls,roles := packets.roles.filter fun _ item => calls.contains item.1}
  let returnWords := MemoryObjects.ReturnWords.analyze img (MemoryObjects.uniqueParents objectParents)
    packets content.callResults.contains (raw.filter (fun pc => !plan.loads.contains pc && !content.loads.contains pc))
  let remaining := raw.filter (fun pc => !plan.loads.contains pc && !content.loads.contains pc && !returnWords.contains pc)
  let arrays := if aligned then MemoryObjects.WordArrays.analyze img objectParents (MemoryObjects.uniqueParents objectParents)
      remaining plan.memory.contains else {}
  let reserved := fun pc => arrays.reserves.contains pc || arrays.headers.contains pc || packets.roles.contains pc ||
    copies.roles.contains pc || packedHashes.sites.contains pc
  let moves := if aligned then MemoryObjects.WordMoves.analyze img
    (fun pc => remaining.contains pc && !anchors.contains pc && !reserved pc && !arrays.lengths.contains pc)
    (fun pc => !reserved pc && plan.memory.contains pc) else {}
  let dyn := if aligned then MemoryObjects.DynamicABI.analyze img moves plan.memory.contains (fun pc => !reserved pc) else {}
  let targets := fun pc => !packets.roles.contains pc && !content.consumers.contains pc && (mode.ruleAt pc).bytes.isNone &&
    !(mode.ruleAt pc).call.any (fun call => call.input.size == some 0)
  let outputBuffers := if aligned then MemoryObjects.OutputBuffer.analyze img objectParents moves dyn
      (fun pc => !reserved pc) targets else {}
  let joinedBytes := MemoryObjects.JoinedBytes.analyze img objectParents (MemoryObjects.uniqueParents objectParents) copies
    (fun pc => remaining.contains pc && !arrays.lengths.contains pc && !moves.internal.contains pc && !outputBuffers.cursors.contains pc)
  plan := {plan with joinedBytes,copyObjects := copies,wordFrames := packets,returnWords,frameOutputs := MemoryObjects.ReturnWords.producers packets,arrays,moves,dynamicABI := dyn,outputBuffers}
  -- The source residual worklist above still covers every unresolved hash
  -- window. Its job is complete before the new operand retires old byte
  -- rewrites for the cursor and header reloads.
  let replaced := fun pc => plan.packedHashes.replacesValue pc ||
    (dyn.roles[pc]?).any (fun (_,role) => role == .reload || role == .selectorRead) ||
    (packets.roles[pc]?).any (fun (_,role) => role == .reload)
  let content := MemoryBytes.retainCaptures {plan.content with
    scalarAliases := plan.content.scalarAliases.filter (fun pc _ => !replaced pc)
    loads := plan.content.loads.filter (fun pc _ => !replaced pc && !plan.loads.contains pc && !plan.buffers.loads.contains pc)}
  plan := {plan with content,localWords := plan.localWords.filter (fun pc _ => !replaced pc)}
  return {plan with packedHashes := {plan.packedHashes with exportedWords := exportedPackedWords plan mode lines}}

/-- A historical MLOAD layout may still need a store snapshot after ordinary
    scalar forwarding made its original byte binding dead. Keep that exact
    source-site definition available to the final use graph. Structured
    scopes can inline it and discard the binding; a source-order scope with
    an unresolved jump can retain the frozen bytes without forwarding an RHS
    across that jump. This restores only ordinary word/byte stores, never a
    loop summary, raw source read or region parameter with a separate scope.

    This must run before `flow`: newly materializable definitions then have
    the same source operand accounting as every other published capture. -/
def Plan.materializeLayoutStores (plan : Plan) (source : ByteArray)
    (lines : Array SSA.Line) : Plan :=
  let rows := Std.HashMap.ofList (lines.toList.map fun row => (row.pc,row))
  let needed := plan.layouts.toList.flatMap fun (pc,layout) =>
    if (rows[pc]?).any (·.instruction.opcode == 0x51) then layout.savedSites else []
  let allowed := fun pc value => (rows[pc]?).any fun row =>
    row.pc == pc && source[pc]? == some row.instruction.opcode &&
      match value with
      | .word _ => row.instruction.opcode == 0x52
      | .byte _ => row.instruction.opcode == 0x53
      | _ => false
  let captures := Reading.CaptureDefinitions.restore plan.captureDefinitions allowed
    plan.content.captures needed
  {plan with content := {plan.content with captures}}

/-- Recovered values keep their sampled scalar dependencies. These are uses
    at the capture or consumer, not permission to re-run an effectful producer. -/
private def scalarRefs : Expr → List SSA.Ref
  | .ref r => [r]
  | .sampledHash pc | .sampledUnary pc _ _ => [.word pc]
  | .lit _ => []
  | .unary _ a => scalarRefs a
  | .binary _ a b => scalarRefs a ++ scalarRefs b
  | .ternary _ a b c => scalarRefs a ++ scalarRefs b ++ scalarRefs c

/-- A site may also print nested builder values. Check the exact analysis
    input before reusing its prepared layout and corresponding dependencies. -/
def Plan.layout? (plan : Plan) (pc : Nat) (value : MemoryBytes.Value) : Option Reading.LayoutFacts.Plan :=
  let names := plan.content.scalarNames.getD pc []
  let expanded := MemoryBytes.ScalarNames.expandValue names value
  if plan.layoutInputs[pc]? == some expanded then plan.layouts[pc]? else none

def Plan.contentUses (plan : Plan) (pc : Nat) : List SSA.Ref :=
  (((plan.content.captures[pc]?).toList ++ (plan.content.consumers[pc]?).toList ++
    (plan.content.loads[pc]?).toList).flatMap fun value =>
      let expressions := ((plan.layout? pc value).map
        (fun layout => (Reading.SharedWindow.presentation layout).exprs)).getD value.exprs
      expressions.flatMap scalarRefs) ++
    -- These arguments run after the predecessor instruction, so the normal
    -- PC-keyed pre-instruction layout/name cache does not describe them.
    plan.content.regionPhis.flatMap (fun phi =>
      (phi.incoming.filter (·.source == pc)).flatMap (fun edge => edge.value.exprs.flatMap scalarRefs))

def Plan.contentRefs (plan : Plan) (pc : Nat) : List SSA.Ref :=
  (plan.contentUses pc).eraseDups

/-- Source readers can have an implicit operand in addition to Value.exprs.
    `code_at(address)` obtains its address from the EXTCODECOPY source row.
    Keep each occurrence, including a source nested inside a recovered query. -/
def Plan.contentUsesWithRows (plan : Plan) (pc : Nat)
    (rowAt : Nat → Option SSA.Line) : List SSA.Ref :=
  plan.contentUses pc ++
    (((plan.content.captures[pc]?).toList ++ (plan.content.consumers[pc]?).toList ++
      (plan.content.loads[pc]?).toList).flatMap fun value =>
        let sites := ((plan.layout? pc value).map
          (fun layout => (Reading.SharedWindow.presentation layout).sourceSites)).getD value.sourceSites
        sites.filterMap fun site => do
          let row ← rowAt site
          guard (row.instruction.opcode == 0x3c)
          row.inputs[0]?) ++
    plan.content.regionPhis.flatMap (fun phi =>
      (phi.incoming.filter (·.source == pc)).flatMap fun edge =>
        edge.value.sourceSites.filterMap fun site => do
          let row ← rowAt site
          guard (row.instruction.opcode == 0x3c)
          row.inputs[0]?)

/-- The output write remains visible exactly when the actual residual solver
    retains this writer. `memory` is unsuitable here: for CALL it also records
    an unresolved input read. Without a whole-program residual analysis, keep
    the output window. Budget exhaustion already retains every possible
    writer in `residual.writers`, so it needs no optimistic special case. -/
def Plan.callOutputVisible (plan : Plan) (pc : Nat) : Bool :=
  !plan.residual.analyzed || plan.residual.writers.contains pc

/-- Omitting a call's physical output always uses a production residual
    result for this writer, never the input-reading display decision.
    This is a representation contract; the residual transfer's soundness
    assumptions remain those of `ResidualDemandFacts`. -/
theorem Plan.callOutputVisible_eq_false (plan : Plan) (pc : Nat) :
    plan.callOutputVisible pc = false ↔
      plan.residual.analyzed = true ∧ plan.residual.writers.contains pc = false := by
  simp [Plan.callOutputVisible]

/-- Original operands replaced by the actual reading representation. A CALL
    keeps its output offset/capacity only while a residual physical consumer
    needs that write. LOG topics and CREATE's value/salt survive. Hidden source
    copies still need their source offset/length, and EXTCODECOPY's address is
    an implicit `code_at` operand of ByteText.sourceText even though it is
    absent from Value.exprs. -/
def Plan.omitInputs (plan : Plan) (pc : Nat) (op : UInt8) : List Nat :=
  let replaced :=
    if plan.content.loads.contains pc || plan.loads.contains pc || plan.buffers.loads.contains pc then [0]
    else if plan.content.consumers.contains pc || (plan.wordFrames.roles[pc]?).any (fun (_,role) => role == .consumer) then
      ((MemoryBytes.consumerIndex op).map fun i => [i,i+1]).getD []
    else if !plan.memory.contains pc && plan.content.captures.contains pc then
      if [0x52,0x53,0x37,0x39,0x3e].contains op then [0]
      else if op == 0x3c then [1]
      else if op == 0x5e then [0,1,2]
      else []
    else if plan.hiddenStores.contains pc && op == 0x3e then [0]
    else []
  let output := if plan.frameOutputs.contains pc || (plan.content.callResults.contains pc && !plan.callOutputVisible pc) then
      ((Graph.callOutputIndex? op).map fun i => [i,i+1]).getD []
    else []
  replaced ++ output

/-- The capture replaces these original operand uses, rather than adding a
    second evaluation. Visible source-copy operations retain an independent
    set of arguments: their explicit copy and their byte snapshot are both
    printed. Word stores instead write the one captured byte value, except
    for the printer's safe literal/already-sampled-word shortcut. -/
private def Plan.sharedInputs (plan : Plan) (pc : Nat) (op : UInt8) : List Nat :=
  if !plan.content.captures.contains pc || plan.content.consumers.contains pc ||
      plan.content.loads.contains pc then []
  else if op == 0x52 || op == 0x53 then [1]
  else if !plan.memory.contains pc then
    if [0x37,0x39,0x3e].contains op then [1,2]
    else if op == 0x3c then [0,2,3]
    else []
  else []

/-- Keep captured RHS values and raw-store operands live. Forwarded loads
    remain read-point snapshots (`vPC = memN`): substituting a mutable memN
    name at a later consumer could read a subsequent capture instead.
    The actual executable's `Program.valueFlow` is not changed here. -/
def Plan.flow (plan : Plan) (source : ByteArray) (lines : Array SSA.Line)
    (mode : MemoryMode) (old : DefUse) : DefUse :=
  -- DefUse.compile is indexed from byte zero. A standalone absolute-PC
  -- slice must retain its definitions rather than reuse mismatched indices.
  if (lines[0]?.any (·.pc != 0)) || lines.any (·.pc ≥ source.size) then {} else
  let rows := Std.HashMap.ofList (lines.toList.map fun row => (row.pc,row))
  let at_ := fun pc =>
    let r := mode.ruleAt pc
    let parts := r.bytes.map fun xs => xs.zipIdx.map fun (op,k) =>
      (r.byteSources[k]?.join,match op with | .input n => some n | _ => none)
    let stable := r.bytes.any fun xs => xs.zipIdx.all fun (op,k) => match op with
      | .argument _ => (r.byteSources[k]?.join).isSome
      | _ => true
    {copy := (plan.content.scalarAliases[pc]?).bind fun
       | .ref r@(.word _) => some r
       | _ => none
     constantResult := (plan.content.scalarAliases[pc]?).any fun e => e matches .lit _
     word := if plan.loads.contains pc || plan.buffers.loads.contains pc then none else r.wordSource
     bytes := parts, immutableBytes := stable
     inputWrite := r.stored.bind fun op => match op with | .input n => some n | _ => none
     hiddenStore := plan.hiddenStores.contains pc && !plan.buffers.captures.contains pc &&
       !plan.content.captures.contains pc && source[pc]?.getD 0 != 0x3e
     omitInputs := plan.omitInputs pc (source[pc]?.getD 0)
     sharedInputs := plan.sharedInputs pc (source[pc]?.getD 0)
     extra := plan.contentUsesWithRows pc (rows[·]?) : MemoryUses}
  if old.enabled then Id.run do
    let mut result := DefUse.compile source (lines.toList.map (·.instruction)) old.entries at_
    -- A proven repeated storage read names a word that was sampled earlier.
    -- Keep that source sample as a binding even when the old graph used to
    -- inline it only once: the new alias can survive another effect or a
    -- block interface. Pure/literal source values need no new sampling.
    for (_,«alias») in plan.content.scalarAliases.toList do
      if let .ref ref := «alias» then
        if let .word producer := result.original ref then
          result := {result with
            single := if DefUse.immutable (source[producer]?.getD 0) then result.single
              else result.single.erase producer
            dead := result.dead.erase producer
            captured := result.captured.insert producer}
    -- A saved byte value may outlive later storage/call effects. Such a
    -- sample must stay at its source checkpoint. Pure computations over
    -- captured operands, however, may still inline into their one consumer:
    -- keeping a producer live is not a reason to force an extra scalar name.
    for line in lines do
      for ref in (plan.contentUsesWithRows line.pc (rows[·]?)).eraseDups do
        -- Counted dependencies use the canonical copy source. Preserve its
        -- sampling restriction as well as the source-addressed alias that
        -- still appears in a captured byte expression.
        for ref in [ref,result.original ref].eraseDups do
          if let .word producer := ref then
            result := {result with
              single := if DefUse.immutable (source[producer]?.getD 0) then result.single
                else result.single.erase producer
              dead := result.dead.erase producer
              captured := result.captured.insert producer}
    return result
  else old

end Decompiler.MemoryPresentation
