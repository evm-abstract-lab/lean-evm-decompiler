import Decompiler.Memory.Presentation
import Lean.Data.Json

namespace Decompiler.MemoryPresentation.Diagnostics

open Lean ResidualDemand

private def numbers (values : Array Nat) : Json := .arr (values.map toJson)

private def reference : SSA.Ref → Json
  | .word pc => Json.mkObj [("kind",toJson "word"),("pc",toJson pc)]
  | .entry pc depth => Json.mkObj [("kind",toJson "entry"),("pc",toJson pc),("depth",toJson depth)]

private def window (value : MemoryRangeFlow.Window) : Json := Json.mkObj [
  ("start",Json.mkObj [("lo",toJson value.start.lo),("hi",toJson value.start.hi)]),
  ("size",Json.mkObj [("lo",toJson value.size.lo),("hi",toJson value.size.hi)])]

private def regionReference (reference : MemoryBytes.RegionRef) : Json := Json.mkObj [
  ("header",toJson reference.header),("context",toJson reference.context),("slot",toJson reference.slot)]

private def cell (seed : MemoryBytes.ByteCellInvariant.Seed) : Json := Json.mkObj [
  ("header",toJson seed.header),("ordinal",toJson seed.ordinal),
  ("address",toJson (reprStr seed.cell.address)),
  ("predicate",match seed.cell.predicate with
    | .equal value => Json.mkObj [("kind",toJson "equal"),("value",toJson (reprStr value))]
    | .between lower upper => Json.mkObj [
        ("kind",toJson "between"),("lower",toJson (reprStr lower)),("upper",toJson upper)])]

private def reader (visible : Std.HashSet Nat) (report : ReaderReport) : Json := Json.mkObj [
  ("pc",toJson report.pc),("opcode",toJson report.opcode.toNat),
  ("readWindows",.arr (report.reads.toArray.map window)),
  ("readBase",report.readBase.map (fun e => toJson (reprStr e)) |>.getD .null),
  ("writerPCs",numbers report.writerPCs),
  ("visibleWriterPCs",numbers (report.writerPCs.filter visible.contains)),
  ("numericWriterPCs",numbers report.numericWriterPCs),
  ("symbolicWriterPCs",numbers report.symbolicWriterPCs),
  ("extentWriterPCs",numbers report.extentWriterPCs),
  ("identityLossEdges",.arr (report.identityLossEdges.map fun edge => Json.mkObj [
    ("predecessor",toJson edge.predecessor),("successor",toJson edge.successor),
    ("references",.arr (edge.references.toArray.map reference))])),
  ("identityLossVisits",toJson report.identityLossVisits),
  ("cutPCs",numbers report.cutPCs),("fullCutPCs",numbers report.fullCutPCs),
  ("reprocessedPCs",numbers report.reprocessedPCs),
  ("processed",toJson report.processed),("complete",toJson report.complete),
  ("budgetExhausted",toJson report.budgetExhausted)]

/-- The exported report is the production solver's trace, not a second
    estimate of liveness. A full cut describes an observed traversal event;
    another predecessor can still carry demand through the same writer. -/
def report (plan : Plan) (sourceBytes : Nat) (profile : String) : Json := Json.mkObj [
  ("schema",toJson "residual-memory-v1"),("sourceBytes",toJson sourceBytes),
  ("readingContext",toJson profile),("aligned",toJson plan.aligned),
  ("analyzed",toJson plan.residual.analyzed),("complete",toJson plan.residual.complete),
  ("processedEdges",toJson plan.residual.processed),
  ("contextualDemand",toJson plan.residual.contextual),
  ("demandControlNodes",toJson plan.residual.controlNodes),
  ("budgetFallback",toJson plan.residual.budgetFallback),
  ("content",Json.mkObj ([("complete",toJson plan.content.complete),
    ("closed",toJson plan.content.closed),("processed",toJson plan.content.processed),
    ("contextualControl",toJson plan.content.contextualControl),
    ("controlNodes",toJson plan.content.controlNodes),("controlEdges",toJson plan.content.controlEdges),
    ("controlFallback",toJson plan.content.controlFallback),
    ("analysisCost",toJson plan.content.analysisCost),("failure",toJson plan.content.failure),
    ("contextAttemptCost",toJson plan.content.contextAttemptCost),
    ("contextFailure",toJson plan.content.contextFailure),
    ("regionAttempts",toJson plan.content.regionAttempts),
    ("regionAttemptCost",toJson plan.content.regionAttemptCost),
    ("regionFailure",toJson plan.content.regionFailure),
    ("regionRejected",.arr (plan.content.regionRejected.toArray.map regionReference)),
    ("cellAttempts",toJson plan.content.cellAttempts),
    ("cellAttemptCost",toJson plan.content.cellAttemptCost),
    ("cellFailure",toJson plan.content.cellFailure),
    ("cellRegionRejected",.arr (plan.content.cellRegionRejected.toArray.map regionReference)),
    ("cellCandidates",.arr (plan.content.cellCandidates.toArray.map cell)),
    ("cellInvariants",.arr (plan.content.cellInvariants.toArray.map cell)),
    ("cellRejected",.arr (plan.content.cellRejected.toArray.map cell)),
    ("regionCandidates",.arr (plan.content.regionCandidates.toArray.map fun slot => Json.mkObj [
      ("header",toJson slot.reference.header),("slot",toJson slot.reference.slot),
      ("start",toJson (reprStr slot.start)),("size",toJson (reprStr slot.size))])),
    ("regionPhis",.arr (plan.content.regionPhis.toArray.map fun phi => Json.mkObj [
      ("header",toJson phi.slot.reference.header),("slot",toJson phi.slot.reference.slot),
      ("sources",numbers (phi.incoming.map (·.source)).toArray)])),
    ("normalizationLimited",toJson plan.content.normalizationLimited),
    ("loads",toJson plan.content.loads.size),("consumers",toJson plan.content.consumers.size),
    ("captures",toJson plan.content.captures.size),("loops",toJson plan.content.loops.size)] ++
    plan.content.proposalAttempt.toList.map fun attempt => ("proposalAttempt",Json.mkObj [
      ("withCells",toJson attempt.withCells),("accepted",toJson attempt.accepted),
      ("cost",toJson attempt.cost),("failure",toJson attempt.failure),
      ("regionsRejected",.arr (attempt.regionsRejected.toArray.map regionReference)),
      ("cellsRejected",.arr (attempt.cellsRejected.toArray.map cell))]))),
  ("hiddenStorePCs",numbers (plan.hiddenStores.toArray.qsort (· < ·))),
  ("constantWindows",.arr ((plan.constantWindows.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray.map fun (pc,data) =>
    Json.mkObj [("pc",toJson pc),("bytes",toJson ("0x" ++ EvmSemantics.Hex.bytesToHex data))])),
  ("packedHashInputs",.arr ((plan.packedHashes.packets.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray.map fun (_,f) =>
    let fixed := plan.packedHashes.fixedBases.getD f.anchor {}
    let counts := fixed.fold (init := ({} : Std.HashMap Nat Nat)) fun acc _ base =>
      acc.insert base (acc.getD base 0+1)
    Json.mkObj [("pc",toJson f.hash),("block",toJson f.owner),("cursorSample",toJson f.anchor),
      ("cursorSlot",toJson f.slot),("headOffset",toJson f.headOffset),("endOffset",toJson f.endOffset),
      ("width",toJson f.width),("reload",toJson f.reload),("headerStore",toJson f.headerStore),
      ("cursorStore",toJson f.cursorStore),("lengthLoad",toJson f.lengthLoad),
      ("fields",.arr (f.fields.toArray.map fun fld => Json.mkObj [("store",toJson fld.site),
        ("offset",toJson fld.offset),("width",toJson fld.width),("operands",.arr (fld.operand.refs.toArray.map reference))])),
      ("contexts",toJson (plan.contextWindows.map (fun t => (t.atPC.getD f.anchor []).length))),
      ("fixedBases",.arr ((counts.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray.map fun (base,n) =>
        Json.mkObj [("base",toJson base),("instances",toJson n),("exactPacked",toJson (f.normal? (EvmSemantics.UInt256.ofNat base)).isSome)]))])),
  ("memoryObjects",Json.mkObj [
    ("calldataWordArrays",numbers ((plan.copyObjects.objects.toList.filterMap fun (pc,f) =>
      if f.kind == .calldataWords then some pc else none).toArray.qsort (· < ·))),
    ("returnByteArrays",numbers ((plan.copyObjects.objects.toList.filterMap fun (pc,f) =>
      if f.kind == .returnBytes then some pc else none).toArray.qsort (· < ·))),
    ("calldataEndFills",numbers (plan.copyObjects.zeroFills.toArray.qsort (· < ·))),
    ("wordArrays",numbers (plan.arrays.reserves.keysArray.qsort (· < ·))),
    ("arrayLengthReads",numbers (plan.arrays.lengths.toArray.qsort (· < ·))),
    ("wordFrames",.arr ((plan.wordFrames.frames.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray.map fun (pc,f) =>
      Json.mkObj [("reload",toJson pc),("consumer",toJson f.consumer),("width",toJson f.width),
        ("slot",toJson f.slot.toNat),("stores",toJson (f.fields.map (·.site)))])),
    ("selectorBytes",numbers (plan.dynamicABI.packets.keysArray.qsort (· < ·))),
    ("dynamicHeads",numbers (plan.dynamicABI.heads.keysArray.qsort (· < ·))),
    ("wordMoves",numbers (plan.moves.moves.keysArray.qsort (· < ·))),
    ("sparseWordReads",numbers (plan.forwarding.values.keysArray.qsort (· < ·))),
    ("partialWordReads",numbers (plan.forwarding.partialValues.keysArray.qsort (· < ·))),
    ("wordQuerySteps",toJson plan.forwarding.processed),
    ("callOutputReads",.arr ((plan.returnWords.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray.map fun (pc,use) =>
      Json.mkObj [("pc",toJson pc),("call",toJson use.call),("slot",toJson use.output.slot.toNat),
        ("capacity",toJson use.output.capacity.toNat),("access",match use.access with
          | .cursor => toJson "cursor" | .word n => toJson n.toNat)])),
    ("joinedByteWords",numbers (plan.joinedBytes.words.keysArray.qsort (· < ·))),
    ("outputBuilders",.arr ((plan.outputBuffers.consumers.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray.map fun (pc,b) =>
      Json.mkObj [("consumer",toJson pc),("init",toJson b.init),("slot",toJson b.slot.toNat),
        ("stores",toJson b.writes.reverse),("cursorReads",toJson b.cursorReads.reverse)]))]),
  ("errorFrames",.arr ((plan.errorFrames.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray.map fun (_,f) =>
    let paths := plan.contextWindows
    let fixed := (paths.bind (fun t => t.ranges[f.halt]?)).getD {}
    let counts := fixed.fold (init := ({} : Std.HashMap (Nat × Nat) Nat)) fun acc _ window =>
      acc.insert window (1+acc.getD window 0)
    Json.mkObj [("pc",toJson f.halt),("entry",toJson f.entry),("cursorRead",toJson f.firstPC),
      ("cursorReload",toJson f.reloadPC),("cursorSlot",toJson f.slot),("message",toJson f.encoding.message),
      ("copyBody",toJson (f.encoding.body == .copied)),("width",toJson f.encoding.width),
      ("preservedPadding",toJson (if f.encoding.body == .copied then f.encoding.padding else 0)),
      ("sourceWrites",.arr (f.sourceWrites.toArray.map fun w => Json.mkObj [("pc",toJson w.pc),
        ("opcode",toJson w.opcode.toNat),("offset",toJson w.patch.offset),("width",toJson w.patch.bytes.size)])),
      ("absoluteBytes",toJson (plan.terminalBytes[f.halt]?.map EvmSemantics.Hex.bytesToHex)),
      ("fixedWindows",.arr ((counts.toList.mergeSort (fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2))).toArray.map fun ((start,width),n) =>
        Json.mkObj [("start",toJson start),("width",toJson width),("instances",toJson n)])),
      ("contextInstances",toJson (paths.map (fun t => (t.atPC.getD f.halt []).length))),
      ("individualCanonicalInstances",toJson (paths.bind fun t => t.messages[f.halt]?.map (·.size)))])),
  ("localWordReads",.arr ((plan.localWords.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray.map fun (pc,read) =>
    Json.mkObj [("pc",toJson pc),("producer",toJson read.producer),("interveningStores",toJson read.stores.length)])),
  ("callShapes",.arr (plan.callShapes.toList.toArray.map fun (pc,shape) => Json.mkObj [
    ("pc",toJson pc),("selector",toJson ("0x" ++ EvmSemantics.Hex.bytesToHex shape.selector)),
    ("selectorStore",toJson shape.selectorStore),("argumentStores",toJson shape.argumentStores)])),
  ("retainedWriterPCs",numbers (plan.residual.writers.toArray.qsort (· < ·))),
  ("readers",.arr (plan.residual.readers.map (reader plan.memory)))]

end Decompiler.MemoryPresentation.Diagnostics
