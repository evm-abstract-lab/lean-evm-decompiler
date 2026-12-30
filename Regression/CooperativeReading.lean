import Decompiler

namespace Regression.CooperativeReading

open Decompiler EvmSemantics

/-- Use the real SSA binder, def-use compiler and public projection builder.
    An empty byte plan isolates the final-expression/operand interface from
    the independent range/byte cooperation case below. -/
private def projectionView (ops : List Instr) (discharged : List Nat := []) : Projection.View :=
  let lines := (SSA.fragment 0 ⟨0,0,[]⟩ ops).lines
  let source : ByteArray := ⟨(ops.flatMap Instr.encode).toArray⟩
  let flow := IR.DefUse.compile source ops
  Projection.build (.ops ops.toArray) lines (discharged := Std.HashSet.ofList discharged)
    (flow := flow) (display := some ({},flow))

/-- Snapshot-preservation theorems do not by themselves check which snapshot
    the operand projector consumes, or whether layout evidence remains usable
    after cleanup. These cases cross that actual production interface twice. -/
private def repeatedProjection : IO Unit := do
  -- The target is discharged once. Its condition is still a real use on
  -- every subsequent cleanup; dropping the first *derived* input would erase it.
  let branch := projectionView
    [⟨0x36,[]⟩,⟨0x60,[5]⟩,⟨0x57,[]⟩,⟨0,[]⟩,⟨0x5b,[]⟩,⟨0,[]⟩] [3]
  for result in [branch,branch.finalize] do
    unless result.finalizeReport.status == .closed &&
        result.flow.operationInputs.getD 3 [] == [.word 0] do
      throw (IO.userError "repeated reading cleanup erased a discharged branch's condition")
  -- A dynamic jump carries two physical tail words besides its target.
  -- Feeding the final graph back as raw input would append that tail again.
  let dynamic := projectionView
    [⟨0x36,[]⟩,⟨0x36,[]⟩,⟨0x5f,[]⟩,⟨0x35,[]⟩,⟨0x56,[]⟩]
  for result in [dynamic,dynamic.finalize] do
    let inputs := result.flow.operationInputs.getD 4 []
    unless result.finalizeReport.status == .closed && inputs.length == 3 &&
        ([0,1,3] : List Nat).all (fun pc => inputs.count (.word pc) == 1) do
      throw (IO.userError "repeated reading cleanup lost or duplicated an opaque jump's tail")
  -- Exercise the dependency collector, its worklist order, and the
  -- finalizer together. The ordering lemma by itself does not tell us
  -- whether an implicit input reaches the next real closure round.
  -- These are open SSA fragments with entry parameters, not complete
  -- programs starting with values on a fresh EVM stack.
  for i in [:16] do
    let swap := projectionView [⟨UInt8.ofNat (0x90+i),[]⟩,⟨0x56,[]⟩]
    let expected := List.range (i+2)
    unless swap.finalizeReport.status == .closed && !swap.readingFallback &&
        swap.finalizeReport.limited &&
        (swap.depths.getD 0 []).mergeSort == expected &&
        swap.flow.operationInputs.getD 0 [] == expected.map (SSA.Ref.entry 0) &&
        swap.finalize.sameFinalRelations swap do
      throw (IO.userError s!"unstable implicit parameter order after SWAP{i+1}")
  -- The checked layout needs the computed value by its producer name. A
  -- one-use inliner must not immediately undo that demand before sourceExpr.
  let expression := projectionView
    [⟨0x36,[]⟩,⟨0x60,[1]⟩,⟨0x01,[]⟩,⟨0x5f,[]⟩,⟨0x52,[]⟩,⟨0,[]⟩]
  let result := (expression.pinWord 3).finalize
  unless result.finalizeReport.status == .closed && result.pinnedWords.contains 3 &&
      !result.values.contains 3 && result.sourceExpr (.producer 3) == some (.ref (.word 3)) do
    throw (IO.userError "reading cleanup undid a checked layout's explicit producer demand")

/-- The generic graph checker proves closure for its input graph. These cases
    additionally check the production SSA-to-tail adapter, source-visit marker,
    and the two real renderers' refusal boundary. -/
private def sourceTailBoundaries : IO Unit := do
  -- A caller places two values below a relay's jump target. A and H each
  -- have an empty explicit exit prefix; H consumes one value per visit.
  -- tail(H,0) must discover the caller's *second* value through A, without
  -- enumerating H[1], H[2], ... as unrelated cross-frame phi parameters.
  let ops : List Instr := [⟨0x36,[]⟩,⟨0x60,[1]⟩,⟨0x01,[]⟩,⟨0x60,[8]⟩,
    ⟨0x60,[9]⟩,⟨0x56,[]⟩,⟨0x5b,[]⟩,⟨0x60,[13]⟩,⟨0x56,[]⟩,
    ⟨0x5b,[]⟩,⟨0x5f,[]⟩,⟨0x55,[]⟩,⟨0x60,[13]⟩,⟨0x56,[]⟩]
  let view := projectionView ops
  unless view.finalizeReport.status == .closed && view.finalizeReport.limited &&
      !view.readingFallback && view.sourceBoundary 13 0 &&
      view.live.contains (.word 3) && !view.readingDead.contains 3 do
    throw (IO.userError "source-tail closure lost a caller producer behind an empty relay")
  let view := {view with edgeMoves := true}
  let emit (view : Projection.View) := BlockArguments.fragments
    ((view.rows[15]?.bind (Projection.instruction view)).getD "")
  let result := view.closeArguments emit
  let parameter : BlockArguments.Parameter := ⟨.block 13,0⟩
  unless result.report.status == .closed && result.report.limited &&
      (BlockArguments.parameters result.document).contains parameter &&
      (BlockArguments.finish result.document).contains "source parameters" do
    throw (IO.userError "a changing-frame value ceased to be an explicit source-visit parameter")
  -- A same-slot backedge is a finite ordinary dependency cycle, not evidence
  -- of a changing frame. It should keep the precise incoming value relation.
  let fixed := projectionView [⟨0x60,[7]⟩,⟨0x5b,[]⟩,⟨0x80,[]⟩,⟨0x5f,[]⟩,
    ⟨0x55,[]⟩,⟨0x60,[2]⟩,⟨0x56,[]⟩]
  unless fixed.finalizeReport.status == .closed && fixed.frameBoundaries.isEmpty do
    throw (IO.userError "a same-slot loop was mistaken for a changing-frame tail")
  -- Exhausting the *dependency* budget must not print a prior omission plan.
  -- Both actual reading orders select the complete physical source listing.
  let refused := view.finalize (budget := 1)
  unless refused.readingFallback && refused.finalizeReport.status == .incomplete do
    throw (IO.userError "dependency refusal continued with stale reading omissions")
  let lines := (SSA.fragment 0 ⟨0,0,[]⟩ ops).lines
  let source : ByteArray := ⟨(ops.flatMap Instr.encode).toArray⟩
  let physical := Reading.executableRows (IR.Body.ofBytes source)
  let tree : Region := .seq (.ops (ops.take 4).toArray)
    (.seq (.jump false 1 9) (.seq (.ops #[⟨0x5b,[]⟩])
      (.seq (.jump false 1 13) (.seq (.ops #[⟨0x5b,[]⟩,⟨0x5f,[]⟩,⟨0x55,[]⟩])
        (.jump false 1 13)))))
  unless sourceRegionText tree lines refused == physical do
    throw (IO.userError "source-order refusal did not select the complete physical listing")
  let some src := Reading.source? tree lines |
    throw (IO.userError "source-tail fixture lost its real source description")
  let some layout := Reading.layout? src |
    throw (IO.userError "source-tail fixture lost its checked reading layout")
  unless Reading.listing src layout refused (layout.val.operandEvidence src) == physical do
    throw (IO.userError "structured refusal did not select the complete physical listing")

/-- One physical helper returns a new word above a caller-owned tail. The two
    callers have different tail heights and different return destinations.
    A global union of return edges must not demand the first continuation's
    second slot from the other caller, whose program-entry stack is empty.
    The explicit returned word remains exact; the unmatched tail is sampled
    at its actual continuation entry instead of becoming a root parameter. -/
private def dynamicReturnTails : IO Unit := do
  let source := Hex.hexToBytes
    "34600b57602a60116022565b601b6022565b905f555f5260205ff35b5f5260205ff35b60079056"
  let program := decompile fullTrace source
  let prepared := prepareReading program
  let some src := Reading.source? program.layout program.sourceSSA |
    throw (IO.userError "shared-return fixture lost its source description")
  let some layout := Reading.layout? src |
    throw (IO.userError "shared-return fixture lost its checked reading layout")
  let evidence := layout.val.operandEvidence src
  let view := Projection.build program.layout program.sourceSSA (layout.val.argumentEdges src)
    (layout.val.dischargedSites src evidence.targets) (program.memoryMode.forBody program.executable)
    program.valueFlow prepared.program.memoryRanges prepared.display
  unless view.finalizeReport.status == .closed && !view.readingFallback &&
      view.sourceBoundary 17 1 && !view.sourceBoundary 17 0 &&
      (view.depths.getD 0 []).isEmpty && view.live.contains (.word 4) do
    throw (IO.userError "a shared dynamic return mixed caller tails or lost its explicit producer")
  let output := prepared.render
  unless output != renderIR program && !output.contains "receive @0(" &&
      output.contains "return_bytes(be32(7))" && output.contains "evm.sstore(0," do
    throw (IO.userError "shared-return tail demand forced physical fallback or lost the returned prefix")

/-- The protocol's versioning, closure, range meet, and normalization laws are
    checked by universal Lean theorems. This native integration case instead
    crosses the real source decoder, both abstract domains, their production
    adapter, and reading preparation. The old numeric solver cannot name a
    memory cell at an arbitrary calldata address; the byte domain can retain
    the same sampled address and return the stored word to the range domain. -/
def run : IO Unit := do
  repeatedProjection
  sourceTailBoundaries
  dynamicReturnTails
  -- p = calldataload(0); mstore(p, 7); return be32(mload(p)). DUP preserves
  -- the very same address sample, without assuming a particular calldata.
  let source : ByteArray := ⟨#[0x5f,0x35,0x80,0x60,7,0x90,0x52,0x51,0x5f,0x52,0x60,32,0x5f,0xf3]⟩
  let program := decompile fullTrace source
  let (base,_) := MemoryRangeFlow.analyze program.executable
  let some base := base | throw (IO.userError "cooperative fixture lost its range certificate")
  unless base.resultRanges[7]? == some MemoryRange.Range.top do
    throw (IO.userError "cooperative fixture no longer exercises a missing numeric memory fact")
  let result := Reading.Cooperative.analyze {tree := program.layout,source,lines := program.sourceSSA,ranges := some base}
  unless result.ranges[7]? == some (MemoryRange.Range.exact 7) do
    throw (IO.userError "closed byte content did not refine the numeric source result")
  unless result.report.closure == .closed && !result.exhausted && result.content.closed do
    throw (IO.userError "production range/byte/layout exchange did not reach closure")
  let prepared := prepareReading program
  let some (display,_) := prepared.display | throw (IO.userError "cooperation missing from reading preparation")
  unless display.cooperation.any (fun report => report.closure == .closed) do
    throw (IO.userError "the public reading path did not use the cooperative result")

end Regression.CooperativeReading
