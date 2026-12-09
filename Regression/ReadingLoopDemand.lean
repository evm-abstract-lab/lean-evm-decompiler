import Decompiler.RegionRender

namespace Regression.ReadingLoopDemand

open Decompiler EvmSemantics SSA Projection

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def number (n : Nat) : Expr := .lit (UInt256.ofNat n)

private def summary : MemoryByteLoops.Summary := {
  kind := .post,header := 20,entryPC := 19,backPC := 29,exitPC := 30,
  readPC := 22,writePC := 23,bodyPCs := [20,22,23,25,27,29],
  sourceKind := .storage,source := .ref (.entry 20 1),
  destination := .ref (.entry 20 0),length := number 64,indexDepth := 0,indexStep := 32,
  changedDepths := [0,1],count := number 2,
  exitStack := [.binary 1 (.ref (.entry 20 0)) (number 64),
    .binary 1 (.ref (.entry 20 1)) (number 2),.ref (.entry 20 2)] }

private def row (pc : Nat) (op : UInt8) (inputs : List Ref) (output := false) : Line :=
  ⟨pc,⟨op,[]⟩,inputs,if output then some (.word pc) else none⟩

private def baseView (consumed : List Ref) : View := Id.run do
  let literals := [(1,160),(2,7),(3,64),(10,12),(11,13),(12,32)]
  let rows := literals.map (fun (pc,_) => (pc,row pc 0x60 [] true)) ++
    [(20,row 20 0x5b []),(22,row 22 0x54 [.entry 20 1] true),
     (23,row 23 0x52 [.entry 20 0,.word 22]),
     (25,row 25 1 [.entry 20 1,.word 2] true),
     (27,row 27 1 [.entry 20 0,.word 3] true),
     (29,row 29 0x57 [.word 3,.word 27])] ++
    consumed.zipIdx.map (fun (ref,k) => (40+k,row (40+k) 0x55 [.word 10,ref]))
  let content : MemoryBytes.FlowPlan := {
    captures := Std.HashMap.ofList [(20,.storageWords 20 (.ref (.entry 20 1)) (number 2))]
    loops := Std.HashMap.ofList [(20,summary)] }
  return {
    flow := {enabled := true},rows := Std.HashMap.ofList rows,
    values := Std.HashMap.ofList (literals.map fun (pc,n) => (pc,(number n,1))),
    memoryDisplay := {content},
    -- These are deliberately the stale physical interfaces. Neither the
    -- header's old loop operands nor the exit's old tuple may root demand.
    depths := Std.HashMap.ofList [(20,[0,1,2]),(30,[0,1])],
    incoming := Std.HashMap.ofList [
      (20,#[⟨19,⟨0,0,[.word 1,.word 2,.word 3]⟩⟩,
        ⟨29,⟨20,0,[.word 27,.word 25,.entry 20 2]⟩⟩]),
      (30,#[⟨29,⟨20,0,[.word 27,.word 25,.entry 20 2]⟩⟩])]
  }

private def demand (view : View) : IO Reading.LoopDemand.Result := do
  let some result := Reading.LoopDemand.analyze view [summary] |
    throw (IO.userError "well-wired reader loop demand unexpectedly fell back")
  return result

private def finalDepths (result : Reading.LoopDemand.Result) := (result.results.getD 20 []).mergeSort
private def initialDepths (result : Reading.LoopDemand.Result) := (result.entries.getD 20 []).mergeSort

private def distinctPhases : IO Unit := do
  let unused ← demand (baseView [])
  check ((finalDepths unused).isEmpty && initialDepths unused == [1])
    "builder initial key kept its unused final key or unrelated initial cursors alive"
  let destination ← demand (baseView [.entry 30 0])
  check (finalDepths destination == [0] && initialDepths destination == [0,1])
    "used final destination lost its initial operand or kept the unused final key"
  let key ← demand (baseView [.entry 30 1])
  check (finalDepths key == [1] && initialDepths key == [1])
    "used final storage key was confused with the builder's initial key"
  let both ← demand (baseView [.entry 30 0,.entry 30 1])
  check (finalDepths both == [0,1] && initialDepths both == [0,1])
    "parallel final cursor results were not both retained"
  let directAlias ← demand (baseView [.word 27])
  check (finalDepths directAlias == [0]) "a final ADD alias lost its loop result demand"
  let folded := RegionText.withCollapsedExits (baseView [])
  check ((folded.loopResults.map (·.getD 20 [])).any List.isEmpty &&
    folded.depths.getD 20 [] == [1] && !folded.depths.contains 30)
    "collapsed loop restored stale changedDepths after successful demand analysis"

private def relaysAndExternalAddresses : IO Unit := do
  let view := baseView [.entry 35 0]
  let relay := {view with
    depths := view.depths.insert 35 [0]
    incoming := view.incoming.insert 35 #[⟨34,⟨30,0,[.entry 30 0]⟩⟩]
    snapshotTargets := none,snapshotControl := none}
  let result ← demand relay
  check (finalDepths result == [0] && (result.entries.getD 35 []).contains 0)
    "an independently placed relay lost its final cursor argument"
  let view := baseView []
  let captured := {view with
    rows := view.rows.insert 40 (row 40 0x3c [.entry 30 1,.word 1,.word 2,.word 12])
    sampleBarriers := none,snapshotControl := none,regionAvailability := none
    memoryDisplay := {view.memoryDisplay with content := {view.memoryDisplay.content with
      captures := view.memoryDisplay.content.captures.insert 40
        (.source .externalCode 40 (number 0) (number 32))}}}
  let result ← demand captured
  check (finalDepths result == [1])
    "code_at(address) lost the cursor used as EXTCODECOPY's external address"
  let removed := {captured with readingDeadCaptures := captured.readingDeadCaptures.insert 40}
  let result ← demand removed
  check ((finalDepths result).isEmpty && (Projection.byteCapture removed 40).isNone)
    "an omitted byte capture revived its obsolete external-address cursor"
  let called := {view with
    rows := view.rows.insert 40 (row 40 0xfa
      [.word 10,.word 11,.entry 30 0,.word 12,.entry 30 1,.word 12] true)
    sampleBarriers := none,snapshotControl := none,regionAvailability := none
    memoryDisplay := {view.memoryDisplay with content := {view.memoryDisplay.content with
      consumers := view.memoryDisplay.content.consumers.insert 40 (.saved 20 (number 32))}}}
  let result ← demand called
  check (finalDepths result == [1])
    "byte-valued CALL kept its erased input address or lost its actual output address"

private def conservativeFallbacks : IO Unit := do
  let unknown := baseView [.word 22]
  check ((Reading.LoopDemand.analyze unknown [summary]).isNone)
    "an unknown live producer inside a removed loop was guessed away"
  let fallback := RegionText.withCollapsedExits unknown
  check (fallback.loopResults.isNone && (fallback.depths.getD 20 []).contains 0 &&
    (fallback.depths.getD 20 []).contains 1)
    "incomplete demand did not retain the original final cursor interface"
  let unwired := {baseView [] with incoming := {}, snapshotTargets := none,snapshotControl := none}
  check ((Reading.LoopDemand.analyze unwired [summary]).isNone)
    "missing loop-entry wiring authorized interface deletion"
  let invalid := baseView [.entry 30 1024]
  check ((Reading.LoopDemand.analyze invalid [summary]).isNone)
    "an unsupported stack depth authorized a partial demand result"

/-- The outgoing Stack has no explicit words: both cursors are in its
    implicit entry tail. An empty `words` list must not authorize deletion.
    No unknown target is added to incoming; preserving the entire old loop
    interface is what keeps the unlisted continuation conservative. -/
private def opaqueTail : IO Unit := do
  let view := baseView []
  let unresolved := {view with
    rows := (view.rows.insert 9 (row 9 0x35 [.word 10] true)).insert 40 (row 40 0x56 [.word 9])
    sampleBarriers := none,snapshotControl := none,regionAvailability := none
    owners := Std.HashMap.ofList [(1,0),(2,0),(3,0),(9,0),(10,0),(11,0),(12,0),(19,0),
      (20,20),(22,20),(23,20),(25,20),(27,20),(29,20),(30,30),(40,30)]
    blockEnds := Std.HashMap.ofList [(0,20),(20,30),(30,41)]
    jumpStacks := Std.HashMap.ofList [(40,⟨30,0,[]⟩)]}
  let result ← demand unresolved
  check (finalDepths result == [0,1] && initialDepths result == [0,1,2] &&
    (result.entries.getD 30 []).mergeSort == [0,1])
    "an implicit opaque-transfer tail lost the old header, exit, or final cursor interface"
  let missing := {unresolved with
    rows := unresolved.rows.insert 40 (row 40 0x56 [.word 1]),
    sampleBarriers := none,snapshotControl := none,regionAvailability := none}
  -- Keep another opaque transfer in the image, but make the loop's immediate
  -- literal edge to 160 absent. Reachability must fail closed, not conclude
  -- that the opaque transfer is unreachable using an incomplete edge table.
  let missing := {missing with
    rows := missing.rows.insert 100 (row 100 0x56 [.word 9])
    sampleBarriers := none,snapshotControl := none,regionAvailability := none
    owners := missing.owners.insert 100 100
    blockEnds := missing.blockEnds.insert 100 101}
  check ((Reading.LoopDemand.analyze missing [summary]).isNone)
    "a missing literal continuation authorized loop interface deletion"

def run : IO Unit := do
  distinctPhases
  relaysAndExternalAddresses
  conservativeFallbacks
  opaqueTail

end Regression.ReadingLoopDemand
