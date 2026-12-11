import Decompiler
import Decompiler.Reading.RegionBytes
import Decompiler.Reading.Finalize

namespace Regression.ByteRegionReading

open Decompiler MemoryBytes Reading EvmSemantics

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def first : RegionRef := ⟨8,3,0⟩
private def second : RegionRef := ⟨8,3,1⟩

private def phi (reference other : RegionRef) (initial : Nat) : RegionPhiPlan := {
  slot := ⟨reference,numeral (32*reference.slot),numeral 32⟩
  incoming := [
    {source := 1,value := .word (numeral initial),paths := [{}]},
    {source := 20,value := .region other (numeral 32),regions := [first,second],paths := [{}]}] }

/-- Cyclic region dependencies are finite graph edges. They require actual
    definitions, and predecessor locations govern multiplicity and samples. -/
private def dependencyClosure : IO Unit := do
  let a := Finalize.Dependency.region first
  let b := Finalize.Dependency.region second
  let word := Finalize.Dependency.scalar (.word 7)
  let graph : Finalize.Graph := {
    roots := [(24,[a])]
    inputs := Std.HashMap.ofList [(a,[word,b]),(b,[a]),(word,[])]
    inputSites := Std.HashMap.ofList [(a,[(20,[word,b])]),(b,[(21,[a])])] }
  let some closed := Finalize.close graph 20 | throw (IO.userError "finite region cycle refused dependency closure")
  let uses := Finalize.uses graph closed.live
  check (closed.live.contains a && closed.live.contains b &&
    uses.count.getD word 0 == 1 && uses.consumer[word]? == some 20)
    "region input was lost, counted twice, or assigned to the header"
  let absent := {graph with inputs := graph.inputs.erase b}
  check ((Finalize.close absent 20).isNone) "missing region definition was treated as an empty dependency list"
  let wrongSite := {graph with inputSites := graph.inputSites.insert a [(20,[b])]}
  check ((Finalize.close wrongSite 20).isNone) "use-site metadata silently omitted a region input"
  let capture := {graph with roots := [(24,[.capture first.header])],inputs := {}}
  let some unrelated := Finalize.close capture 20 | throw (IO.userError "capture closure changed unexpectedly")
  check (!unrelated.live.contains a) "a capture PC was confused with a region identity"

private def postEdgeScopes : IO Unit := do
  let view : Projection.View := {
    memoryDisplay := {content := {callResults := Std.HashMap.ofList [(20,⟨numeral 0,numeral 32⟩)]}} }
  let returned : RegionEdgeValue := {
    source := 20,value := .returnedPrefix 20 (numeral 32),paths := [{samples := [20]}] }
  check (view.regionEdgeAvailable returned) "completed predecessor CALL was rejected by a pre-instruction scope"
  check (!view.regionEdgeAvailable {returned with paths := [{}]})
    "uncompleted CALL result was made available at an edge"
  let region := {returned with value := .region first (numeral 32),paths := [{samples := [8],captures := [8]}]}
  check (!view.regionEdgeAvailable region && view.regionEdgeAvailable {region with regions := [first]})
    "source/capture permission manufactured a region binding"
  let entry := {returned with value := .word (.ref (.entry 8 2))}
  check (!view.regionEdgeAvailable entry && view.regionEdgeAvailable {entry with entries := [8]})
    "an unrelated declared entry parameter was used as an actual predecessor binding"
  let condition := Expr.ref (.word 7)
  let choice : RegionEdgeValue := {
    source := 20
    value := .select condition (.saved 9 (numeral 32)) .empty
    paths := [
      {conditions := [(condition,true)],samples := [7],captures := [9]},
      {conditions := [(condition,false)],samples := [7]}] }
  check (view.regionEdgeAvailable choice)
    "a guarded capture was required outside its selected phi argument branch"
  check (!view.regionEdgeAvailable {choice with value := .saved 9 (numeral 32)})
    "a branch-local capture escaped into an unconditional phi argument"
  let regional := {choice with
    value := .select condition (.region first (numeral 32)) .empty
    paths := [
      {conditions := [(condition,true)],samples := [7],regions := [first]},
      {conditions := [(condition,false)],samples := [7]}]}
  check (view.regionEdgeAvailable regional &&
    !view.regionEdgeAvailable {regional with value := .region first (numeral 32)})
    "region permission was intersected across a lazy choice or escaped its selected branch"
  let observed : RegionPhiPlan := {
    slot := ⟨first,numeral 0,numeral 32⟩
    incoming := [{returned with value := .word (.ref (.word 7))}] }
  let presentation : MemoryPresentation.Plan := {content := {regionPhis := [observed]}}
  check ((presentation.contentUses 20).contains (.word 7) && (presentation.contentUses 8).isEmpty)
    "initial scalar demand attributed a phi input to the header instead of its edge"

private def tupleText : IO Unit := do
  let phis := [phi first second 11,phi second first 29]
  let some binding := RegionBytes.group 8 phis | throw (IO.userError "complete region tuple was rejected")
  let code := RegionBytes.render binding fun edge => {
    lines := #[s!"edgeLocal{edge.source} = selected_bytes()"]
    value := s!"edgeLocal{edge.source}" }
  check (code.startsWith "(region8_3_0, region8_3_1) = phi_bytes {" &&
    (code.splitOn " = phi_bytes").length == 2 &&
    code.contains "from @1: lazy {" && code.contains "from @20: lazy {" &&
    (code.splitOn "value {\n").length == 5)
    "region parameters were sequential assignments or leaked component-local names"
  let beforeArm := (code.splitOn "from @1: lazy {").head?.getD ""
  check (!beforeArm.contains "edgeLocal") "a selected edge's statements were eagerly hoisted above its arm"
  let duplicate := [phi first second 11,phi first first 29]
  check ((RegionBytes.group 8 duplicate).isNone) "duplicate region target was printed as a tuple"
  let missing := [phi first second 11,{phi second first 29 with incoming := (phi second first 29).incoming.take 1}]
  check ((RegionBytes.group 8 missing).isNone) "missing phi argument received an implicit empty fallback"
  let program := decompile fullTrace ⟨(List.replicate 25 (0x5b : UInt8)).toArray⟩
  let view : Projection.View := {
    rows := Std.HashMap.ofList (program.sourceSSA.toList.map fun row => (row.pc,row))
    memoryDisplay := {content := {regionPhis := phis}} }
  let view := {view with
    regionAvailability := some (RegionAvailability.compute view.rows view.memoryDisplay.content)}
  check (view.regionInterfacesAvailable && (Projection.regionParameters view 8).length == 1)
    "the projection did not publish one complete tuple declaration"
  let argument := ((phi first second 11).incoming[1]!).value
  let boundArgument : RegionEdgeValue := {
    source := 20,value := argument,regions := [first,second],paths := [{}] }
  check (view.regionEdgeAvailable boundArgument &&
    !view.regionEdgeAvailable {boundArgument with regions := []})
    "an edge-cache hit reused permission after the same source lost its region binding"
  let incomplete := {view with regionAvailability := none, memoryDisplay := {view.memoryDisplay with content :=
    {view.memoryDisplay.content with regionPhis := missing}}}
  check (incomplete.finalize.readingFallback)
    "a malformed region interface escaped the whole-reading physical fallback"

def run : IO Unit := do
  dependencyClosure
  postEdgeScopes
  tupleText

end Regression.ByteRegionReading
