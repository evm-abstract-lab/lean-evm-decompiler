import Regression.MemorySSA
import Regression.ByteContent
import Decompiler.Memory.Presentation
import Decompiler.Memory.ByteControlFacts

namespace Regression.MemoryLiveness
open Decompiler EvmSemantics EVM IR MemoryPresentation MemoryRange MemoryRangeFlow

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Item where
  | op (byte : UInt8)
  | push (value : Nat)
  | target (name : String)
  | label (name : String)
  | site (name : String) (byte : UInt8)

private structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

/-- Named sites are assembled independently of the presentation analysis.
    Both the field offset and the branch shape vary across the fixtures. -/
private def assemble (items : List Item) : Fixture := Id.run do
  let mut sites : Std.HashMap String Nat := {}
  let mut pc := 0
  for item in items do
    match item with
    | .label name | .site name _ => sites := sites.insert name pc
    | _ => pure ()
    pc := pc + match item with | .push _ | .target _ => 3 | _ => 1
  let push (n : Nat) : List UInt8 := [0x61,UInt8.ofNat (n/256),UInt8.ofNat n]
  let bytes := items.flatMap fun item => match item with
    | .op byte | .site _ byte => [byte]
    | .push n => push n
    | .target name => push (sites.getD name 0)
    | .label _ => [0x5b]
  return ⟨⟨bytes.toArray⟩,sites⟩

private def reading (f : Fixture) : Program × MemoryPresentation.Plan := Id.run do
  let program := decompile fullTrace f.code
  let ranges := (MemoryRangeFlow.analyze program.executable).1
  let plan := MemoryPresentation.build f.code program.sourceSSA
    (program.memoryMode.forBody program.executable) ranges
  return (program,plan)

private def visible (f : Fixture) (plan : MemoryPresentation.Plan) (name : String) : Bool :=
  plan.memory.contains (f.sites.getD name f.code.size)

private def rawReturn : List Item := [.push 0,.op 0x35,.push 0,.site "return" 0xf3]

private def inputLength (entry : Invocation) (length : Nat) : Invocation :=
  {entry with environment := {entry.environment with calldata := be32 (UInt256.ofNat length)}}

private def domains : IO Unit := do
  check (ByteSpans.join [⟨0,64⟩] [⟨32,128⟩] == [⟨0,128⟩])
    "overlapping byte demands were not normalized"
  check (ByteSpans.join [⟨0,32⟩] [⟨32,64⟩] == [⟨0,64⟩])
    "adjacent byte demands were not normalized"
  check (ByteSpans.subtract [⟨0,128⟩] ⟨64,96⟩ == [⟨0,64⟩,⟨96,128⟩])
    "a fixed overwrite failed to cut a hole in a wide demand"
  check (ByteSpans.subtract [⟨64,96⟩] ⟨64,65⟩ == [⟨65,96⟩])
    "a byte overwrite removed the surviving word suffix"
  check (ByteSpans.subtract [⟨64,96⟩] ⟨80,80⟩ == [⟨64,96⟩])
    "an empty overwrite killed a byte demand"
  let many := (List.range 40).map fun i => (⟨4*i,4*i+1⟩ : ByteSpan)
  check (ByteSpans.limit many == [⟨0,157⟩])
    "fragment widening failed to retain every old live byte"
  let maximum := UInt256.size-1
  let beyond := ByteSpan.ofWindow ⟨Range.exact maximum,Range.exact 32⟩
  check (beyond == [⟨maximum,maximum+32⟩] &&
    ByteSpans.subtract beyond ⟨0,32⟩ == beyond)
    "a memory window end wrapped at the machine-word modulus"

private def overwrittenUnknownReturn (entry : Invocation) : IO Unit := do
  for field in [64,160] do
    let f := assemble ([.push 42,.push field,.site "old" 0x52,
      .push 7,.push field,.site "new" 0x52] ++ rawReturn)
    let (program,plan) := reading f
    check (plan.complete && !visible f plan "old" && visible f plan "new")
      "a wide raw RETURN retained a fully overwritten fixed field"
    let final ← Regression.MemorySSA.execute program (inputLength entry (field+32))
    check (final.world.hReturn == ⟨Array.replicate field 0⟩ ++ be32 7)
      "presentation liveness changed the actual returned bytes"

private def partialAndCumulative (entry : Invocation) : IO Unit := do
  -- One byte cannot kill the other 31 bytes of the old word.
  let partial_ := assemble ([.push 42,.push 64,.site "old" 0x52,
    .push 170,.push 64,.site "byte" 0x53] ++ rawReturn)
  let (program,plan) := reading partial_
  check (plan.complete && visible partial_ plan "old" && visible partial_ plan "byte")
    "a one-byte overwrite hid a still-observed word suffix"
  let final ← Regression.MemorySSA.execute program (inputLength entry 96)
  check (final.world.hReturn[64]! == 170 && final.world.hReturn[95]! == 42)
    "partial overwrite lost the old suffix or new byte"
  -- Two unaligned writes jointly cover the whole old word. Neither one
  -- covers the entire unknown return window, nor the old field by itself.
  let cumulative := assemble ([.push 42,.push 64,.site "old" 0x52,
    .push 7,.push 48,.site "left" 0x52,
    .push 9,.push 80,.site "right" 0x52] ++ rawReturn)
  let (_,plan) := reading cumulative
  check (plan.complete && !visible cumulative plan "old" &&
    visible cumulative plan "left" && visible cumulative plan "right")
    "separate definite overwrites did not kill the fully covered old field"

private def branchCoverage : IO Unit := do
  for both in [false,true] do
    let right := if both then [.push 9,.push 96,.site "right" 0x52] else []
    let f := assemble ([.push 42,.push 96,.site "old" 0x52,
      .op 0x34,.target "rightBranch",.op 0x57,
      .push 7,.push 96,.site "left" 0x52,.target "join",.op 0x56,
      .label "rightBranch"] ++ right ++ [.label "join"] ++ rawReturn)
    let (_,plan) := reading f
    check (plan.complete && visible f plan "old" == !both)
      "branch join confused may-overwrite with definite overwrite on every path"

private def loopCoverage (entry : Invocation) : IO Unit := do
  -- The loop may execute zero times. A write on the back edge cannot kill
  -- the old field on the direct exit path; a later iteration can still use
  -- the most recent write. The residual RETURN has an independent length.
  let f := assemble ([.push 42,.push 64,.site "old" 0x52,.op 0x34,
    .label "loop",.op 0x80,.op 0x15,.target "exit",.op 0x57,
    .push 7,.push 64,.site "iteration" 0x52,
    .push 1,.op 0x90,.op 0x03,.target "loop",.op 0x56,
    .label "exit",.op 0x50] ++ rawReturn)
  let (program,plan) := reading f
  check (plan.complete && visible f plan "old" && visible f plan "iteration")
    "a loop overwrite erased the zero-iteration exit's old field"
  for (count,value) in [(0,42),(1,7)] do
    let input := inputLength entry 96
    let input := {input with environment := {input.environment with weiValue := count}}
    let final ← Regression.MemorySSA.execute program input
    check (final.world.hReturn == ⟨Array.replicate 64 0⟩ ++ be32 value)
      "loop liveness changed the zero/one-iteration returned field"

private def uncertainEffects : IO Unit := do
  -- An unknown destination does not definitely cover the earlier field.
  let alias_ := assemble ([.push 42,.push 64,.site "old" 0x52,
    .push 9,.push 32,.op 0x35,.site "alias" 0x52] ++ rawReturn)
  let (_,plan) := reading alias_
  check (plan.complete && visible alias_ plan "old" && visible alias_ plan "alias")
    "a may-alias write was treated as a definite field overwrite"
  -- MSIZE observes expansion independently of the surviving byte values.
  let extent := assemble [.push 42,.push 64,.site "old" 0x52,
    .push 7,.push 64,.site "new" 0x52,.op 0x59,.op 0x00]
  let (_,plan) := reading extent
  check (plan.complete && visible extent plan "old" && visible extent plan "new")
    "byte-demand subtraction also removed an extent demand"
  -- A CALL's output capacity is not a promise to write that whole interval.
  let call := assemble ([.push 42,.push 0,.site "old" 0x52,
    .push 32,.push 0,.push 0,.push 0,.push 0x4321,.push 0xffff,.op 0xfa,.op 0x50] ++ rawReturn)
  let (_,plan) := reading call
  check (plan.complete && visible call plan "old")
    "a call output capacity killed bytes that a short return may leave intact"
  -- MCOPY reads the old source version before its overlapping destination.
  let copy := assemble ([.push 42,.push 0,.site "old" 0x52,
    .push 32,.push 0,.push 1,.op 0x5e] ++ rawReturn)
  let (_,plan) := reading copy
  check (plan.complete && visible copy plan "old")
    "an overlapping MCOPY lost its source producer"

private def wethInitialization : IO Unit := do
  let source := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let program := decompile fullTrace source
  let ranges := (MemoryRangeFlow.analyze program.executable).1
  let plan := MemoryPresentation.build source program.sourceSSA
    (program.memoryMode.forBody program.executable) ranges
  check (plan.complete && !plan.memory.contains 4 && plan.hiddenStores.contains 4)
    "WETH's old free-pointer initialization survived both getter overwrites"
  -- The later free-pointer writes still have a genuine residual consumer;
  -- arbitrary-input wrap cases must not be silently specialized away.
  check (plan.memory.contains 1288 && plan.memory.contains 2907)
    "WETH lost the later pointer definitions consumed by its raw return"

/-- The residual adapter must work even when no byte-content plan is available.
    These are real decoded SSA operands and real source edges, not fabricated
    demand states. Universal subtraction/lifetime laws are proved separately;
    these checks connect their inputs to execution of the source bytecode. -/
private def symbolicResidual (entry : Invocation) : IO Unit := do
  let returned := [.push 32,.op 0x90,.site "read" 0xf3]
  let overwritten := assemble ([.push 0,.op 0x35,
    .push 42,.op 0x81,.site "old" 0x52,
    .push 9,.push 32,.op 0x35,.site "alias" 0x52,
    .push 7,.op 0x81,.site "last" 0x52] ++ returned)
  let p := decompile fullTrace overwritten.code
  let plan := MemoryPresentation.build p.source p.sourceSSA .concrete
  check (plan.complete && !visible overwritten plan "old" &&
    !visible overwritten plan "alias" && visible overwritten plan "last")
    "a same-snapshot symbolic overwrite retained older possibly-aliasing writes"
  let report := plan.residual.readers.find? (·.pc == overwritten.sites.getD "read" 0)
  check (plan.residual.analyzed && report.any fun report =>
    report.complete && report.writerPCs == #[overwritten.sites.getD "last" 0] &&
    report.symbolicWriterPCs == report.writerPCs && report.numericWriterPCs.isEmpty &&
    report.fullCutPCs.contains (overwritten.sites.getD "last" 0) &&
    report.identityLossEdges.isEmpty && report.processed > 0)
    "the production reader diagnostic lost its actual writer or definite cut"
  for other in [128,129,160] do
    let input := {entry with environment := {entry.environment with
      calldata := be32 128 ++ be32 (UInt256.ofNat other)}}
    check ((← Regression.MemorySSA.execute p input).world.hReturn == be32 7)
      "symbolic residual demand changed the latest dynamically addressed word"
  let unknown := assemble ([.push 0,.op 0x35,
    .push 42,.op 0x81,.site "old" 0x52,
    .push 9,.push 32,.op 0x35,.site "alias" 0x52] ++ returned)
  let p := decompile fullTrace unknown.code
  let plan := MemoryPresentation.build p.source p.sourceSSA .concrete
  check (plan.complete && visible unknown plan "old" && visible unknown plan "alias")
    "two different unknown addresses were mistaken for disjoint objects"
  for (other,expected) in [(128,9),(160,42)] do
    let input := {entry with environment := {entry.environment with
      calldata := be32 128 ++ be32 (UInt256.ofNat other)}}
    check ((← Regression.MemorySSA.execute p input).world.hReturn == be32 expected)
      "a residual may-alias write lost its actual overwrite behavior"
  let partial_ := assemble ([.push 0,.op 0x35,
    .push 42,.op 0x81,.site "old" 0x52,
    .push 170,.op 0x81,.site "byte" 0x53] ++ returned)
  let p := decompile fullTrace partial_.code
  let plan := MemoryPresentation.build p.source p.sourceSSA .concrete
  check (plan.complete && visible partial_ plan "old" && visible partial_ plan "byte")
    "a symbolic byte write killed the unwritten part of its predecessor word"
  let input := {entry with environment := {entry.environment with calldata := be32 128}}
  let result ← Regression.MemorySSA.execute p input
  check (result.world.hReturn.size == 32 && result.world.hReturn[0]! == 170 &&
    result.world.hReturn[31]! == 42)
    "a symbolic partial overwrite changed its prefix or surviving suffix"

/-- These assertions check the connection between source SSA, budget control
    and the report returned by the production build. They do not reconstruct
    a second solver or claim that a printed PC count proves byte semantics. -/
private def residualDiagnostics : IO Unit := do
  let f := assemble [.push 42,.push 128,.site "old" 0x52,
    .push 0,.site "sample" 0x35,.push 32,.op 0x90,.site "read" 0xf3]
  let p := decompile fullTrace f.code
  let plan := MemoryPresentation.build p.source p.sourceSSA .concrete
  let report := plan.residual.readers.find? (·.pc == f.sites.getD "read" 0)
  check (report.any fun report =>
    report.writerPCs == #[f.sites.getD "old" 0] &&
    report.numericWriterPCs == report.writerPCs && report.symbolicWriterPCs.isEmpty &&
    report.identityLossVisits > 0 && report.identityLossEdges.any fun edge =>
      edge.predecessor == f.sites.getD "sample" 0 &&
      edge.references.contains (.word (f.sites.getD "sample" 0)))
    "the report did not name the actual source definition that retired the reader snapshot"
  let limited := MemoryPresentation.build p.source p.sourceSSA .concrete none {} {} (some 0)
  check (!limited.complete && limited.residual.analyzed && limited.residual.budgetFallback &&
    limited.residual.writers.contains (f.sites.getD "old" 0) &&
    limited.residual.readers.any fun report => report.budgetExhausted && !report.complete &&
      !report.writerPCs.contains (f.sites.getD "old" 0))
    "budget fallback invented an observed writer dependency on an unvisited path"

/-- The branch supplies a real, common bound for a dynamic pointer. The
    complete byte image now recovers this variable-length RETURN, including
    the earlier CALL's short output. First compare that production claim at
    actual EVM checkpoints. Then conservatively withdraw only the RETURN
    claim to exercise the residual adapter with the same source facts; this
    does not assert that the default reading still has a raw consumer. -/
private def contextualResidual (entry : Invocation) : IO Unit := do
  let f := assemble [
    .push 0,.op 0x35,.op 0x80,.push 1024,.op 0x90,.op 0x10,
    .target "inside",.op 0x57,.op 0x00,.label "inside",
    .push 32,.push 64,.op 0x35,.push 0,.push 0,.push 0x4321,.push 0xffff,
    .op 0xfa,.op 0x50,
    .push 42,.op 0x81,.push 32,.op 0x01,.site "old" 0x52,
    .push 7,.op 0x81,.site "left" 0x52,
    .push 9,.op 0x81,.push 32,.op 0x01,.site "right" 0x52,
    .push 32,.op 0x35,.op 0x90,.site "read" 0xf3]
  let p := decompile fullTrace f.code
  let prepared := prepareReading p (profile := .unrestricted)
  let some (plan,_) := prepared.display
    | throw (IO.userError "missing the actual contextual residual presentation")
  let read := f.sites.getD "read" 0
  check (plan.complete && plan.content.closed && !visible f plan "old" &&
    plan.content.consumers.contains read)
    "the complete byte image lost the actual guarded return consumer"
  let child := {Account.empty with code := Hex.hexToBytes "607f5f5360015ff3"}
  for (pointer,width,output) in [(0,64,128),(1,33,65),(255,96,319),(1023,32,0),(1024,64,0)] do
    let payload := be32 (UInt256.ofNat pointer) ++ be32 (UInt256.ofNat width) ++
      be32 (UInt256.ofNat output)
    let input := {entry with
      accounts := entry.accounts.set 0x4321 child
      environment := {entry.environment with calldata := payload}}
    let observed ← IO.mkRef false
    let _ ← ByteContent.inspect prepared.program plan.content input fun pc _ _ _ =>
      if pc == read then observed.set true else pure ()
    check ((← observed.get) == (pointer < 1024))
      "the guarded return claim escaped its actual accepted/rejected source path"
  let rawContent := {plan.content with consumers := plan.content.consumers.erase read}
  let raw := MemoryPresentation.build prepared.program.source prepared.program.sourceSSA
    (prepared.program.memoryMode.forBody prepared.program.executable) prepared.program.memoryRanges
    plan.buffers rawContent
  check (raw.complete && !visible f raw "old" && raw.residual.readers.any (·.pc == read))
    "a writer-local non-wrapping pointer fact failed to cut an older residual dependency"
  -- This second ablation removes only the optional common refinements from
  -- that same raw-consumer input. The adapter must then keep the wrapping
  -- alternative, rather than reconstructing or assuming an address fact.
  let withoutFacts := MemoryPresentation.build prepared.program.source prepared.program.sourceSSA
    (prepared.program.memoryMode.forBody prepared.program.executable) prepared.program.memoryRanges
    plan.buffers {rawContent with commonFacts := {}}
  check (withoutFacts.complete && visible f withoutFacts "old")
    "symbolic residual subtraction assumed a natural offset without its writer-local fact"

/-- An unknown jump decoded in an unentered block or after a terminal must
    not add edges to a complete source-bound range certificate. Keep those
    source effects printable, while diagnosing only certified predecessors of
    the reachable reader. Without a certificate the original broad graph is
    still required; this check exercises both production graph choices. -/
private def unreachableResidualEdges : IO Unit := do
  let f := assemble ([.target "live",.op 0x56,
    .label "dead",.push 9,.push 160,.site "deadStore" 0x52,
    .push 0,.op 0x35,.op 0x56,
    .label "live",.push 42,.push 128,.site "liveStore" 0x52] ++ rawReturn ++
    [.push 7,.push 192,.site "dataStore" 0x52,.push 0,.op 0x35,.op 0x56])
  let p := decompile fullTrace f.code
  let (some ranges,_) := MemoryRangeFlow.analyze p.executable
    | throw (IO.userError "missing the source-bound unreachable-edge certificate")
  let plan := MemoryPresentation.build p.source p.sourceSSA .concrete (some ranges)
  let report := plan.residual.readers.find? (·.pc == f.sites.getD "return" 0)
  check (plan.complete && visible f plan "deadStore" && visible f plan "dataStore" &&
    report.any fun report => report.writerPCs.contains (f.sites.getD "liveStore" 0) &&
      !report.writerPCs.contains (f.sites.getD "deadStore" 0) &&
      !report.writerPCs.contains (f.sites.getD "dataStore" 0))
    "an unentered source/data island contaminated a certified residual reader"
  let fallback := MemoryPresentation.build p.source p.sourceSSA .concrete
  let report := fallback.residual.readers.find? (·.pc == f.sites.getD "return" 0)
  check (fallback.complete && report.any fun report =>
    report.writerPCs.contains (f.sites.getD "deadStore" 0) &&
    report.writerPCs.contains (f.sites.getD "dataStore" 0))
    "missing range evidence incorrectly inherited the certificate's empty edges"

/-- Source-level adapter coverage for shared helpers: the same physical
    helper executes twice in sequence, but its two return contexts form a
    DAG. Projecting them to one source PC would invent a cycle. The closure
    theorems cover arbitrary accepted routes; this checks actual source/SSA,
    range-key construction, context ordering and the scheduling boundary. -/
private def controlContexts : IO Unit := do
  let f := assemble [
    .target "afterFirst",.target "helper",.op 0x56,
    .label "afterFirst",.target "afterSecond",.target "helper",.op 0x56,
    .label "afterSecond",.op 0x00,
    .label "helper",.push 42,.push 64,.op 0x52,.op 0x56]
  let p := decompile fullTrace f.code
  let (some ranges,_) := MemoryRangeFlow.analyze p.executable
    | throw (IO.userError "missing shared-helper source range certificate")
  let img := Graph.index p.source (p.sourceSSA.map (·.instruction)).toList
  let some control := MemoryBytes.ByteControl.build ranges img
    | throw (IO.userError "contextual block graph rejected the shared-helper source")
  let helpers := control.nodes.filter (·.key.1 == f.sites.getD "helper" 0)
  let some graph := MemoryBytes.Schedule.build control.successors
    | throw (IO.userError "contextual successors did not index their actual nodes")
  let some cyclic := MemoryBytes.Schedule.cyclic graph
    | throw (IO.userError "contextual source SCC traversal did not close")
  check (helpers.size == 2 && !(cyclic.any id) && control.processed > 0)
    "sequential calls to one shared source helper acquired an artificial cycle"
  check ((MemoryBytes.ByteControl.build ranges img 0).isNone)
    "an exhausted context-graph budget published an unfinished source graph"

/-- The helper only returns. Its second invocation occurs after the sole
    memory reader, so the second byte write cannot reach that reader. A graph
    projected to physical PCs instead invents secondCall -> helper -> first.
    MSTORE8 deliberately prevents the word-source forwarding rule from
    replacing the raw MLOAD whose production dependencies we check below. -/
private def sequentialHelper (base : Nat) : Fixture := assemble [
  .push 17,.push base,.site "firstWrite" 0x53,
  .target "first",.target "helper",.site "firstCall" 0x56,
  .label "first",.push base,.site "read" 0x51,.push 0,.op 0x55,
  .push 127,.push base,.site "secondWrite" 0x53,
  .target "second",.target "helper",.site "secondCall" 0x56,
  .label "second",.op 0x00,
  .label "helper",.site "back" 0x56]

/-- Both invocations execute the same physical MLOAD, but the second sees
    an overwritten byte. Seeding only either helper context drops a required
    writer: the later byte cuts the old byte on the second call's path, while
    it does not exist on the first call's path. Both loads escape through
    distinct SSTOREs, allowing the actual source execution to check them. -/
private def readingHelper (base : Nat) : Fixture := assemble [
  .push 17,.push base,.site "firstWrite" 0x53,
  .target "first",.push base,.target "helper",.site "firstCall" 0x56,
  .label "first",.push 0,.op 0x55,
  .push 127,.push base,.site "secondWrite" 0x53,
  .target "second",.push base,.target "helper",.site "secondCall" 0x56,
  .label "second",.push 1,.op 0x55,.op 0x00,
  .label "helper",.site "read" 0x51,.op 0x90,.site "back" 0x56]

/-- These are real Presentation.build results with no byte-content claims,
    not a reimplementation of its worklist. Non-word writes stay printable
    in that conservative configuration; the diagnostic writer set measures
    their actual residual-reader dependencies independently of rendering. -/
private def residualControlContexts (entry : Invocation) : IO Unit := do
  for base in [64,160] do
    let f := sequentialHelper base
    let p := decompile fullTrace f.code
    let (some ranges,_) := MemoryRangeFlow.analyze p.executable
      | throw (IO.userError "missing sequential-helper range certificate")
    let plan := MemoryPresentation.build p.source p.sourceSSA .concrete (some ranges)
    let first := f.sites.getD "firstWrite" 0
    let second := f.sites.getD "secondWrite" 0
    let read := f.sites.getD "read" 0
    let report := plan.residual.readers.find? (·.pc == read)
    check (plan.complete && plan.residual.contextual && plan.loads.isEmpty &&
      plan.content.loads.isEmpty && plan.memory.contains read &&
      plan.residual.writers.contains first && !plan.residual.writers.contains second &&
      report.any fun r => r.complete && r.writerPCs == #[first])
      "a later helper caller's write leaked backwards into the first caller's raw read"
    let final ← Regression.MemorySSA.execute p entry
    check (final.halt == .Success && (final.world.accountMap entry.environment.address).storage 0 ==
      UInt256.ofNat (17*256^31))
      "the first helper caller did not store its actual earlier byte value"
    let limited := MemoryPresentation.build p.source p.sourceSSA .concrete
      (some ranges) {} {} (some 0)
    check (!limited.complete && limited.residual.contextual &&
      limited.residual.budgetFallback && limited.residual.writers.contains first &&
      limited.residual.writers.contains second)
      "contextual residual budget exhaustion discarded an unvisited writer"
    let fallback := MemoryPresentation.build p.source p.sourceSSA .concrete
    check (fallback.complete && !fallback.residual.contextual &&
      fallback.residual.writers.contains first && fallback.residual.writers.contains second)
      "missing range evidence reused context-specific return edges"
    let other := decompile fullTrace (sequentialHelper (base+32)).code
    let (some foreign,_) := MemoryRangeFlow.analyze other.executable
      | throw (IO.userError "missing foreign source range certificate")
    let mismatched := MemoryPresentation.build p.source p.sourceSSA .concrete (some foreign)
    check (!foreign.matchesBody p.executable && mismatched.complete &&
      !mismatched.residual.contextual && mismatched.residual.writers.contains first &&
      mismatched.residual.writers.contains second)
      "a foreign source certificate supplied residual-control contexts"
    check ((ResidualControl.build ranges 0).isNone)
      "the residual context builder published an unfinished zero-budget graph"

    let f := readingHelper base
    let p := decompile fullTrace f.code
    let (some ranges,_) := MemoryRangeFlow.analyze p.executable
      | throw (IO.userError "missing shared-reader range certificate")
    let plan := MemoryPresentation.build p.source p.sourceSSA .concrete (some ranges)
    let read := f.sites.getD "read" 0
    let helper := f.sites.getD "helper" 0
    let first := f.sites.getD "firstWrite" 0
    let second := f.sites.getD "secondWrite" 0
    let instances := ranges.states.toList.filter (·.1.1 == read)
    let report := plan.residual.readers.find? (·.pc == read)
    check (instances.length == 2 && plan.complete && plan.residual.contextual &&
      plan.loads.isEmpty && plan.content.loads.isEmpty && plan.memory.contains read &&
      plan.residual.writers.contains first && plan.residual.writers.contains second &&
      report.any fun r => r.complete && r.writerPCs.size == 2 &&
        r.writerPCs.contains first && r.writerPCs.contains second)
      "a physical raw reader failed to seed every admitted helper invocation"
    check (report.any fun r =>
      [f.sites.getD "firstCall" 0,f.sites.getD "secondCall" 0].all fun source =>
        r.identityLossEdges.any fun edge => edge.predecessor == source &&
          edge.successor == helper && edge.references.contains (.entry helper 0))
      "context indices replaced physical source identities during entry rebinding"
    let final ← Regression.MemorySSA.execute p entry
    let account := final.world.accountMap entry.environment.address
    check (final.halt == .Success && account.storage 0 == UInt256.ofNat (17*256^31) &&
      account.storage 1 == UInt256.ofNat (127*256^31))
      "shared-reader contexts lost either the earlier or the overwritten actual byte"

def run (entry : Invocation) : IO Unit := do
  domains
  overwrittenUnknownReturn entry
  partialAndCumulative entry
  branchCoverage
  loopCoverage entry
  uncertainEffects
  symbolicResidual entry
  residualDiagnostics
  contextualResidual entry
  unreachableResidualEdges
  controlContexts
  residualControlContexts entry
  wethInitialization

end Regression.MemoryLiveness
