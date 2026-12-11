import Regression.ByteContent
import Decompiler.Memory.ByteDefinitionsFacts
import Decompiler.Memory.ByteSchedule

namespace Regression.ByteWorklist

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Item where
  | op (code : UInt8)
  | push (value : Nat)
  | site (name : String) (code : UInt8)
  | label (name : String)
  | target (name : String)

private structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

private def pushBytes (n : Nat) : List UInt8 :=
  let width := max 1 (n.log2 / 8 + 1)
  UInt8.ofNat (0x5f+width) :: (List.range width).map fun i =>
    UInt8.ofNat (n / 256^(width-1-i))

private def assemble (items : List Item) : Fixture := Id.run do
  let mut sites : Std.HashMap String Nat := {}
  let mut pc := 0
  for item in items do
    match item with
    | .label name | .site name _ => sites := sites.insert name pc
    | _ => pure ()
    pc := pc + match item with
      | .push n => (pushBytes n).length
      | .target _ => 3
      | _ => 1
  let bytes := items.flatMap fun item => match item with
    | .push n => pushBytes n
    | .op code | .site _ code => [code]
    | .label _ => [0x5b]
    | .target name =>
        let n := sites.getD name 0
        [0x61,UInt8.ofNat (n/256),UInt8.ofNat n]
  return ⟨⟨bytes.toArray⟩,sites⟩

private def planned (fixture : Fixture) : Program × Option MemoryRangeFlow.Plan × FlowPlan :=
  let p := decompile fullTrace fixture.code
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  (p,ranges,MemoryBytes.analyze p.layout p.source p.sourceSSA ranges)

private def backwards (base padding : Nat) : Fixture := assemble <|
  [.target "producer",.op 0x56,
   .label "consumer",.push base,.site "load" 0x51,.op 0x50,
   .push 32,.push base,.site "return" 0xf3] ++
  List.replicate padding (.op 0) ++
  [.label "producer",.op 0x34,.push base,.site "store" 0x52,
   .target "consumer",.op 0x56]

private def branch (base : Nat) (which : Nat) : List Item :=
  [.label s!"arm{which}",.op 0x50,.push (0xa1+which),.push base,
   .site s!"store{which}" 0x52,.target "result",.op 0x56]

/-- The dispatcher is physically last, all three producers are in the middle,
    and their shared consumer is first. Permuting the arms changes scheduling
    and PC identities without changing the intended three-way value join. -/
private def threeArms (base padding : Nat) (order : List Nat) : Fixture := assemble <|
  [.target "dispatch",.op 0x56,
   .label "result",.push base,.site "load" 0x51,.op 0x50,
   .push 32,.push base,.site "return" 0xf3] ++
  List.replicate padding (.op 0) ++ order.flatMap (branch base) ++
  [.label "dispatch",.push 0,.op 0x35,.op 0x80,.op 0x15,.target "arm0",.op 0x57,
   .op 0x80,.push 1,.op 0x14,.target "arm1",.op 0x57,
   .target "arm2",.op 0x56]

/-- This loop updates memory and hashes the current word every iteration.
    Its decrementing induction and extra consumer intentionally do not match
    a bulk-copy summary. A local store-to-hash claim is valid each iteration;
    the same producer PC must not become a fixed snapshot for the later RETURN. -/
private def unsupportedCycle : Fixture := assemble [
  .op 0x36,
  .label "loop",.op 0x80,.op 0x15,.target "exit",.op 0x57,
  .push 0,.op 0x51,.push 1,.op 0x01,.push 0,.site "store" 0x52,
  .push 32,.push 0,.site "each" 0x20,.op 0x50,
  .push 1,.op 0x90,.op 0x03,.target "loop",.op 0x56,
  .label "exit",.push 32,.push 0,.site "return" 0xf3]

/-- This is a computation loop, not a byte-copy loop: each iteration stores
    its current counter. The input word is an actual immutable CALLVALUE
    sample. A disjoint loop region must not destroy its returned contents. -/
private def invariantRegion (destination : Option Nat) (byteWrite : Bool := false) : Fixture := assemble <|
  [.op 0x34,.push 128,.site "initial" 0x52,.op 0x36,
   .label "loop",.op 0x80,.op 0x15,.target "exit",.op 0x57,.op 0x80] ++
  (match destination with | some offset => [.push offset] | none => [.push 0,.op 0x35]) ++
  [.site "mutation" (if byteWrite then 0x53 else 0x52),
   .push 1,.op 0x90,.op 0x03,.target "loop",.op 0x56,
   .label "exit",.op 0x50,.push 32,.push 128,.site "return" 0xf3]

/-- The universal frame laws cover byte updates and binding changes. These
    checks cover the remaining production adapter: actual source components,
    cached range footprints, zero iterations and freshly sampled loop bodies. -/
private def invariantRegions (entry : Invocation) : IO Unit := do
  let f := invariantRegion (some 256)
  let (program,ranges,plan) := planned f
  check (ranges.isSome && plan.complete && plan.closed && plan.loops.isEmpty &&
    plan.consumers.contains (f.sites.getD "return" 0))
    "a non-copy loop discarded its write-disjoint input region"
  for count in [0,1,2,5] do
    for value in [0,73,UInt256.size-1] do
      let input := {entry with environment := {entry.environment with
        calldata := ⟨Array.replicate count 0⟩,weiValue := UInt256.ofNat value}}
      check ((← ByteContent.inspect program plan input) ≥ 1)
        "the loop invariant was not checked at the actual returned-byte consumer"
  let noFootprint := MemoryBytes.analyze program.layout program.source program.sourceSSA none
    (useRegions := false)
  check (!noFootprint.consumers.contains (f.sites.getD "return" 0))
    "a missing writer footprint was mistaken for a write-free component"
  -- The frame rule above still needs complete writer rows. The separate
  -- cell solver may now establish this exact equality by checking every
  -- actual MSTORE transfer and every incoming edge, without those rows.
  let unbounded := MemoryBytes.analyze program.layout program.source program.sourceSSA none
  let returned := f.sites.getD "return" 0
  check (unbounded.complete && unbounded.closed && unbounded.consumers.contains returned &&
    unbounded.cellInvariants.any (fun seed => seed.header == f.sites.getD "loop" 0 &&
      seed.cell.address == MemoryBytes.numeral 128 &&
      seed.cell.predicate == .equal (.ref (.word 0))))
    "missing-footprint recovery had no independently closed original-word cell invariant"
  for count in [0,1,2,5] do
    for value in [0,73,UInt256.size-1] do
      let input := {entry with environment := {entry.environment with
        calldata := ⟨Array.replicate count 0⟩,weiValue := UInt256.ofNat value}}
      let seen ← IO.mkRef false
      let _ ← ByteContent.inspect program unbounded input fun pc _ _ bytes => do
        if pc == returned then
          check (bytes == IR.be32 (UInt256.ofNat value))
            "closed original-word cell changed the independently expected return word"
          seen.set true
      check (← seen.get) "missing-footprint cell recovery escaped its real consumer checkpoint"
  for (destination,byteWrite) in [(some 128,false),(some 159,true),(none,false)] do
    let changed := invariantRegion destination byteWrite
    let (p,_,claims) := planned changed
    let returned := changed.sites.getD "return" 0
    let recovered := claims.consumers.contains returned
    -- An ordinary invariant still cannot reuse the original whole word.
    -- A live region phi may instead carry the actual final version; the
    -- concrete consumer is checked below on zero and multiple iterations.
    check (claims.complete && claims.closed &&
      (!recovered || !claims.regionPhis.isEmpty))
      "an overlapping component write reused a whole word without a live region phi"
    for count in [0,1,3] do
      let input := {entry with environment := {entry.environment with
        calldata := ⟨Array.replicate count 0⟩,weiValue := 73}}
      let observed ← IO.mkRef false
      let _ ← ByteContent.inspect p claims input fun pc _ _ _ =>
        if pc == returned then observed.set true else pure ()
      check ((← observed.get) == recovered)
        "a recovered loop exit escaped its actual-memory checkpoint comparison"

/-- Exhaust the complete-image allowance before forming two overlapping
    symbolic stores. The source guard, rather than a guessed allocator bound,
    proves the address addition cannot wrap. This exercises the real sparse
    frontend and its branch-fact adapter after the image fallback is gone. -/
private def contextualFragments (entry : Invocation) : IO Unit := do
  let prefill := (List.range 70).flatMap fun i =>
    [Item.push (i+1),.push (4096+32*i),.op 0x52]
  let f := assemble <| prefill ++ [
    .push 0,.op 0x35,
    .push 256,.op 0x81,.op 0x10,.op 0x15,.target "reject",.op 0x57,
    .push (0xdeadbeef * 256^28),.op 0x81,.site "selector" 0x52,
    .push 29,.op 0x81,.push 4,.op 0x01,.site "argument" 0x52,
    .push 36,.op 0x90,.site "result" 0xf3,
    .label "reject",.op 0]
  let (program,_,plan) := planned f
  check (plan.complete && plan.closed && plan.consumers.contains (f.sites.getD "result" 0))
    "guarded sparse p/p+4 stores lost their prefix or failed to concatenate"
  for pointer in [0,1,32,255,256] do
    let input := {entry with environment := {entry.environment with
      calldata := IR.be32 (UInt256.ofNat pointer)}}
    let seen ← ByteContent.inspect program plan input
    check (pointer ≥ 256 || seen > 0)
      "the contextual sparse consumer was not checked at source execution"
/-- Two symbolic word indices may coincide or differ. The RETURN needs the
    complete newest array version, and the final MLOAD selects the original
    index after both updates. None of these addresses is a constant offset
    known to the old sparse-heap splitter. -/
private def indexedRegion (base : Nat) : Fixture := assemble [
  .push 128,.push 0,.push base,.site "copy" 0x37,
  .op 0x34,.push 3,.op 0x16,
  .op 0x80,.push 32,.op 0x02,.push base,.op 0x01,
  .op 0x80,.push 128,.op 0x35,.op 0x90,.site "first" 0x52,
  .op 0x80,.site "same" 0x51,.op 0x50,.op 0x50,
  .op 0x34,.push 2,.op 0x1c,.push 3,.op 0x16,
  .op 0x80,.push 32,.op 0x02,.push base,.op 0x01,
  .op 0x80,.push 160,.op 0x35,.op 0x90,.site "second" 0x52,
  .op 0x80,.site "newest" 0x51,.op 0x50,.op 0x50,.op 0x50,
  .push 32,.op 0x02,.push base,.op 0x01,.site "selected" 0x51,.op 0x50,
  .push 128,.push base,.site "return" 0xf3]

/-- This branch establishes the actual relation i<n. Independent intervals
    still overlap, so merely checking a small maximum index would lose the
    symbolic array. The rejecting branch is kept as executable EVM behavior. -/
private def guardedIndexedRegion (base : Nat) : Fixture := assemble [
  .op 0x36,.push 32,.op 0x90,.op 0x04,.push 7,.op 0x16,
  .op 0x80,.push 32,.op 0x02,.push 0,.push base,.site "copy" 0x37,
  .op 0x34,.push 7,.op 0x16,.op 0x81,.op 0x81,.op 0x10,.op 0x15,
  .target "reject",.op 0x57,
  .push 32,.op 0x02,.push base,.op 0x01,
  .op 0x80,.push 0xa5,.op 0x90,.site "update" 0x52,
  .site "selected" 0x51,.op 0x50,
  .push 32,.op 0x02,.push base,.site "return" 0xf3,
  .label "reject",.op 0x50,.op 0x50,.push 0,.push 0,.op 0xf3]

private def localVersions : Value → Bool
  | .imageSlice (.imageWrite (.imageWrite (.saved _ _) _ false (.saved _ _)) _ false (.saved _ _)) _ _ => true
  | _ => false

/-- The indexed-region theorems establish all byte/update laws. These cases
    test the production adapter not covered by them: scalar wiring, path fact
    installation, snapshot availability, and real EVM consumer checkpoints. -/
private def indexedRegions (entry : Invocation) : IO Unit := do
  for base in [128,352] do
    let f := indexedRegion base
    let (program,_,plan) := planned f
    check (plan.complete && plan.closed &&
      (plan.consumers[f.sites.getD "return" 0]?).any localVersions &&
      ["same","newest","selected"].all (fun site => plan.loads.contains (f.sites.getD site 0)))
      s!"indexed writes did not retain a consumable local region version: {repr (plan.consumers[f.sites.getD "return" 0]?)}; loads={repr plan.loads.toList}"
    for indices in [0,1,4,5,6,11,15] do
      for length in [0,63,192] do
        let bytes : ByteArray := ⟨(Array.range length).map (fun i => UInt8.ofNat (i*17+5))⟩
        let input := {entry with environment := {entry.environment with
          calldata := bytes,weiValue := UInt256.ofNat indices}}
        check ((← ByteContent.inspect program plan input) == 4)
          "indexed reads/updates were not compared at their actual EVM consumers"
  let f := guardedIndexedRegion 160
  let (program,_,plan) := planned f
  let some returned := plan.consumers[f.sites.getD "return" 0]? |
    throw (IO.userError "the guarded symbolic array was not returned")
  check (plan.complete && plan.closed && returned.savedSites.contains (f.sites.getD "copy" 0) &&
    returned.savedSites.contains (f.sites.getD "update" 0) &&
    plan.loads.contains (f.sites.getD "selected" 0))
    "an exact i<n path relation did not reach the indexed region adapter"
  for count in [0,1,4,7] do
    for index in [0,3,7] do
      let bytes : ByteArray := ⟨(Array.range (32*count)).map (fun i => UInt8.ofNat (i*13+9))⟩
      let input := {entry with environment := {entry.environment with
        calldata := bytes,weiValue := UInt256.ofNat index}}
      let compared ← ByteContent.inspect program plan input
      check (compared == if index < count then 2 else 1)
        "an indexed path or its rejecting branch skipped concrete validation"

/-- The producer and consumer are different ordinary loop-body blocks. With
    `backwardsConsumer` the store-to-load edge goes to a smaller physical PC,
    while the real repeat edge goes forward to the header. A PC-order cut
    would lose the current iteration and miss the actual retirement boundary.
    The read before each new store must remain unknown after the feedback cut. -/
private def splitIteration (backwardsConsumer : Bool) : Fixture :=
  let start : List Item := [.op 0x36,.target "loop",.op 0x56]
  let header : List Item := [
    .label "loop",.push 0,.site "before" 0x51,.op 0x50,
    .op 0x80,.op 0x15,.target "exit",.op 0x57]
  let producer : List Item := [
    .label "producer",.op 0x80,.push 0,.site "store" 0x52,
    .target "consumer",.op 0x56]
  let consumer : List Item := [
    .label "consumer",.push 0,.site "load" 0x51,.op 0x50,
    .push 32,.push 0,.site "hash" 0x20,.op 0x50,
    .push 1,.op 0x90,.op 0x03,.target "loop",.op 0x56]
  let finish : List Item := [
    .label "exit",.op 0x50,.push 32,.push 0,.site "return" 0xf3]
  assemble (if backwardsConsumer then start ++ consumer ++ header ++ producer ++ finish
    else start ++ header ++ producer ++ consumer ++ finish)

/-- The graph certificate proves every cycle crosses a cut. This adapter
    regression exercises the remaining connection to real blocks and dynamic
    snapshots, including zero trips, changing per-iteration words and reversed
    physical layout. It also checks that retirement precedes a header read. -/
private def splitIterations (entry : Invocation) : IO Unit := do
  for backwards in [false,true] do
    let f := splitIteration backwards
    let (program,_,plan) := planned f
    let before := f.sites.getD "before" 0
    let loaded := f.sites.getD "load" 0
    let returned := f.sites.getD "return" 0
    check (plan.complete && plan.closed && plan.loops.isEmpty &&
      plan.loads.contains loaded &&
      plan.consumers.contains (f.sites.getD "hash" 0) &&
      !plan.loads.contains before &&
      !(plan.availableSamples.getD before []).contains before &&
      plan.consumers[returned]? == some (.word (.ref (.word before))) &&
      (plan.availableSamples.getD returned []).contains before &&
      (plan.availableReads.getD returned []).contains before)
      "ordinary loop cuts lost current observations or retained a previous dynamic snapshot"
    -- The exit now has a real MLOAD immediately before its branch. Its fresh
    -- observation can supply RETURN even for zero trips, without claiming the
    -- header's own read was recoverable from a previous loop iteration.
    for count in [0,1,2,5] do
      let input := {entry with environment := {entry.environment with
        calldata := ⟨Array.replicate count 0⟩}}
      let visits ← IO.mkRef 0
      let sawReturn ← IO.mkRef false
      let compared ← ByteContent.inspect program plan input fun pc _ _ bytes => do
        if pc == loaded then
          let visit ← visits.get
          check (bytes == IR.be32 (UInt256.ofNat (count-visit)))
            "cross-block load reused a different iteration's store"
          visits.set (visit+1)
        if pc == returned then
          check (bytes == IR.be32 (if count == 0 then 0 else 1))
            "the final observation did not sample the actual exit iteration"
          sawReturn.set true
      check (compared == 2*count+1 && (← visits.get) == count && (← sawReturn.get))
        "cross-block loop consumers did not observe this iteration's actual memory"

private def publicationClosed (program : Program) (plan : FlowPlan) : Bool :=
  ByteDefinitions.definitionsClosed program.source program.sourceSSA {
    consumers := plan.consumers.toList
    loads := plan.loads.toList
    captures := plan.captures.toList
    calls := plan.callResults.toList.map (fun (pc,result) =>
      (pc,result.outputOffset,result.outputCapacity))
    returnDataSizes := plan.returnDataSizes.toList }

/-- A source helper executes twice, with two different memory inputs. A
    context-local copy equation may be valid on each visit without admitting
    one public capture equation for that physical instruction. Publication
    must recover a common definition or fall back as a whole; it cannot leave
    the consumers referring to a capture that disappeared during merging. -/
private def sharedCopyPublication (entry : Invocation) : IO Unit := do
  let f := assemble [
    .push 0,.op 0x35,.push 64,.op 0x52,
    .target "first",.push 32,.push 64,.push 96,.target "helper",.op 0x56,
    .label "first",.push 32,.push 96,.site "log" 0xa0,
    .push 32,.op 0x35,.push 64,.op 0x52,
    .target "last",.push 32,.push 64,.push 96,.target "helper",.op 0x56,
    .label "last",.push 32,.push 96,.site "return" 0xf3,
    .label "helper",.site "copy" 0x5e,.op 0x56]
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  for contextual in [false,true] do
    let plan := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
      (useContexts := contextual)
    check (ranges.isSome && plan.complete && plan.closed && publicationClosed program plan)
      "physical publication left a shared MCOPY consumer with an undefined capture"
    for (first,last) in [(7,9),(123,0)] do
      let input := {entry with environment := {entry.environment with
        calldata := IR.be32 first ++ IR.be32 last}}
      let _ ← ByteContent.inspect program plan input
      check ((← Regression.MemorySSA.execute program input).world.hReturn == IR.be32 last)
        "the second shared-copy invocation reused its predecessor's dynamic bytes"

/-- The same RETURNDATACOPY helper runs before any CALL and again after a
    completed CALL. Its first live buffer is empty. A global size alias must
    not inherit only the second context's call site, and the capture must
    denote the buffer sampled at each actual copy checkpoint. -/
private def sharedReturnBufferPublication (entry : Invocation) : IO Unit := do
  let f := assemble [
    .target "first",.target "helper",.op 0x56,
    .label "first",.push 0,.push 0,.push 0,.push 0,.push 0x4321,.push 65535,
    .site "call" 0xfa,.op 0x50,.target "last",.target "helper",.op 0x56,
    .label "last",.op 0x00,
    .label "helper",.site "size" 0x3d,.op 0x80,.push 0,.push 96,
    .site "copy" 0x3e,.push 96,.site "log" 0xa0,.op 0x56]
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  for contextual in [false,true] do
    let plan := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
      (useContexts := contextual)
    check (ranges.isSome && plan.complete && plan.closed &&
      !plan.returnDataSizes.contains (f.sites.getD "size" 0) &&
      publicationClosed program plan)
      "a shared return-buffer helper published only one of its no-CALL/CALL contexts"
    for length in [0,32] do
      let child := assemble [.push 42,.push 0,.op 0x52,.push length,.push 0,.op 0xf3]
      let input := {entry with
        gas := 500000
        accounts := entry.accounts.set 0x4321 {Account.empty with code := child.code}}
      let _ ← ByteContent.inspect program plan input

private def schedules : IO Unit := do
  let some dag := Schedule.build #[[2],[],[1]] | throw (IO.userError "DAG construction failed")
  check (Schedule.cyclic dag == some #[false,false,false])
    "a backwards address edge was mistaken for a cycle"
  let some graph := Schedule.build #[[2],[],[3],[2,1]] | throw (IO.userError "cycle construction failed")
  check (Schedule.cyclic graph == some #[false,false,true,true])
    "the solver failed to isolate a cyclic component from its acyclic exit"

def run (entry : Invocation) : IO Unit := do
  schedules
  invariantRegions entry
  contextualFragments entry
  indexedRegions entry
  splitIterations entry
  sharedCopyPublication entry
  sharedReturnBufferPublication entry
  for (base,padding) in [(0,0),(96,3),(352,9)] do
    let f := backwards base padding
    let (p,ranges,plan) := planned f
    check (plan.complete && plan.closed && plan.loads.contains (f.sites.getD "load" 0) &&
      plan.consumers.contains (f.sites.getD "return" 0))
      "ordinary backwards CFG propagation did not reach its byte consumers"
    for value in [0,1,0x1234,UInt256.size-1] do
      let input := {entry with environment := {entry.environment with weiValue := UInt256.ofNat value}}
      check ((← ByteContent.inspect p plan input) ≥ 2)
        "backwards dependency claims were not compared with actual EVM memory"
    for budget in [0,1,32,64] do
      let refused := MemoryBytes.analyze p.layout p.source p.sourceSSA ranges budget
      if !refused.complete then
        check (!refused.closed && refused.loads.isEmpty && refused.consumers.isEmpty &&
          refused.captures.isEmpty && refused.loops.isEmpty)
          "budget exhaustion published an intermediate byte-content claim"
  for order in [[0,1,2],[2,0,1],[1,2,0]] do
    for base in [0,160] do
      let f := threeArms base 4 order
      let (p,_,plan) := planned f
      check (plan.complete && plan.closed && plan.loads.contains (f.sites.getD "load" 0) &&
        plan.consumers.contains (f.sites.getD "return" 0))
        "reordered three-way merge lost a reachable arm or its lazy byte value"
      for selector in [0,1,2,UInt256.size-1] do
        let input := {entry with environment := {entry.environment with
          calldata := IR.be32 (UInt256.ofNat selector)}}
        check ((← ByteContent.inspect p plan input) ≥ 2)
          "multiway byte choice failed actual branch-dependent memory comparison"
  let f := unsupportedCycle
  let (p,_,plan) := planned f
  check (plan.complete && plan.closed && plan.loops.isEmpty &&
    plan.consumers.contains (f.sites.getD "each" 0) &&
    !plan.consumers.contains (f.sites.getD "return" 0))
    "an unsupported cycle reused an iteration snapshot outside its proven lifetime"
  for count in [0,1,2,5] do
    let input := {entry with environment := {entry.environment with
      calldata := ⟨Array.replicate count 0⟩}}
    check ((← ByteContent.inspect p plan input) == count)
      "local byte captures were stale or absent during repeated dynamic execution"

end Regression.ByteWorklist
