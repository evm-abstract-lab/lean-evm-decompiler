import Regression.MemorySSA
import Decompiler.Memory.ByteFlow
import Decompiler.Memory.ByteFacts

namespace Regression.ByteContent

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Item where
  | op (code : UInt8)
  | push (value : Nat)
  | site (name : String) (code : UInt8)
  | label (name : String)
  | target (name : String)

private def push (n : Nat) : List UInt8 :=
  let width := max 1 (n.log2 / 8 + 1)
  UInt8.ofNat (0x5f+width) :: (List.range width).map (fun i => UInt8.ofNat (n / 256^(width-1-i)))

private structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

private def assemble (items : List Item) : Fixture := Id.run do
  let mut sites : Std.HashMap String Nat := {}
  let mut pc := 0
  for item in items do
    match item with
    | .site name _ | .label name => sites := sites.insert name pc
    | _ => pure ()
    pc := pc + match item with | .push n => (push n).length | .target _ => 3 | _ => 1
  let bytes := items.flatMap fun item => match item with
    | .op code | .site _ code => [code]
    | .push n => push n
    | .label _ => [0x5b]
    | .target name => let n := sites.getD name 0; [0x61,UInt8.ofNat (n/256),UInt8.ofNat n]
  return ⟨⟨bytes.toArray⟩,sites⟩

private def planned (fixture : Fixture) : Program × FlowPlan :=
  let p := decompile fullTrace fixture.code
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  (p,MemoryBytes.analyze p.layout p.source p.sourceSSA ranges)

private def defined (env : MemoryBytes.Environment) (saved : Std.HashMap Nat ByteArray)
    (returns : List Nat) (regions : Std.HashMap RegionRef ByteArray) :
    MemoryBytes.Value → Bool
  | .saved pc _ => saved.contains pc
  | .region reference _ => regions.contains reference
  | .returnedPrefix pc _ => returns.contains pc
  | .concat a b => defined env saved returns regions a && defined env saved returns regions b
  | .slice a _ _ => defined env saved returns regions a
  | .imageWrite previous _ _ value => defined env saved returns regions previous && defined env saved returns regions value
  | .imageSlice previous _ _ => defined env saved returns regions previous
  | .select c a b => match c.eval env.words with
    | none => false
    | some w => if w.toNat == 0 then defined env saved returns regions b else defined env saved returns regions a
  | _ => true

/-- Compare every claimed value with the real memory at the consuming EVM
    checkpoint. Keep source/capture versions separate, including across child
    calls; this detects an accidentally re-sampled returndata or SLOAD value. -/
def inspect (p : Program) (plan : FlowPlan) (input : Invocation)
    (checkValue : Nat → Value → Environment → ByteArray → IO Unit := fun _ _ _ _ => pure ()) : IO Nat := do
  let words ← IO.mkRef ({} : Std.HashMap SSA.Ref UInt256)
  let saved ← IO.mkRef ({} : Std.HashMap Nat ByteArray)
  let sources ← IO.mkRef ([] : List ((Source × Nat) × ByteArray))
  let storages ← IO.mkRef ([] : List (Nat × (UInt256 → UInt256)))
  let previous ← IO.mkRef (none : Option SSA.Ref)
  let pendingCall ← IO.mkRef (none : Option Nat)
  let returns ← IO.mkRef ([] : List Nat)
  let regions ← IO.mkRef ({} : Std.HashMap RegionRef ByteArray)
  let previousPC ← IO.mkRef (none : Option Nat)
  let count ← IO.mkRef 0
  let rows := Std.HashMap.ofList (p.sourceSSA.toList.map fun row => (row.pc,row))
  let image := Graph.index p.source (p.sourceSSA.map (·.instruction)).toList
  let _ ← Regression.MemorySSA.execute p input 4096 fun activation => do
    if !activation.shell.running || !activation.callers.isEmpty then return
    let state := activation.observe
    -- Child checkpoints are skipped. The first running caller checkpoint
    -- therefore observes either real resumption or an immediate failed call;
    -- input captures at the call itself still use the old pre-call state.
    if let some site ← pendingCall.get then
      sources.modify (((.returndata,site),state.returnData) :: ·)
      returns.modify (site :: ·)
    pendingCall.set none
    if let some ref ← previous.get then
      if let some value := state.stack.head? then words.modify (·.insert ref value)
    previous.set none
    let pc := state.pc.toNat
    let predecessor ← previousPC.get
    previousPC.set (some pc)
    -- Finish the predecessor first, including a CALL's actual resumption or
    -- immediate failure. Freeze its environment before rebinding any header
    -- scalar parameter; a last-in-block CALL/producer cannot be sampled early.
    let table ← words.get
    let captures ← saved.get
    let snapshots ← sources.get
    let storageSnapshots ← storages.get
    let returnedSites ← returns.get
    let regionTable ← regions.get
    let before : MemoryBytes.Environment := {
      words := fun ref => table.getD ref 0
      sources := fun kind site => (snapshots.lookup (kind,site)).getD .empty
      saved := fun site => captures.getD site .empty
      storage := fun site key => ((storageSnapshots.lookup site).getD (fun _ => 0)) key
      regionVersions := fun reference => regionTable.getD reference .empty }
    if image.blockIndex.contains pc then
      for (value,depth) in state.stack.zipIdx do words.modify (·.insert (.entry pc depth) value)
    let afterWords ← words.get
    let mut env := {before with words := fun ref => afterWords.getD ref 0}
    let phis := plan.regionPhis.filter (·.slot.reference.header == pc)
    if !phis.isEmpty then
      let some source := predecessor | throw (IO.userError s!"region header {pc} has no actual predecessor")
      let mut incoming : List ByteRegionPhi.Incoming := []
      for phi in phis do
        let selected := phi.incoming.filter (·.source == source)
        let [edge] := selected | throw (IO.userError s!"region header {pc} has no unique edge from {source}")
        check (defined before captures returnedSites regionTable edge.value)
          s!"region header {pc} reads an undefined predecessor version"
        let some address := phi.slot.start.eval env.words |
          throw (IO.userError s!"region header {pc} has an unevaluated address")
        let some width := phi.slot.size.eval env.words |
          throw (IO.userError s!"region header {pc} has an unevaluated width")
        check (width.toNat ≤ 1024) "regression unexpectedly materialized an unbounded region"
        -- Coordinates come from the actual successor stack. The incoming
        -- byte expression still reads only `before`; comparing the installed
        -- bytes with physical memory independently checks the claimed window.
        incoming := incoming ++ [{
          target := phi.slot
          source := ⟨.lit address,.lit width,edge.value⟩}]
      let some transferred := ByteRegionPhi.transfer before env incoming |
        throw (IO.userError s!"simultaneous region binding failed at {pc}")
      for phi in phis do
        let some address := phi.slot.start.eval transferred.words | throw (IO.userError "missing region address")
        let some width := phi.slot.size.eval transferred.words | throw (IO.userError "missing region width")
        let bytes := transferred.regionVersions phi.slot.reference
        check (bytes.size == width.toNat && bytes == MachineState.readPadded state.memory address.toNat width.toNat)
          s!"region tuple disagrees with actual EVM memory at {pc}"
        regions.modify (·.insert phi.slot.reference bytes)
      env := transferred
    -- Cell assertions are independent of the region tuple. Check every
    -- accepted invariant at every real header visit, even when no published
    -- load happens to consume it on this particular concrete path.
    for seed in plan.cellInvariants.filter (·.header == pc) do
      check (seed.cell.test env state.memory)
        s!"loop cell invariant disagrees with actual EVM memory at {pc}: {repr seed.cell}"
    let regionTable ← regions.get
    let some row := rows[pc]? | return
    previous.set row.output
    if plan.callResults.contains pc then pendingCall.set (some pc)
    if let some value := plan.captures[pc]? then
      let source := fun kind => match kind with
        | Source.calldata => state.executionEnv.calldata
        | .code => p.source
        | .returndata => state.returnData
        | .externalCode => (state.accountMap (AccountAddress.ofUInt256 (state.stack.head?.getD 0))).code
      let snapshot := (state.accountMap state.executionEnv.address).storage
      let capturedEnv := {env with
        sources := fun kind site => if site == pc then source kind else env.sources kind site
        storage := fun site key => if site == pc then snapshot key else env.storage site key}
      check (defined capturedEnv captures returnedSites regionTable value) s!"undefined byte snapshot at capture {pc}"
      let some seq := value.eval capturedEnv | throw (IO.userError s!"byte capture did not evaluate at {pc}")
      check (seq.size ≤ 1024) "regression unexpectedly materialized an unbounded value"
      saved.modify (·.insert pc seq.toBytes)
      for kind in [Source.calldata,.code,.returndata,.externalCode] do
        sources.modify (((kind,pc),source kind) :: ·)
      storages.modify ((pc,snapshot) :: ·)
    for (value,index,size) in ((plan.consumers[pc]?).toList.map fun value =>
        let index := (consumerIndex row.instruction.opcode).getD 0
        (value,index,(state.stack[index+1]?.getD 0).toNat)) ++
        ((plan.loads[pc]?).toList.map fun value => (value,0,32)) do
      check (defined env captures returnedSites regionTable value) s!"consumer used an undefined byte snapshot at {pc}"
      let some seq := value.eval env | throw (IO.userError s!"byte operand did not evaluate at {pc}")
      let address := (state.stack[index]?.getD 0).toNat
      check (seq.size == size && seq.size ≤ 1024) s!"byte operand has wrong length at {pc}"
      let expected := if row.instruction.opcode == 0x54 then
          IR.be32 ((state.accountMap state.executionEnv.address).storage (UInt256.ofNat address))
        else MachineState.readPadded state.memory address size
      check (seq.toBytes == expected)
        s!"byte content disagrees with actual EVM memory at {pc}"
      checkValue pc value env expected
      count.modify (·+1)
  return ← count.get

private def payload (n : Nat) : ByteArray :=
  ⟨((List.range n).map fun i => UInt8.ofNat (17*i+3)).toArray⟩

private def dynamic (producer consumer : UInt8) (destination padding : Nat) : Fixture := assemble <|
  (List.replicate padding [Item.push 0,.op 0x50]).flatten ++
  [.op 0x36,.op 0x80,.push 0,.push destination,.site "copy" producer,
   .push destination,.site "consumer" consumer,.op 0x00]

private def dynamicFamilies (entry : Invocation) : IO Unit := do
  for producer in [0x37,0x39] do
    for consumer in [0x20,0xf3,0xfd,0xa0] do
      for (destination,padding) in [(0,0),(96,3),(544,7)] do
        let f := dynamic producer consumer destination padding
        let (p,plan) := planned f
        check (plan.consumers.contains (f.sites.getD "consumer" 0)) "dynamic byte consumer was not recovered"
        check (plan.captures.contains (f.sites.getD "copy" 0)) "dynamic source was not captured"
        let text := render p
        check (text.contains "bytes" && !text.contains "memory[" &&
          !text.contains "calldatacopy(" && !text.contains "codecopy(")
          "resolved dynamic data retained its physical memory materialization"
        for n in [0,1,4,31,32,33,65] do
          let input := {entry with environment := {entry.environment with calldata := payload n}}
          check ((← inspect p plan input) > 0) "dynamic byte consumer was never exercised"

private def partialAndSnapshotCopies (entry : Invocation) : IO Unit := do
  let partial_ := assemble [
    .push 64,.push 0,.push 128,.op 0x37,
    .push 0xaa,.push 143,.op 0x53,
    .push 64,.push 128,.site "consumer" 0xf3]
  let (p,plan) := planned partial_
  check (plan.consumers.contains (partial_.sites.getD "consumer" 0)) "partial overwrite lost exact byte coverage"
  for n in [0,17,64,96] do
    let _ ← inspect p plan {entry with environment := {entry.environment with calldata := payload n}}
  for (src,dst,size) in [(128,144,64),(144,128,64),(128,128,96)] do
    let f := assemble [
      .push 96,.push 0,.push 128,.op 0x37,
      .push size,.push src,.push dst,.site "copy" 0x5e,
      .push size,.push dst,.site "consumer" 0xf3]
    let (p,plan) := planned f
    check (plan.consumers.contains (f.sites.getD "consumer" 0) && plan.captures.contains (f.sites.getD "copy" 0))
      "overlapping MCOPY did not use the pre-write source snapshot"
    let _ ← inspect p plan {entry with environment := {entry.environment with calldata := payload 96}}

private def invoke (target : Nat) : List Item :=
  [.push 0,.push 0,.push 0,.push 0,.push 0,.push target,.push 65535,.op 0xf1,.op 0x50]

private def returndataVersion (entry : Invocation) : IO Unit := do
  let f := assemble <| invoke 0x4321 ++ [
    .op 0x36,.op 0x80,.push 0,.push 128,.site "copy" 0x3e] ++ invoke 0x4322 ++
    [.push 128,.site "consumer" 0xf3]
  let (p,plan) := planned f
  check (plan.consumers.contains (f.sites.getD "consumer" 0)) "old returndata content was lost across a disjoint CALL"
  let first := {Account.empty with code := Hex.hexToBytes "602a5f52600760205260605ff3"}
  let second := {Account.empty with code := Hex.hexToBytes "60ff5f5260205ff3"}
  for n in [1,31,32,33,65] do
    let input := {entry with
      gas := 500000
      accounts := (entry.accounts.set 0x4321 first).set 0x4322 second
      environment := {entry.environment with calldata := payload n}}
    let _ ← inspect p plan input
  let text := render p
  let some (.source .returndata site _ _) := plan.captures[f.sites.getD "copy" 0]? |
    throw (IO.userError "returndata copy lost its source snapshot identity")
  let beforeSecond := (text.splitOn "target=0x4322").head?.getD ""
  check (site == f.sites.getD "copy" 0 &&
    (text.splitOn "return_data_slice(").length == 2 &&
    beforeSecond.contains " = return_data_slice(")
    "old returndata or its original bounds check was resampled after a later call"

/-- Two different completed calls enter one copy helper with different
    source offsets. The public definition must use this copy's own snapshot
    and actual SSA arguments, while internal path facts may retain either
    call source. Concrete runs check both selected buffers at the real read. -/
private def sharedReturndataCopy (entry : Invocation) : IO Unit := do
  let f := assemble <| [.op 0x34,.target "other",.op 0x57] ++ invoke 0x4321 ++
    [.push 32,.push 0,.push 128,.target "helper",.op 0x56,.label "other"] ++
    invoke 0x4322 ++ [.push 32,.push 32,.push 128,.label "helper",
      .site "copy" 0x3e,.push 32,.push 128,.site "consumer" 0xf3]
  let (p,plan) := planned f
  let copy := f.sites.getD "copy" 0
  let some row := p.sourceSSA.find? (·.pc == copy)
    | throw (IO.userError "shared copy fixture lost its source SSA row")
  let expected := Value.source .returndata copy
    (.ref (row.inputs[1]?.getD (.entry copy 1))) (.ref (row.inputs[2]?.getD (.entry copy 2)))
  check (plan.closed && plan.captures[copy]? == some expected &&
    plan.consumers.contains (f.sites.getD "consumer" 0))
    "a shared return-data helper published one caller's source or a path-dependent capture"
  let first := {Account.empty with code := Hex.hexToBytes "6111115f5261222260205260405ff3"}
  let second := {Account.empty with code := Hex.hexToBytes "6133335f5261444460205260405ff3"}
  for (branch,word) in [(0,0x1111),(1,0x4444)] do
    let input := {entry with
      gas := 500000
      accounts := (entry.accounts.set 0x4321 first).set 0x4322 second
      environment := {entry.environment with weiValue := branch}}
    check ((← inspect p plan input) > 0)
      "shared copy bytes were not checked against their actual helper occurrence"
    check ((← Regression.MemorySSA.execute p input).world.hReturn == IR.be32 word)
      "shared RETURNDATACOPY mixed two callers' buffers or source offsets"
  for text in [render p,renderSourceOrder p] do
    check ((text.splitOn "return_data_slice(").length == 2)
      "a shared copy's checkpoint snapshot was duplicated into its caller branches"

private def returndataBounds (entry : Invocation) : IO Unit := do
  -- A dead copy still checks the source range, including zero length with
  -- an offset outside the buffer. Padded memory/source reads differ here.
  for (offset,size,invalid) in [(0,0,false),(1,0,true),(0,1,true)] do
    let f := assemble [.push size,.push offset,.push 128,.op 0x3e,.op 0x00]
    let (p,_) := planned f
    let text := render p
    check (text.contains s!"check_return_data_range({offset}, {size})")
      "eliminating an unused returndata copy hid its bounds check"
    let final ← Regression.MemorySSA.execute p entry
    check (final.halt == (if invalid then .Exception .InvalidMemoryAccess else .Success))
      "returndata source bounds no longer match fixed EVM execution"
    let env : MemoryBytes.Environment := {
      words := fun _ => 0, sources := fun _ _ => .empty
      saved := fun _ => .empty, storage := fun _ _ => 0}
    let value := MemoryBytes.Value.source .returndata 0 (numeral offset) (numeral size)
    check ((value.eval env).isNone == invalid) "returndata byte value invented out-of-bounds zero padding"
  -- A completed call does not relax the same zero-size bound at the copy
  -- checkpoint. Its internal frozen call source and public copy source must
  -- both preserve this actual exceptional continuation.
  let f := assemble <| invoke 0x4321 ++ [.push 0,.push 65,.push 128,.op 0x3e,.op 0x00]
  let p := decompile fullTrace f.code
  let child := {Account.empty with code := Hex.hexToBytes "60405ff3"}
  check ((render p).contains "check_return_data_range(")
    "a zero-size post-call copy lost its source bounds check"
  let final ← Regression.MemorySSA.execute p {entry with
    gas := 500000,accounts := entry.accounts.set 0x4321 child}
  check (final.halt == .Exception .InvalidMemoryAccess)
    "a zero-size copy after CALL accepted an offset beyond its return buffer"

private def callInputs (entry : Invocation) : IO Unit := do
  for op in [0xf1,0xf2,0xf4,0xfa] do
    let f := assemble <| [
      .push 0,.push 0,.op 0x36,.op 0x80,.push 0,.push 128,.op 0x37,.push 128] ++
      (if op == 0xf1 || op == 0xf2 then [.push 0] else []) ++
      [.push 0x4321,.push 65535,.site "consumer" op,.op 0x00]
    let (p,plan) := planned f
    check (plan.consumers.contains (f.sites.getD "consumer" 0)) "CALL family bypassed generic byte resolution"
    let child := {Account.empty with code := Hex.hexToBytes "00"}
    for n in [1,31,65] do
      let input := {entry with
        gas := 500000
        accounts := entry.accounts.set 0x4321 child
        environment := {entry.environment with calldata := payload n}}
      let _ ← inspect p plan input
    let text := render p
    check (text.contains "input_data=bytes" && !text.contains "output_offset=" &&
      !text.contains "output_size=")
      "CALL input or its zero-capacity output kept an unnecessary memory window"

private def returnedCode (size : Nat) (halt : UInt8) : ByteArray :=
  (assemble [.push 0x123456,.push 0,.op 0x52,
    .push 0xabcdef,.push 32,.op 0x52,.push 0x56789a,.push 64,.op 0x52,
    .push size,.push 0,.op halt]).code

/-- Semantic prefix algebra is proved in ByteImageFacts/ByteCallFacts. These
    integration cases exercise the source checkpoint adapter: CALL inputs
    precede overlapping writes, results are captured after child resumption,
    and all four opcodes preserve the short-result old tail in real execution. -/
private def callResults (entry : Invocation) : IO Unit := do
  for op in [0xf1,0xf2,0xf4,0xfa] do
    let f := assemble <| [
      .push 96,.push 0,.push 128,.op 0x37,
      .push 65,.push 128,.push 96,.push 128] ++
      (if op == 0xf1 || op == 0xf2 then [.push 0] else []) ++
      [.push 0x4321,.push 65535,.site "call" op,.op 0x50,
        .push 96,.push 128,.site "consumer" 0xf3]
    let (p,plan) := planned f
    let site := f.sites.getD "call" 0
    check (plan.callResults.contains site && plan.consumers.contains site &&
      plan.consumers.contains (f.sites.getD "consumer" 0))
      "call results failed to preserve overlapping input/output byte contents"
    let text := render p
    check (text.contains s!", returndata{site}) = evm." && text.contains "input_data=" &&
      !text.contains "output_offset=" && !text.contains "output_size=")
      "completed call lost its full return buffer or retained a lifted output window"
    for halt in [0xf3,0xfd] do
      for size in [0,1,32,64,96] do
        let child := {Account.empty with code := returnedCode size halt}
        let input := {entry with
          gas := 500000
          accounts := entry.accounts.set 0x4321 child
          environment := {entry.environment with calldata := payload 96}}
        let _ ← inspect p plan input
    let exceptional := {Account.empty with code := Hex.hexToBytes "fe"}
    let _ ← inspect p plan {entry with
      gas := 500000
      accounts := entry.accounts.set 0x4321 exceptional
      environment := {entry.environment with calldata := payload 96}}
  -- Insufficient balance completes CALL immediately with empty returndata;
  -- the apparent output capacity must not replace any old bytes.
  let failed := assemble [.push 0x42,.push 128,.op 0x52,
    .push 32,.push 128,.push 0,.push 0,.push 1,.push 0x4321,.push 65535,
    .site "call" 0xf1,.op 0x50,.push 32,.push 128,.site "consumer" 0xf3]
  let (p,plan) := planned failed
  let _ ← inspect p plan {entry with
    gas := 500000
    accounts := (entry.accounts.set entry.environment.address Account.empty).set 0x4321
      {Account.empty with code := returnedCode 32 0xf3}}
  pure ()

/-- Native reading integration separates the input read from the output
    write. Exhaust the complete-image budget and use an unknown input length
    so that the call must keep a raw input window. Its aliased output is dead
    until a real unresolved reader consumes it. Physical trace comparison
    additionally checks empty/short/full child results and the old tail. -/
private def callOutputVisibility (entry : Invocation) : IO Unit := do
  let warmup := (List.range 70).flatMap fun value =>
    [Item.push value,.push 128,.op 0x52]
  for op in [0xf1,0xf2,0xf4,0xfa] do
    for capacity in [0,32] do
      for observed in [false,true] do
        -- Dead output-only scalar samples must disappear with their fields.
        -- At execution these dynamic coordinates still alias the input.
        let output := if capacity != 0 && !observed then
            [Item.push 64,.op 0x35,.push 32,.op 0x35]
          else [.push capacity,.push 128]
        let f := assemble <| warmup ++
          output ++ [.push 0,.op 0x35,.push 128] ++
          (if op == 0xf1 || op == 0xf2 then [.push 0] else []) ++
          [.push 0x4321,.push 65535,.site "call" op,.op 0x50] ++
          (if observed then [.push 128,.site "reader" 0x51,.push 1,.op 0x55] else []) ++
          [.op 0x00]
        let p := decompile fullTrace f.code
        let prepared := prepareReading p (profile := .unrestricted)
        let some (plan,_) := prepared.display
          | throw (IO.userError "call-output visibility lost its actual reading plan")
        let site := f.sites.getD "call" 0
        let physical := observed && capacity != 0
        check (plan.residual.analyzed && plan.residual.complete &&
          plan.memory.contains site && !plan.content.consumers.contains site &&
          plan.residual.writers.contains site == physical &&
          plan.callOutputVisible site == physical)
          "call-output liveness confused a raw input read with an observed output write"
        for text in [prepared.render,prepared.renderSourceOrder] do
          check (text.contains s!", returndata{site}) = evm." &&
            text.contains "input_data=memory[0x80, length=" &&
            text.contains "output_offset=0x80" == physical &&
            text.contains "output_size=0x20" == physical &&
            text.contains "mload(" == physical &&
            !text.contains "calldataload(0x20)" && !text.contains "calldataload(0x40)")
            "tuple-call rendering or scalar dependencies disagreed with residual output liveness"
        -- A deliberately exhausted residual solver must retain the capacity
        -- even when the eventual complete analysis could drop it. Reuse its
        -- actual fallback plan in the public region renderer.
        if op == 0xfa && capacity == 32 && !observed then
          let source := prepared.program
          let mode := source.memoryMode.forBody source.executable
          let limited := MemoryPresentation.build source.source source.sourceSSA mode
            source.memoryRanges plan.buffers plan.content (some 0)
          let flow := limited.flow source.source source.sourceSSA mode source.valueFlow
          let text := renderRegion source.layout source.sourceSSA mode source.valueFlow
            source.memoryRanges (some (limited,flow)) .unrestricted
          check (limited.residual.budgetFallback && limited.callOutputVisible site &&
            text.contains "output_offset=" && text.contains "output_size=" &&
            text.contains "calldataload(0x20)" && text.contains "calldataload(0x40)")
            "an unfinished residual analysis silently removed a possible call-output write"
        for size in [0,1,32] do
          -- The child derives its tail from the pre-call input. A one-byte
          -- return leaves the caller's old 69 untouched; a full return writes
          -- 70. Both replace the first byte with 127 when capacity is nonzero.
          let child := {Account.empty with code := (assemble [
            .push 0,.op 0x35,.push 1,.op 0x01,.push 0,.op 0x52,
            .push 127,.push 0,.op 0x53,.push size,.push 0,.op 0xf3]).code}
          let input := {entry with
            gas := 500000
            accounts := entry.accounts.set 0x4321 child
            environment := {entry.environment with
              calldata := IR.be32 32 ++ IR.be32 128 ++ IR.be32 (UInt256.ofNat capacity)}}
          let result ← Regression.MemorySSA.execute p input 4096
          if observed then
            let expected := if capacity == 0 || size == 0 then 69 else
              UInt256.ofNat (127*256^31 + if size < 32 then 69 else 70)
            check ((result.world.accountMap entry.environment.address).storage 1 == expected)
              "call-output visibility changed aliased input sampling or a short-return old tail"

/-- Deliberately exceed the complete-image budget before the call. Coverage
    must come from the sparse call region and its real size guard, including
    a non-word query. Intervening writes and newer return-buffer epochs test
    invalidation rather than the already-proved byte arithmetic. -/
private def guardedCallResults (entry : Invocation) : IO Unit := do
  let warmup := (List.range 70).flatMap fun value =>
    [Item.push value,.push 128,.op 0x52]
  let invokeWithOutput := [Item.push 96,.push 128,.push 0,.push 0,
    .push 0x4321,.push 65535,.site "call" 0xfa,.op 0x50]
  let query := [Item.push 32,.op 0x3d,.op 0x10,.target "short",.op 0x57,
    .push 25,.push 135,.site "consumer" 0xf3,.label "short",.op 0x00]
  for (write,recovered) in [([],true),([Item.push 0xff,.push 512,.op 0x53],true),
      ([Item.push 0xff,.push 136,.op 0x53],false),
      ([Item.push 0xff,.push 0,.op 0x35,.op 0x53],false)] do
    let f := assemble (warmup ++ invokeWithOutput ++ write ++ query)
    let (p,plan) := planned f
    let consumer := f.sites.getD "consumer" 0
    check (plan.consumers.contains consumer == recovered)
      "guarded call-prefix recovery ignored capacity, aliasing or the incomplete old image"
    if recovered then
      for size in [0,31,32,64] do
        let child := {Account.empty with code := returnedCode size 0xf3}
        let observed ← IO.mkRef false
        let _ ← inspect p plan {entry with
          gas := 500000
          accounts := entry.accounts.set 0x4321 child} fun pc _ _ _ =>
            if pc == consumer then observed.set true else pure ()
        check ((← observed.get) == (size ≥ 32)) "guarded call query escaped its actual return-length condition"
  let newer := invoke 0x4322
  let f := assemble (warmup ++ invokeWithOutput ++ newer ++ query)
  let (_,plan) := planned f
  check (!plan.consumers.contains (f.sites.getD "consumer" 0))
    "a newer call's length guard certified an older output window"

private def guardedJoin (entry : Invocation) : IO Unit := do
  let f := assemble [
    .op 0x36,.op 0x34,.target "code",.op 0x57,
    .op 0x80,.push 0,.push 128,.site "inputCopy" 0x37,.target "join",.op 0x56,
    .label "code",.op 0x80,.push 0,.push 128,.site "codeCopy" 0x39,
    .label "join",.push 128,.site "consumer" 0xf3]
  let (p,plan) := planned f
  let some value := plan.consumers[f.sites.getD "consumer" 0]? |
    throw (IO.userError "complementary branch contents did not join")
  check (value matches .select ..) "branch contents became an unconditional choice"
  for n in [0,1,31,65] do
    for condition in [0,1,7] do
      let _ ← inspect p plan {entry with environment :=
        {entry.environment with calldata := payload n,weiValue := condition}}
  let text := render p
  check (text.contains " ? " && !text.contains "memory[") "conditional byte value was not projected"
  let extra := assemble [
    .op 0x36,.push 0,.op 0x35,.target "join",.op 0x57,
    .op 0x34,.target "code",.op 0x57,
    .op 0x80,.push 0,.push 128,.op 0x37,.target "join",.op 0x56,
    .label "code",.op 0x80,.push 0,.push 128,.op 0x39,
    .label "join",.push 128,.site "consumer" 0xf3]
  let (p,plan) := planned extra
  check (plan.consumers.contains (extra.sites.getD "consumer" 0))
    "three incoming paths did not retain their exact conditional contents"
  for skip in [0,1] do
    for condition in [0,7] do
      let _ ← inspect p plan {entry with environment := {entry.environment with
        calldata := IR.be32 skip ++ payload 33,weiValue := condition}}

private def dynamicHeader (entry : Invocation) : IO Unit := do
  -- Two fixed fields followed by a bounded dynamic source. This uses the
  -- same resolver as all other consumers, not an ABI/selector recognizer.
  let f := assemble [
    .op 0x36,.push 63,.op 0x16,.op 0x80,.push 160,.op 0x52,
    .push 32,.push 128,.op 0x52,
    .op 0x80,.push 0,.push 192,.op 0x37,
    .push 64,.op 0x01,.push 128,.site "consumer" 0xf3]
  let (p,plan) := planned f
  check (plan.consumers.contains (f.sites.getD "consumer" 0)) "fixed header plus dynamic bytes did not compose"
  for n in [0,1,31,32,33,63,65] do
    let _ ← inspect p plan {entry with environment := {entry.environment with calldata := payload n}}
  check (!(render p).contains "memory[") "resolved dynamic concatenation still returns memory"

private def externalAndCreation (entry : Invocation) : IO Unit := do
  let f := assemble [
    .op 0x36,.op 0x80,.push 0,.push 128,.push 0x4321,.op 0x3c,
    .push 128,.site "consumer" 0xf3]
  let (p,plan) := planned f
  check (plan.consumers.contains (f.sites.getD "consumer" 0)) "external-code copy did not share byte resolution"
  let child := {Account.empty with code := payload 33}
  let input := {entry with
    accounts := entry.accounts.set 0x4321 child
    environment := {entry.environment with calldata := payload 65}}
  let _ ← inspect p plan input
  for op in [0xf0,0xf5] do
    let f := assemble <| (if op == 0xf5 then [Item.push 7] else []) ++ [
      .op 0x36,.op 0x80,.push 0,.push 128,.op 0x37,
      .push 128,.push 0,.site "consumer" op,.op 0x00]
    let (p,plan) := planned f
    check (plan.consumers.contains (f.sites.getD "consumer" 0)) "creation initcode bypassed byte resolution"
    let input := {entry with gas := 500000,environment := {entry.environment with calldata := ⟨#[0]⟩}}
    let _ ← inspect p plan input
    check ((render p).contains "init_code=bytes") "creation initcode retained a raw memory input"

private def invalidation (entry : Invocation) : IO Unit := do
  let f := assemble [
    .push 64,.push 0,.push 128,.op 0x37,
    .push 9,.push 0,.op 0x35,.op 0x52,
    .push 64,.push 128,.site "consumer" 0xf3]
  let (p,plan) := planned f
  check (plan.consumers.contains (f.sites.getD "consumer" 0))
    "known dynamic write was not represented by conditional byte contents"
  for address in [0,127,128,129,159,160,191,256] do
    let _ ← inspect p plan {entry with environment := {entry.environment with calldata := IR.be32 address}}
  let crossing := assemble [
    .push 32,.push 0,.push 128,.op 0x37,
    .push 33,.push 128,.site "consumer" 0xf3]
  let (p,plan) := planned crossing
  check (plan.consumers.contains (crossing.sites.getD "consumer" 0))
    "complete fresh-frame image forgot an untouched zero byte"
  let _ ← inspect p plan {entry with environment := {entry.environment with calldata := payload 65}}
  -- A call now preserves the total image with its exact returned prefix.
  -- The byte after the output capacity remains the original fresh zero.
  let unknownOutput := assemble [
    .push 32,.push 0,.push 128,.op 0x37,
    .push 1,.push 128,.push 0,.push 0,.push 0,.push 0x4321,.push 65535,.op 0xf1,.op 0x50,
    .push 33,.push 128,.site "consumer" 0xf3]
  let (outputProgram,unknownPlan) := planned unknownOutput
  check (unknownPlan.consumers.contains (unknownOutput.sites.getD "consumer" 0))
    "a completed call discarded the exact old image outside its returned prefix"
  for size in [0,1,32] do
    let _ ← inspect outputProgram unknownPlan {entry with
      gas := 500000
      accounts := entry.accounts.set 0x4321 {Account.empty with code := returnedCode size 0xf3}
      environment := {entry.environment with calldata := payload 65}}
  let shift := assemble [
    .push 123,.push (UInt256.size-1),.op 0x1c,.op 0x80,.push 0,.push 128,.op 0x37,
    .push 128,.site "consumer" 0xf3]
  let (p,plan) := planned shift
  check (plan.complete && plan.consumers.contains (shift.sites.getD "consumer" 0)) "large SHR was not bounded before exponentiation"
  let _ ← inspect p plan entry
  let f := dynamic 0x37 0xf3 128 0
  let p := decompile fullTrace f.code
  let forged := p.sourceSSA.modify 0 fun row => {row with inputs := [.word 999]}
  check ((MemoryBytes.analyze p.layout p.source forged).consumers.isEmpty) "forged SSA acquired a byte rewrite"
  check ((MemoryBytes.analyze (.ops #[]) p.source p.sourceSSA).consumers.isEmpty) "stale layout acquired a byte rewrite"
  check ((MemoryBytes.analyze p.layout (p.source.push 0) p.sourceSSA).consumers.isEmpty) "stale source acquired a byte rewrite"
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  let exhausted := MemoryBytes.analyze p.layout p.source p.sourceSSA ranges 0
  check (!exhausted.complete && exhausted.consumers.isEmpty && exhausted.loads.isEmpty &&
    exhausted.captures.isEmpty && exhausted.loops.isEmpty)
    "exhausted byte analysis published a partial plan"
  let other := decompile fullTrace (dynamic 0x39 0xf3 128 0).code
  let (stale,_) := MemoryRangeFlow.analyze other.executable
  let refused := MemoryBytes.analyze p.layout p.source p.sourceSSA stale
  check (!refused.complete && refused.consumers.isEmpty && refused.captures.isEmpty)
    "range plan for different bytes acquired a byte rewrite"

def run (entry : Invocation) : IO Unit := do
  dynamicFamilies entry
  partialAndSnapshotCopies entry
  returndataVersion entry
  sharedReturndataCopy entry
  returndataBounds entry
  callInputs entry
  callResults entry
  callOutputVisibility entry
  guardedCallResults entry
  guardedJoin entry
  dynamicHeader entry
  externalAndCreation entry
  invalidation entry

end Regression.ByteContent
