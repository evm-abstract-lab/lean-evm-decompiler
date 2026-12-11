import Regression.MemorySSA
import Regression.ByteContent
import Decompiler.Memory.ByteLoops
import Decompiler.Memory.ByteBuilderFacts

namespace Regression.ByteLoops

open Decompiler EvmSemantics EVM

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def literalOperand (text : String) : Bool :=
  text.toNat?.isSome || (text.startsWith "0x" &&
    let digits := text.toList.drop 2
    !digits.isEmpty && digits.all fun c => c.isDigit ||
      ['a','b','c','d','e','f','A','B','C','D','E','F'].contains c)

private def operandAvailable (lines : List String) (operand : String) : Bool :=
  literalOperand operand || lines.any fun line =>
    line.startsWith (operand ++ " = ") ||
      ((line.startsWith "block @" || line.startsWith "receive @") &&
        ["(" ++ operand ++ ")","(" ++ operand ++ ",",", " ++ operand ++ ")",", " ++ operand ++ ","].any
          (fun field => line.contains field))

/-- A destination is not its own downstream reader. In particular a second
    initialization or append cannot justify retaining an otherwise dead loop. -/
private def readsPayload (line payload : String) : Bool :=
  match line.splitOn " = " with
  | [target,rhs] => target != payload && rhs.contains payload
  | _ => line.contains payload

/-- Storage builders may reuse already bound key/count words and append their
    newly read chunk directly into a region's shared payload. Check the actual
    loop operands and produced bytes, without requiring redundant firstKey,
    wordCount, chunk or old capture-name assignments. -/
private def checkStorageBuilder (text : String) (header : Nat) (sourceOrder : Bool) : IO Unit := do
  let lines := (text.splitOn "\n").map (·.trimAscii.toString)
  let index := s!"i{header}"
  let headingPrefix := s!"for ({index} = 0; {index} < "
  let suffix := s!"; {index} += 1) " ++ "{"
  let starts := (List.range lines.length).filter fun i =>
    ((lines[i]?).getD "").startsWith headingPrefix
  check (!starts.isEmpty && !text.contains "storage_words_at(")
    s!"storage builder {header} has no counted producer or precomputes its contents"
  for first in starts do
    let heading := (lines[first]?).getD ""
    let count := (((heading.splitOn headingPrefix)[1]?.getD "").splitOn suffix).headD ""
    check (!count.isEmpty && heading == headingPrefix ++ count ++ suffix)
      s!"storage builder {header} changed its count or unit stride"
    let before := lines.take first
    let body := lines.drop (first+1)
    let close := body.findIdx (· == "}")
    check (close == 1 && close < body.length)
      s!"storage builder {header} must append exactly one newly read word per iteration"
    let statement := body.headD ""
    let [payload,rhs] := statement.splitOn " = " |
      throw (IO.userError s!"storage builder {header} does not assign its produced payload")
    let sourcePrefix := payload ++ " ++ be32(evm.sload(add256("
    let sourceSuffix := ", " ++ index ++ ")))"
    let key := (((rhs.splitOn sourcePrefix)[1]?.getD "").splitOn sourceSuffix).headD ""
    check (payload.startsWith "bytes" && !key.isEmpty && rhs == sourcePrefix ++ key ++ sourceSuffix &&
      (statement.splitOn "evm.sload(").length == 2 && before.contains (payload ++ " = empty"))
      s!"storage builder {header} lost empty initialization, its sampled word, or its append"
    let available := if sourceOrder then lines else before
    check (operandAvailable available count && operandAvailable available key)
      s!"storage builder {header} uses a key or count before its definition"
    let consumers := if sourceOrder then lines else body.drop (close+1)
    check (consumers.any (readsPayload · payload))
      s!"storage builder {header} has no real downstream payload reader"

/-- A storage builder is a visible producer, not a precomputed whole value
    followed by an empty loop. A checked whole-word copy may be represented
    directly by its captured source; concrete checks below compare that source
    with every original read and with the original loop's destination bytes.
    Check every remaining conditional loop instance independently: its
    payload starts empty, its chunk and append are inside the counted loop,
    and a later expression actually consumes the completed payload. Concrete
    execution checks below separately establish the produced byte contents. -/
def checkBuilder (text : String) (header : Nat) (storage : Bool)
    (sourceOrder : Bool := false) : IO Unit := do
  if storage then
    checkStorageBuilder text header sourceOrder
    return
  let payload := s!"bytes{header}"
  let initial := payload ++ " = empty"
  let count := s!"wordCount{header} = "
  let loop := s!"for (i{header} = 0; i{header} < wordCount{header}; i{header} += 1) " ++ "{"
  let chunk := s!"chunk{header} = "
  let append := s!"{payload} = {payload} ++ chunk{header}"
  let lines := (text.splitOn "\n").map (·.trimAscii.toString)
  if !storage && !text.contains loop then
    let definitions := lines.filter (·.startsWith (payload ++ " = "))
    check (!text.contains s!"sourceBytes{header} = " &&
      !text.contains s!"wordCount{header} = " && !text.contains s!"chunk{header} = ")
      s!"identity copy {header} retained a redundant accumulator"
    if definitions.isEmpty then
      -- A complete immutable copy can be forwarded all the way to RETURN.
      -- In that case its old name must disappear entirely, while the actual
      -- byte consumer remains. The concrete monitors below still compare
      -- every source read and returned byte with physical EVM execution.
      check (!text.contains payload && text.contains "return_bytes(" &&
        !text.contains "return_bytes(memory[")
        s!"forwarded identity copy {header} left an unbound name or lost its byte consumer"
    else
      check (lines.any (readsPayload · payload))
        s!"identity copy {header} has no downstream payload consumer"
    return
  let starts := (List.range lines.length).filter fun i => lines[i]? == some initial
  check (!starts.isEmpty && !text.contains "storage_words_at(")
    s!"builder {header} precomputed storage contents or never initialized its payload"
  for first in starts do
    let before := lines.take first
    let after := lines.drop (first+1)
    let forIndex := after.findIdx (· == loop)
    let body := after.drop (forIndex+1)
    let closeIndex := body.findIdx (· == "}")
    let chunkIndex := body.findIdx (·.startsWith chunk)
    let appendIndex := body.findIdx (· == append)
    check (before.any (·.startsWith count) && forIndex < after.length &&
      chunkIndex < appendIndex && appendIndex < closeIndex && closeIndex < body.length)
      s!"builder {header} does not produce and append chunks inside its counted loop"
    let expected := if storage then
        s!"be32(evm.sload(add256(firstKey{header}, i{header})))"
      else s!"pad_slice(sourceBytes{header}, 32 * i{header}, 32)"
    check ((body[chunkIndex]?.getD "").contains expected)
      s!"builder {header} has no per-iteration source operation"
    let source := if storage then s!"firstKey{header} = " else s!"sourceBytes{header} = "
    check (before.any (·.startsWith source))
      s!"builder {header} uses an unbound source snapshot or first key"
    -- Physical bytecode order can place a CFG consumer before its producer
    -- loop in the source-order listing. Structured listings must still show
    -- the consumer after production; both views require a genuine read of
    -- the payload, separately from initialization and loop accumulation.
    let consumers := if sourceOrder then lines else body.drop (closeIndex+1)
    check (consumers.any (readsPayload · payload))
      s!"builder {header} has no downstream payload consumer"

private structure BuilderRun where
  expected : ByteArray
  destination : Nat
  produced : ByteArray := .empty
  reads : Nat := 0
  exited : Bool := false

/-- Execute the mathematical append builder on the first real loop-entry
    snapshot, then independently collect every word read by EVM execution.
    At exit, its accumulated payload must equal both those read chunks and
    the actual destination bytes. This covers zero iterations, post-test
    mandatory iterations and modular storage keys without trusting text.
    A later invocation of the same physical loop starts a fresh builder. -/
def monitorBuilders (summaries : List MemoryByteLoops.Summary) :
    IO ((IR.Activation → IO Unit) × IO Nat) := do
  let runs ← IO.mkRef ({} : Std.HashMap Nat BuilderRun)
  let completed ← IO.mkRef (0 : Nat)
  let visit : IR.Activation → IO Unit := fun activation => do
    if !activation.shell.running || !activation.callers.isEmpty then return
    let state := activation.observe
    let pc := state.pc.toNat
    for s in summaries do
      if pc == s.header && ((← runs.get)[s.header]?).all (·.exited) then
        let env : SSA.Ref → UInt256 := fun ref => match ref with
          | .entry header depth => if header == s.header then state.stack[depth]?.getD 0 else 0
          | _ => 0
        let some count := s.count.eval env | throw (IO.userError "builder count failed at actual loop entry")
        let some source := s.source.eval env | throw (IO.userError "builder source failed at actual loop entry")
        let some destination := s.destination.eval env | throw (IO.userError "builder destination failed at actual loop entry")
        check (count.toNat ≤ 32) "builder regression unexpectedly materialized more than 1024 bytes"
        let value := match s.sourceKind with
          | .storage => MemoryBytes.Builder.storage
              (state.accountMap state.executionEnv.address).storage source count.toNat
          | .memory => MemoryBytes.Builder.copy
              (MemoryBytes.Sequence.ofBytes (MachineState.readPadded state.memory source.toNat (32*count.toNat)))
              count.toNat
        runs.modify (·.insert s.header {expected := value.toBytes,destination := destination.toNat})
      if pc == s.readPC then
        let some run := (← runs.get)[s.header]? |
          throw (IO.userError "byte builder read occurred before initialization")
        let source := state.stack.head?.getD 0
        let word := match s.sourceKind with
          | .storage => (state.accountMap state.executionEnv.address).storage source
          | .memory => MachineState.readWord state.memory source.toNat
        let chunk := IR.be32 word
        runs.modify (·.insert s.header {run with produced := run.produced ++ chunk,reads := run.reads+1})
      if pc == s.writePC then
        let some run := (← runs.get)[s.header]? |
          throw (IO.userError "byte builder write occurred before initialization")
        check (run.reads > 0 && IR.be32 (state.stack[1]?.getD 0) ==
          run.produced.extract (32*(run.reads-1)) (32*run.reads))
          "physical loop write did not consume its most recently appended chunk"
      if pc == s.exitPC then
        if let some run := (← runs.get)[s.header]? then
          if !run.exited then
            check (run.produced == run.expected && 32*run.reads == run.expected.size)
              s!"append builder differs from actual EVM reads at loop {s.header}"
            -- The concrete fixtures have finite nonwrapping destinations.
            -- Wrapped placements are independently checked by scatter tests.
            if run.destination+run.expected.size ≤ UInt256.size then
              check (MachineState.readPadded state.memory run.destination run.expected.size == run.expected)
                s!"append builder differs from actual destination contents at loop {s.header}"
            runs.modify (·.insert s.header {run with exited := true})
            completed.modify (·+1)
  let finish : IO Nat := do
    check ((← runs.get).toList.all fun (_,run) => run.exited)
      "an entered byte builder never reached its checked exit"
    completed.get
  return (visit,finish)

private inductive Item where
  | op (byte : UInt8)
  | push (value : Nat)
  | target (name : String)
  | label (name : String)
  | site (name : String) (byte : UInt8)

structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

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

structure Config where
  source : Nat := 128
  destination : Nat := 512
  padding : Nat := 0
  storage : Bool := false
  wordIndex : Bool := false
  limitMask : Option Nat := none
  returnOutput : Bool := false
  observeSize : Bool := false
  initial : Nat := 0
  wrongStride : Bool := false
  changingBase : Bool := false
  storageWrite : Bool := false
  extraEntry : Bool := false
  headerSwap : Bool := false
  scalarGrowth : Nat := 0

/-- Both byte and word induction units, with either actual memory or storage
    reads. Constants are relocation parameters, never recognizer identifiers. -/
def fixture (c : Config := {}) : Fixture := assemble <|
  (List.replicate c.padding [.push 0,.op 0x50]).flatten ++
  (if c.extraEntry then [.op 0x34,.target "exit",.op 0x57] else []) ++
  [0,1,2].flatMap (fun k => [.push (42+k),
    .push (c.source+(if c.storage then k else 32*k)),.op (if c.storage then 0x55 else 0x52)]) ++
  [.push 0,.op 0x35] ++
  (c.limitMask.toList.flatMap fun mask => [.push mask,.op 0x16]) ++
  [.push c.destination,.push c.source,.push c.initial,
   .label "loop",.op 0x83,.op 0x81,.op 0x10,.op 0x15] ++
  -- Swapping below the branch condition changes the exit stack even though
  -- the body's first SWAP restores the expected backedge layout.
  (if c.headerSwap then [.op 0x90,.op 0x91,.op 0x90] else []) ++
  [.target "exit",.op 0x57] ++
  (if c.headerSwap then [.op 0x90] else []) ++
  -- Duplicate a symbolic induction value, repeatedly double its expression,
  -- then discard it. The loop's memory behavior and backedge are unchanged.
  (if c.scalarGrowth == 0 then [] else [.op 0x80] ++
    (List.replicate c.scalarGrowth [.op 0x80,.op 0x01]).flatten ++ [.op 0x50]) ++
  (if c.storage && !c.wordIndex then [.push 32,.op 0x81,.op 0x04]
   else if !c.storage && c.wordIndex then [.op 0x80,.push 32,.op 0x02]
   else [.op 0x80]) ++
  [.op 0x82,.op 0x01,.site "read" (if c.storage then 0x54 else 0x51),.op 0x81] ++
  (if c.wordIndex then [.push 32,.op 0x02] else []) ++
  (if c.changingBase then [.push 2,.op 0x02] else []) ++
  [.op 0x84,.op 0x01,.site "write" 0x52] ++
  (if c.storageWrite then [.push 99,.push c.source,.op 0x55] else []) ++
  [.push (if c.wrongStride then 16 else if c.wordIndex then 1 else 32),
   .op 0x81,.op 0x01,.op 0x90,.op 0x50,.target "loop",.op 0x56,
   .label "exit"] ++
  (if c.observeSize then [.op 0x59,.push 0,.push 0,.op 0xa1] else []) ++
  (if c.returnOutput then [.op 0x50,.op 0x50] ++
    (if c.wordIndex then [.op 0x90,.push 32,.op 0x02,.op 0x90] else []) ++ [.site "return" 0xf3]
   else [.op 0x00])

def summaries (p : Program) : Array MemoryByteLoops.Summary :=
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  MemoryByteLoops.analyze p.layout p.source p.sourceSSA ranges

private def checkExecution (entry : Invocation) : IO Unit := do
  for c in [({} : Config),{padding := 5,source := 192,destination := 768},
      {source := 0,destination := 224},{source := 192,destination := 0},
      {wordIndex := true},{storage := true,source := 17},
      {storage := true,wordIndex := true,source := 0},
      {storage := true,wordIndex := true,source := 91,destination := 224},
      {limitMask := some 63,returnOutput := true},
      {storage := true,wordIndex := true,limitMask := some 3,returnOutput := true}] do
    let f := fixture c
    let p := decompile fullTrace f.code
    let result := summaries p
    check (result.size == 1) "generic byte/storage loop did not receive one summary"
    let s := result[0]!
    check (s.header == f.sites.getD "loop" 0 && s.exitPC == f.sites.getD "exit" 0 &&
      s.readPC == f.sites.getD "read" 0 && s.writePC == f.sites.getD "write" 0 &&
      s.indexStep == (if c.wordIndex then 1 else 32) &&
      s.sourceKind == (if c.storage then .storage else .memory))
      "loop summary has incorrect region, induction units, source or effect sites"
    for limit in (if c.wordIndex then [0,1,2,3] else [0,1,31,32,33,65,96]) do
      let input := {entry with environment := {entry.environment with calldata := IR.be32 (UInt256.ofNat limit)}}
      let effectiveLimit := (c.limitMask.map (fun mask => limit &&& mask)).getD limit
      let words := if c.wordIndex then effectiveLimit else (effectiveLimit+31)/32
      let reached ← IO.mkRef false
      let initialStack ← IO.mkRef (none : Option (List UInt256))
      let (builderVisit,builderFinish) ← monitorBuilders [s]
      let final ← Regression.MemorySSA.execute p input 2048 fun activation => do
        builderVisit activation
        let state := activation.observe
        if state.pc.toNat == s.header && (← initialStack.get).isNone then
          initialStack.set (some state.stack)
        if state.pc.toNat == s.exitPC then
          reached.set true
          let some before ← initialStack.get | throw (IO.userError "loop exit bypassed its header")
          let env : SSA.Ref → UInt256 := fun r => match r with
            | .entry pc depth => if pc == s.header then before[depth]?.getD 0 else 0
            | _ => 0
          check ((s.exitStack.take before.length).mapM (·.eval env) == some state.stack)
            "loop summary changed an invariant stack value or used the wrong exit wiring"
          check (state.stack[0]? == some (UInt256.ofNat (words*s.indexStep)))
            "summarized exit induction value differs from actual execution"
          for k in [:words] do
            check (MachineState.readWord state.memory (c.destination+32*k) == UInt256.ofNat (42+k))
              "summarized content differs from actual byte/storage loop execution"
      check (← reached.get) "loop fixture never reached the summarized exit"
      check ((← builderFinish) == 1) "pre-test byte builder was not checked at its actual exit"
      if c.returnOutput then
        let expected := (List.range words).foldl (fun acc k => acc ++ IR.be32 (UInt256.ofNat (42+k))) ByteArray.empty
        let size := if c.wordIndex then 32*effectiveLimit else effectiveLimit
        check (final.halt == .Returned && final.observe.hReturn == expected.extract 0 size)
          "loop fixture returned incorrect bytes"

private def refuseInvalid (entry : Invocation) : IO Unit := do
  for c in [({initial := 1} : Config),{wrongStride := true},{changingBase := true},
      {storage := true,storageWrite := true},{extraEntry := true},{headerSwap := true}] do
    check ((summaries (decompile fullTrace (fixture c).code)).isEmpty)
      "invalid initializer, stride, changing base, storage mutation or extra entry acquired a summary"
  let f := fixture
  let p := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  let forged := p.sourceSSA.modify 0 fun line => {line with inputs := [.word 999]}
  check ((MemoryByteLoops.analyze p.layout p.source forged ranges).isEmpty)
    "forged SSA acquired a loop summary"
  check ((MemoryByteLoops.analyze p.layout (p.source.set! 1 255) p.sourceSSA ranges).isEmpty)
    "mismatched bytecode acquired a loop summary"
  check ((MemoryByteLoops.analyze p.layout p.source p.sourceSSA none).isEmpty)
    "missing complete CFG acquired a loop summary"
  let changed := fixture {headerSwap := true}
  let altered := decompile fullTrace changed.code
  let visited ← IO.mkRef false
  let input := {entry with environment := {entry.environment with calldata := IR.be32 33}}
  let _ ← Regression.MemorySSA.execute altered input 2048 fun activation => do
    let state := activation.observe
    if state.pc.toNat == changed.sites.getD "exit" 0 then
      visited.set true
      check (state.stack[0]? == some 128 && state.stack[1]? == some 64)
        "header permutation no longer distinguishes exit wiring from the backedge"
  check (← visited.get) "header-permutation counterexample did not reach its exit"

/-- A small dead scalar tree is a valid summary shape. A larger shared DAG
    must refuse before structural equality unfolds its exponentially growing
    tree, while the original checkpoint execution remains fully available. -/
private def boundedExpressions (entry : Invocation) : IO Unit := do
  check ((summaries (decompile fullTrace (fixture {scalarGrowth := 4}).code)).size == 1)
    "small pure scalar work unnecessarily prevented generic loop recovery"
  let f := fixture {scalarGrowth := 10}
  let p := decompile fullTrace f.code
  check ((summaries p).isEmpty)
    "repeated DUP/ADD bypassed the pre-construction expression-size budget"
  let input := {entry with environment := {entry.environment with calldata := IR.be32 33}}
  let final ← Regression.MemorySSA.execute p input 2048
  check (final.observe.stack[0]? == some 64 &&
    MachineState.readWord final.observe.memory 512 == 42 &&
    MachineState.readWord final.observe.memory 544 == 43)
    "bounded loop-analysis fallback changed the original word-copy execution"

/-- The alias guard is semantically necessary, not an optimization preference.
    Copying two words forward by one word repeats the first word. -/
private def overlappingIsSequential : IO Unit := do
  let memory : MemoryByteLoops.ByteMemory := fun p => UInt8.ofNat (p/32+1)
  let sequential := MemoryByteLoops.copyWords memory 0 32 2
  let snapshot := MemoryByteLoops.generatedWords memory 32 (fun k b => memory (32*k+b)) 2
  check (sequential 64 == 1 && snapshot 64 == 2)
    "forward-overlap counterexample lost the distinction from MCOPY snapshot semantics"

/-- The same summaries must feed actual byte consumers, not just exist as
    unused analysis metadata. Compare the recovered RETURN content with every
    corresponding concrete execution and retain explicit byte production. -/
private def integratedConsumers (entry : Invocation) : IO Unit := do
  for c in [({limitMask := some 63,returnOutput := true} : Config),
      {source := 0,destination := 224,padding := 3,limitMask := some 63,returnOutput := true},
      {source := 128,destination := 128,limitMask := some 63,returnOutput := true},
      {storage := true,source := 17,limitMask := some 63,returnOutput := true},
      {storage := true,wordIndex := true,source := 91,limitMask := some 3,returnOutput := true}] do
    let f := fixture c
    let p := decompile fullTrace f.code
    let (ranges,_) := MemoryRangeFlow.analyze p.executable
    let plan := MemoryBytes.analyze p.layout p.source p.sourceSSA ranges
    let header := f.sites.getD "loop" 0
    let returning := f.sites.getD "return" 0
    check (plan.loops.contains header && plan.captures.contains header && plan.consumers.contains returning)
      "generic loop summary was not connected to its dynamic RETURN byte value"
    for (text,sourceOrder) in [(render p,false),(renderSourceOrder p,true)] do
      checkBuilder text header c.storage sourceOrder
      check (!text.contains "for (;;) {" && !text.contains "mload(" && !text.contains "mstore(" &&
        !text.contains "return_bytes(memory[" && !text.contains "lastWord")
        "resolved loop retained physical memory or lost its explicit byte production"
    for n in (if c.wordIndex then [0,1,2,3] else [0,1,31,32,33,63]) do
      let input := {entry with environment := {entry.environment with calldata := IR.be32 (UInt256.ofNat n)}}
      check ((← Regression.ByteContent.inspect p plan input) > 0)
        "recovered loop RETURN was not checked against the actual memory bytes"

  -- A forwarding copy that shifts by one word changes subsequent source
  -- reads. The whole-loop snapshot summary must refuse it.
  let f := fixture {source := 128,destination := 160,limitMask := some 63,returnOutput := true}
  let p := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  let plan := MemoryBytes.analyze p.layout p.source p.sourceSSA ranges
  check (!plan.loops.contains (f.sites.getD "loop" 0))
    "overlapping sequential word loop was treated as a source snapshot"

  -- MSIZE makes the physical extent observable, so the materializing loop
  -- must remain. Its word reads can still consume the checked byte snapshot.
  let f := fixture {limitMask := some 63,returnOutput := true,observeSize := true}
  let p := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  let plan := MemoryBytes.analyze p.layout p.source p.sourceSSA ranges
  check (plan.loops.contains (f.sites.getD "loop" 0) && plan.loads.contains (f.sites.getD "read" 0))
    "a materializing loop lost its per-iteration byte-content read"
  let text := render p
  check (text.contains "for (;;) {" && text.contains "mstore(" &&
    text.contains "decode32(" && !text.contains "mload(")
    "MSIZE either lost physical extent or prevented exact byte-source forwarding"
  let input := {entry with environment := {entry.environment with calldata := IR.be32 63}}
  check ((← Regression.ByteContent.inspect p plan input) ≥ 3)
    "retained loop reads and RETURN were not compared with actual memory"

def run (entry : Invocation) : IO Unit := do
  checkExecution entry
  refuseInvalid entry
  boundedExpressions entry
  overlappingIsSequential
  integratedConsumers entry

end Regression.ByteLoops
