import Regression.MemorySSA
import Regression.ByteLoops
import Decompiler.Memory.BytePostFacts
import Decompiler.Memory.ByteCopyFacts

namespace Regression.BytePostLoops

open Decompiler EvmSemantics EVM

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Item where
  | op (byte : UInt8)
  | push (value : Nat)
  | target (name : String)
  | label (name : String)
  | site (name : String) (byte : UInt8)

structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

private def push (value : Nat) : List UInt8 :=
  if value < 256 then [0x60,UInt8.ofNat value] else
  if value < 65536 then [0x61,UInt8.ofNat (value/256),UInt8.ofNat value] else
    0x7f :: (List.range 32).map (fun k => UInt8.ofNat (value / 256^(31-k)))

private def assemble (items : List Item) : Fixture := Id.run do
  let mut sites : Std.HashMap String Nat := {}
  let mut pc := 0
  for item in items do
    match item with
    | .label name | .site name _ => sites := sites.insert name pc
    | _ => pure ()
    pc := pc + match item with
      | .push n => (push n).length
      | .target _ => 3
      | _ => 1
  let bytes := items.flatMap fun item => match item with
    | .op byte | .site _ byte => [byte]
    | .push n => push n
    | .target name => [0x61,UInt8.ofNat (sites.getD name 0 / 256),UInt8.ofNat (sites.getD name 0)]
    | .label _ => [0x5b]
  return ⟨⟨bytes.toArray⟩,sites⟩

structure Config where
  destination : Nat := 160
  source : Nat := 7
  storage : Bool := true
  padding : Nat := 0
  limitMask : Option Nat := none
  returnOutput : Bool := false
  compareLT : Bool := false
  wrongSourceStep : Bool := false
  wrongDestinationStep : Bool := false
  storageWrite : Bool := false
  extraExitEntry : Bool := false

/-- Independent start addresses and source roots, either memory or storage.
    The loop consumes at least one word, including for an initial zero length.
    PC relocation and the alternate equivalent comparison are fixture inputs. -/
def fixture (c : Config := {}) : Fixture := assemble <|
  (List.replicate c.padding [.push 0,.op 0x50]).flatten ++
  (if c.extraExitEntry then [.op 0x34,.target "exit",.op 0x57] else []) ++
  [0,1,2].flatMap (fun k => [.push (42+k),
    .push ((c.source+(if c.storage then k else 32*k)) % UInt256.size),
    .op (if c.storage then 0x55 else 0x52)]) ++
  [.push 0,.op 0x35] ++
  (c.limitMask.toList.flatMap fun mask => [.push mask,.op 0x16]) ++
  [.push c.destination,.op 0x01,.push c.source,.push c.destination,
   .label "loop",.op 0x81,.site "read" (if c.storage then 0x54 else 0x51),
   .op 0x81,.site "write" 0x52] ++
  (if c.storageWrite then [.push 99,.push c.source,.op 0x55] else []) ++
  [.op 0x90,.push (if c.wrongSourceStep then 2 else if c.storage then 1 else 32),
   .op 0x01,.op 0x90,.push (if c.wrongDestinationStep then 16 else 32),.op 0x01,
   .op 0x80,.op 0x83] ++
  (if c.compareLT then [.op 0x90,.op 0x10] else [.op 0x11]) ++
  [.target "loop",.op 0x57,.label "exit"] ++
  (if c.returnOutput then
    [.op 0x90,.op 0x50,.op 0x90,.op 0x50,.push c.destination,.op 0x90,.op 0x03,
     .push c.destination,.site "return" 0xf3]
   else [.op 0x00])

private def nestedFixture : Fixture := assemble <|
  [0,1].flatMap (fun k => [.push (42+k),.push (7+k),.op 0x55]) ++
  [.push 0,.op 0x35,.push 63,.op 0x16,.push 160,.op 0x01,.push 7,.push 160,
   .op 0x34,.target "other",.op 0x57,.push 0,.op 0x50,
   .label "loop",.op 0x81,.site "read" 0x54,.op 0x81,.site "write" 0x52,
   .op 0x90,.push 1,.op 0x01,.op 0x90,.push 32,.op 0x01,
   .op 0x80,.op 0x83,.op 0x11,.target "loop",.op 0x57,
   -- The loop is the last region in the diamond's fallthrough arm. This
   -- implicit outer JUMP forwards the loop's physical exit-block parameters.
   .target "join",.op 0x56,
   .label "other",.push 99,.op 0x81,.op 0x52,
   .push 32,.op 0x01,.op 0x90,.push 1,.op 0x01,.op 0x90,
   .label "join",.op 0x80,.push 12,.op 0x55,.op 0x81,.push 13,.op 0x55,
   .op 0x90,.op 0x50,.op 0x90,.op 0x50,.push 160,.op 0x90,.op 0x03,
   .push 160,.site "return" 0xf3]

def summaries (p : Program) : Array MemoryByteLoops.Summary :=
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  MemoryByteLoops.analyze p.layout p.source p.sourceSSA ranges

private def shapesAndExecution (entry : Invocation) : IO Unit := do
  for c in [({} : Config),{destination := 0,source := 91,padding := 4},
      {destination := 224,source := 0,compareLT := true},
      {destination := 512,source := 128,storage := false},
      {destination := 128,source := 128,storage := false,compareLT := true},
      {source := UInt256.size-1},
      {limitMask := some 63,returnOutput := true}] do
    let f := fixture c
    let p := decompile fullTrace f.code
    let found := summaries p
    check (found.size == 1) "generic post-test cursor loop did not receive one shape summary"
    let s := found[0]!
    check (s.kind == .post && s.header == f.sites.getD "loop" 0 &&
      s.exitPC == f.sites.getD "exit" 0 && s.readPC == f.sites.getD "read" 0 &&
      s.writePC == f.sites.getD "write" 0 && s.changedDepths == [0,1] && s.stop.isSome)
      "post-test summary lost cursor updates, endpoints or source checkpoints"
    for size in [0,1,31,32,33,63,64,65,96] do
      let effective := (c.limitMask.map (fun mask => size &&& mask)).getD size
      let count := MemoryByteLoops.postWordCount c.destination (c.destination+effective)
      let input := {entry with environment := {entry.environment with calldata := IR.be32 (UInt256.ofNat size)}}
      let initial ← IO.mkRef (none : Option (List UInt256))
      let reached ← IO.mkRef false
      let (builderVisit,builderFinish) ← Regression.ByteLoops.monitorBuilders [s]
      let final ← Regression.MemorySSA.execute p input 2048 fun activation => do
        builderVisit activation
        let state := activation.observe
        if state.pc.toNat == s.header && (← initial.get).isNone then
          initial.set (some state.stack)
        if state.pc.toNat == s.exitPC then
          reached.set true
          let some before ← initial.get | throw (IO.userError "post-test exit bypassed its header")
          let env : SSA.Ref → UInt256 := fun r => match r with
            | .entry pc depth => if pc == s.header then before[depth]?.getD 0 else 0
            | _ => 0
          check (s.count.eval env == some (UInt256.ofNat count) &&
            (s.exitStack.take before.length).mapM (·.eval env) == some state.stack)
            "post-test count or simultaneous cursor exits disagree with actual execution"
          check (state.stack[0]? == some (UInt256.ofNat (c.destination+32*count)) &&
            state.stack[1]? == some (UInt256.ofNat (c.source+(if c.storage then count else 32*count))))
            "post-test source cursor rollover or memory cursor update is incorrect"
          for k in [:count] do
            check (MachineState.readWord state.memory (c.destination+32*k) == UInt256.ofNat (42+k))
              "post-test word generation differs from source execution"
      check (← reached.get) "post-test fixture did not reach its exit"
      check ((← builderFinish) == 1) "post-test append builder was not checked at its actual exit"
      if c.returnOutput then
        let expected := (List.range count).foldl (fun bytes k => bytes ++ IR.be32 (UInt256.ofNat (42+k))) ByteArray.empty
        check (final.halt == .Returned && final.observe.hReturn == expected)
          "post-test zero length incorrectly skipped its mandatory first word"

private def refuses : IO Unit := do
  for c in [({wrongSourceStep := true} : Config),{wrongDestinationStep := true},
      {storageWrite := true},{extraExitEntry := true}] do
    check ((summaries (decompile fullTrace (fixture c).code)).isEmpty)
      "invalid cursor stride, storage mutation or bypass entry acquired a post-test summary"

private def wrappedCopies : IO Unit := do
  let memory : MemoryByteLoops.ByteMemory := fun p => UInt8.ofNat (p/32+1)
  -- These runs include low-address overwrites after wrapping, backward
  -- overlap, and an unaligned MSTORE that extends above the modulus.
  for (source,destination,count,modulus) in [(0,96,2,128),(32,112,2,128),
      (32,0,3,128),(0,224,4,256)] do
    let actual := MemoryByteLoops.copyWordsAlong memory (fun k => source+32*k)
      (fun k => (destination+32*k)%modulus) count
    let frozen := MemoryByteLoops.generatedWordsAlong memory
      (fun k => (destination+32*k)%modulus) (fun k b => memory (source+32*k+b)) count
    check ((List.range (modulus+32)).all fun p => actual p == frozen p)
      "temporally non-clobbering wrapped copy disagrees with its source snapshot"
  let aliased := MemoryByteLoops.copyWordsAlong memory (fun k => 32*k)
    (fun k => (32+32*k)%128) 2
  let wrong := MemoryByteLoops.generatedWordsAlong memory (fun k => (32+32*k)%128)
    (fun k b => memory (32*k+b)) 2
  check (aliased 64 == 1 && wrong 64 == 2)
    "unsupported forward overlap was silently given snapshot semantics"
  let overwritesLow := MemoryByteLoops.copyWordsAlong memory (fun k => 32*k)
    (fun k => (224+32*k)%256) 4
  check (memory 64 == 3 && overwritesLow 64 == 4)
    "wrapped writes were incorrectly assumed to preserve low-address metadata"

/-- Check the names actually retained by demand analysis. A byte-only
    continuation need not keep the old source cursor or its final update;
    imposing the physical three-parameter/two-result tuple would test dead
    syntax rather than availability. Every remaining initial name must still
    be bound before sampling, and any final updates must follow the complete
    builder and use a simultaneous assignment when they share old operands.

    The enclosing-diamond fixture really stores both final cursors. For that
    fixture both updates and their downstream uses remain mandatory. -/
private def sourceCursorBindings (text : String) (s : MemoryByteLoops.Summary)
    (direct : Bool) : IO Unit := do
  let lines := (text.splitOn "\n").map (·.trimAscii.toString)
  let indices := List.range lines.length
  let loop := lines.findIdx (·.startsWith s!"for (i{s.header} = ")
  let close := loop+1+(lines.drop (loop+1)).findIdx (· == "}")
  -- The initial key can be used directly by SLOAD. Its deleted pure alias
  -- cannot be the availability anchor: inspect the actual source read inside
  -- the builder, while requiring header bindings before the loop itself.
  let source := loop+1+(lines.drop (loop+1)).findIdx
    (·.contains "evm.sload(add256(")
  check (loop < source && source < close && close < lines.length)
    "source-order cursor check could not locate the complete byte builder"
  let lhs := fun (line : String) => (line.splitOn " = ").headD ""
  let assignments := fun (name : String) => indices.filter fun i =>
    let line := lines[i]?.getD ""
    line.contains " = " && (lhs line).contains name
  let mut finalLines : List Nat := []
  for depth in [:s.exitStack.length] do
    let name := s!"in@{s.header}[{depth}]"
    if !text.contains name then continue
    let first :: updates := assignments name |
      throw (IO.userError "a retained loop-header parameter has no source-order binding")
    let initial := lines[first]?.getD ""
    let rhs := String.intercalate " = " ((initial.splitOn " = ").drop 1)
    check (first == lines.findIdx (·.contains name) && first < loop &&
      !rhs.contains s!"in@{s.header}[")
      "source-order capture or final value reads an unbound loop-entry parameter"
    check (updates.all (close < ·) && updates.length ≤ 1 &&
      (s.changedDepths.contains depth || updates.isEmpty))
      "a retained cursor was updated before byte production or an unchanged parameter was overwritten"
    finalLines := finalLines ++ updates
  check (finalLines.eraseDups.length ≤ 1)
    "final cursor assignments lost their simultaneous old-entry semantics"
  if direct then
    check ((lines[source]?.getD "").contains s!"evm.sload(add256(7, i{s.header}))")
      "the reduced direct builder lost its actual initial storage key"
  else
    check (s.changedDepths == [0,1])
      "the enclosing diamond lost one of its two stored final cursors"
    for depth in s.changedDepths do
      let name := s!"in@{s.header}[{depth}]"
      let [_,final] := assignments name |
        throw (IO.userError "the enclosing join lost a required final cursor definition")
      let downstream := lines.drop (final+1)
      -- The diamond stores the final destination at slot 12 and the final
      -- source at slot 13. An edge mentioning the old name is insufficient:
      -- follow the joining phi to the actual SSTORE consumer of each result.
      let slot := if depth == 0 then "0xc" else "0xd"
      let stored := fun (value : String) =>
        downstream.contains s!"evm.sstore({slot}, {value})"
      check (stored name || downstream.any (fun line =>
        line.contains " = phi(" &&
        (String.intercalate " = " ((line.splitOn " = ").drop 1)).contains name &&
        stored (lhs line)))
        "the enclosing join no longer stores its required final cursor"

/-- The original header/exit stacks have distinct SSA names. Replacing its
    memory recurrence with a byte builder must still bind every needed entry
    value and final cursor in both reading orders, including an enclosing
    diamond whose two stored final results cannot be discarded. -/
private def rendererBindingsFor (f : Fixture) (direct : Bool) : IO Unit := do
  let p := decompile fullTrace f.code
  let found := summaries p
  check (found.size == 1) "renderer fixture lost its checked post-loop shape"
  let s := found[0]!
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  let content := MemoryBytes.analyze p.layout p.source p.sourceSSA ranges
  check (content.loops.contains s.header && content.consumers.contains (f.sites.getD "return" 0))
    "post-test loop shape did not reach its actual byte consumer"
  let mode := p.memoryMode.forBody p.executable
  let buffers := MemoryBuffer.analyze p.layout p.source p.sourceSSA ranges
  let display := MemoryPresentation.build p.source p.sourceSSA mode ranges buffers content
  let flow := display.flow p.source p.sourceSSA mode p.valueFlow
  let image := Graph.index p.source (p.sourceSSA.map (·.instruction)).toList
  let some block := image.blocks.find? (·.nextPC == s.exitPC) |
    throw (IO.userError "renderer fixture has no original exit stack")
  let updated := s.changedDepths.filterMap fun d => match block.exitStack.peek d with
    | .word pc => some pc
    | _ => none
  check (updated.length == 2) "renderer fixture lost its two single-step ADD producers"
  for (text,sourceOrder) in [
      (renderRegion p.layout p.sourceSSA mode flow ranges (some (display,flow)),false),
      (renderSourceRegion p.layout p.sourceSSA false mode flow ranges (some (display,flow)),true)] do
    Regression.ByteLoops.checkBuilder text s.header (s.sourceKind == .storage) sourceOrder
    check (text.contains s!"bytes{s.header} = empty" && !text.contains "for (;;) {" &&
      updated.all (fun pc => !text.contains s!"v{pc}"))
      "byte builder retained deleted ADD producers or lost its accumulated bytes"
    check (!text.contains s!"phi(@{s.backPC}:")
      "collapsed exit still refers to the deleted backedge's phi arm"
    if sourceOrder then
      sourceCursorBindings text s direct
      check (!text.contains s!"in@{s.exitPC}[")
        "post-loop exit retained an unbound block parameter from the removed backedge"

private def rendererBindings : IO Unit := do
  rendererBindingsFor (fixture {limitMask := some 63,returnOutput := true}) true
  rendererBindingsFor nestedFixture false

def run (entry : Invocation) : IO Unit := do
  shapesAndExecution entry
  refuses
  wrappedCopies
  rendererBindings

end Regression.BytePostLoops
