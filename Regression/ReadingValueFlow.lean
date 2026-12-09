import Regression.ByteContent
import Regression.MemorySSA
import Regression.Stackless

namespace Regression.ReadingValueFlow

open Decompiler EvmSemantics EVM IR

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def program (hex : String) := decompile fullTrace (Hex.hexToBytes hex)

private def view (p : Program) : Projection.View :=
  let prepared := prepareReading p
  Projection.build p.layout p.sourceSSA (mode := p.memoryMode.forBody p.executable)
    (flow := p.valueFlow) (ranges := prepared.program.memoryRanges) (display := prepared.display)

private def both (p : Program) : List String :=
  let prepared := prepareReading p
  [prepared.render,prepared.renderSourceOrder]

private def viewWithConservativeExport (p : Program) (pc : Nat) : Projection.View :=
  let prepared := prepareReading p
  let display := prepared.display.map fun (plan,flow) =>
    (plan,{flow with liveOut := flow.liveOut.insert pc})
  Projection.build p.layout p.sourceSSA (mode := p.memoryMode.forBody p.executable)
    (flow := p.valueFlow) (ranges := prepared.program.memoryRanges) (display := display)

/-- After capture forwarding, the RETURN owns the actual read. Neither the
    old MSTORE nor its now-dead capture may keep a pure alias or duplicate the
    source sample. Repeated operands still contribute separate real uses. -/
private def pureCapture (entry : Invocation) : IO Unit := do
  let p := program "5f3560ff165f526001601ff3"
  let v := view p
  check (v.flow.localUses.getD 4 0 == 0 && v.flow.localUses.getD 1 0 == 1 &&
    v.flow.localConsumer[1]? == some 11 && v.readingDeadCaptures.contains 6)
    "a byte capture counted the original store RHS twice or pinned a pure producer"
  -- Original source inputs remain available as provenance. Final demand is
  -- instead computed from the forwarded RETURN, including its one sample.
  check (v.finalizeReport.status == .closed &&
    v.sourceOperationInputs.getD 6 [] == [.word 4] &&
    v.captureInputs 6 == some [.word 1] && v.flow.operationInputs.getD 6 [] == [] &&
    v.flow.operationInputs.getD 11 [] == [.word 1] &&
    v.uses.getD (.word 4) 0 == 0 && v.uses.getD (.word 1) 0 == 1)
    "reading demand or sampling reconstructed physical uses after byte projection"
  for text in both p do
    check (!text.contains "v4 = " && !text.contains "bytes6" &&
      text.contains "return_bytes(pad_slice(be32((evm.calldataload(0) & 0xff)), 0x1f, 1))" &&
      (text.splitOn "evm.calldataload(0)").length == 2)
      "a single-use pure byte producer was not forwarded to its actual consumer"
  for word in ([0,1,255,256,0x1234] : List UInt256) do
    let input := {entry with environment := {entry.environment with calldata := be32 word}}
    Regression.Stackless.compare p.executable input
    let result ← Regression.MemorySSA.execute p input
    check (result.world.hReturn == (be32 (UInt256.land word 255)).extract 31 32)
      "pure byte capture changed its partial returned contents"
  -- In contrast, ADD(x,x) really consumes x twice. Removing every duplicate
  -- from a use list would wrongly permit two re-evaluations of this SLOAD.
  let twice := program "5f5480015f526001601ff3"
  let v := view twice
  check (v.flow.localUses.getD 1 0 == 2 && !v.flow.single.contains 1)
    "supplemental-use cleanup erased actual repeated operands"
  for text in both twice do
    check (text.contains "v1 = evm.sload(0)" && text.contains "(v1 + v1)" &&
      (text.splitOn "evm.sload(0)").length == 2)
      "a repeated sampled operand was re-evaluated or lost"
  let account := {Account.empty with code := twice.source,storage := Account.empty.storage.set 0 42}
  let input := {entry with accounts := entry.accounts.set entry.environment.address account}
  Regression.Stackless.compare twice.executable input
  check ((← Regression.MemorySSA.execute twice input).world.hReturn == ⟨#[84]⟩)
    "repeated operands did not both contribute their sampled value"
  -- The second mask is already a canonical copy of the first. Byte uses
  -- still carry the original source PC, so normalize both sides before
  -- merging the ordinary store dependency with its recovered capture.
  let alias := program "5f3560ff1660ff165f526001601ff3"
  let v := view alias
  check (v.flow.copies[7]? == some (.word 4) && v.flow.localUses.getD 4 0 == 0 &&
    v.flow.localUses.getD 7 0 == 0 && v.flow.localUses.getD 1 0 == 1 &&
    v.flow.localConsumer[1]? == some 14 && v.readingDeadCaptures.contains 9)
    "a captured copy alias was counted as a separate producer"
  for text in both alias do
    check (!text.contains "v7 = " && !text.contains "v4 = " && !text.contains "bytes9" &&
      text.contains "return_bytes(pad_slice(be32((evm.calldataload(0) & 0xff)), 0x1f, 1))" &&
      (text.splitOn "evm.calldataload(0)").length == 2)
      "a canonical copy in a byte capture retained a redundant scalar binding"

/-- Dataflow is recomputed for the emitted byte operations. Removed memory
    addresses cannot keep dead arithmetic alive, but repeated byte-query
    fields and independent CALL output fields remain separate consumers. -/
private def rewrittenInputs (entry : Invocation) : IO Unit := do
  let sliced := program "602a5f525f355f01808060805e6080f3"
  let v := view sliced
  check (v.memoryDisplay.content.captures.contains 12 &&
    v.memoryDisplay.omitInputs 12 0x5e == [0,1,2] &&
    v.flow.dead.contains 7 && v.flow.localUses.getD 5 0 ≥ 2 && !v.flow.single.contains 5)
    "a replaced MCOPY retained its old address alias or deduplicated slice(x,x)"
  for text in both sliced do
    check (!text.contains "v7 = " && text.contains "v5 = evm.calldataload(0)" &&
      (text.splitOn "evm.calldataload(0)").length == 2)
      "a repeated recovered slice parameter was duplicated or kept an obsolete alias"
  for n in ([0,1,7,31,32,33] : List Nat) do
    let input := {entry with environment := {entry.environment with calldata := be32 (UInt256.ofNat n)}}
    Regression.Stackless.compare sliced.executable input
    check ((← Regression.MemorySSA.execute sliced input).world.hReturn ==
      MachineState.readPadded (be32 42) n n)
      "the recovered slice(x,x) changed its source offset or length"
  let call := program "602a5f5260015f3560018161432161fffffa5000"
  let v := view call
  check (v.memoryDisplay.content.consumers.contains 17 &&
    v.memoryDisplay.omitInputs 17 0xfa == [2,3] && v.flow.localUses.getD 7 0 == 2)
    "CALL input bytes and output offset were merged into one scalar use"
  for text in both call do
    check (text.contains "v7 = evm.calldataload(0)" && text.contains "output_offset=v7" &&
      (text.splitOn "evm.calldataload(0)").length == 2)
      "an independent CALL output operand was dropped or evaluated twice"
  let child := {Account.empty with code := Hex.hexToBytes "607f5f5360015ff3"}
  for offset in ([0,7,31,64] : List Nat) do
    let input := {entry with
      accounts := entry.accounts.set 0x4321 child
      environment := {entry.environment with calldata := be32 (UInt256.ofNat offset)}}
    Regression.Stackless.compare call.executable input
    check ((← Regression.ByteContent.inspect call v.memoryDisplay.content input) > 0)
      "the byte-valued CALL input was not checked against its physical memory window"
    check (((← Regression.MemorySSA.execute call input).world.memory[offset]?).getD 0 == 127)
      "CALL no longer wrote to its independently retained output offset"
  -- EXTCODECOPY's source address belongs to code_at(...), not Value.exprs.
  -- Dropping all original operands would silently erase that dependency.
  let external := program "60015f5f5f353c60015ff3"
  let v := view external
  check (v.memoryDisplay.content.captures.contains 6 &&
    v.memoryDisplay.omitInputs 6 0x3c == [1] && v.flow.localUses.getD 5 0 == 1)
    "hidden EXTCODECOPY discarded its implicit external source address"
  for text in both external do
    check (text.contains "code_at(evm.calldataload(0))")
      "the external byte source lost the operand of code_at"
  let input := {entry with
    accounts := entry.accounts.set 0x4321 child
    environment := {entry.environment with calldata := be32 0x4321}}
  Regression.Stackless.compare external.executable input
  check ((← Regression.MemorySSA.execute external input).world.hReturn == ⟨#[0x60]⟩)
    "external source-address recovery selected the wrong account's code"
  let visibleExternal := program "60205f5f5f353c60205f60015f61432161fffffa5060205ff3"
  let externalView := view visibleExternal
  check (externalView.memoryDisplay.memory.contains 6 &&
    externalView.memoryDisplay.content.captures.contains 6 &&
    externalView.flow.localUses.getD 5 0 == 2)
    "a visible EXTCODECOPY lost the byte snapshot's implicit address use"
  for text in both visibleExternal do
    check (text.contains "code_at(v5)" && text.contains "v5 = evm.calldataload(0)" &&
      (text.splitOn "evm.calldataload(0)").length == 2)
      "a visible external copy evaluated its implicit source address twice"
  -- A visible CODECOPY and its saved byte snapshot each use the source
  -- offset. They share a source checkpoint but are distinct printed uses.
  let visible := program "60205f355f3960205f60015f61432161fffffa5060205ff3"
  let v := view visible
  check (v.memoryDisplay.memory.contains 5 && v.memoryDisplay.content.captures.contains 5 &&
    v.flow.localUses.getD 3 0 == 2)
    "a visible source copy's arguments were merged with its independent byte snapshot"
  for text in both visible do
    check (text.contains "v3 = evm.calldataload(0)" &&
      (text.splitOn "evm.calldataload(0)").length == 2)
      "a visible source copy evaluated a scalar sample twice"
  let emptyChild := {Account.empty with code := Hex.hexToBytes "5f5ff3"}
  for offset in ([0,1,5] : List Nat) do
    let input := {entry with
      accounts := entry.accounts.set 0x4321 emptyChild
      environment := {entry.environment with calldata := be32 (UInt256.ofNat offset)}}
    Regression.Stackless.compare visible.executable input
    check ((← Regression.MemorySSA.execute visible input).world.hReturn ==
      MachineState.readPadded visible.source offset 32)
      "a short child return discarded the visible source copy's old bytes"

/-- A conservative interface can still carry a word after the rewritten
    operation graph stops using it. A later rendering round may demand that
    entry slot; its original producer and pure dependencies must still have
    either an expression or a visible source binding. This is separate from
    retaining an obsolete, purely local memory address. -/
private def interfaceProducers (entry : Invocation) : IO Unit := do
  let p := program "5f356001016008565b5000"
  let v := view p
  check (p.valueFlow.dead.contains 4 &&
    (v.values.contains 4 || v.locals.contains 4) && !v.flow.dead.contains 1)
    "a conservatively exported address lost its pure expression or CALLDATALOAD source"
  let params : Std.HashSet BlockArguments.Parameter :=
    ({} : Std.HashSet BlockArguments.Parameter).insert ⟨.block 8,0⟩
  let later := (v.demandArguments params).getD v
  let argument := (later.atEdge 8 (some 7)).arguments[0]?
  check (argument.isSome &&
    (argument != some (.ref (.word 4)) || later.locals.contains 4))
    "a later block-interface demand referenced an omitted scalar producer"
  let source := v.rows[1]?
  check (source.any fun row => (Projection.instruction v row).isSome)
    "an interface expression kept a name for a deleted immutable sample"
  Regression.Stackless.compare p.executable entry
  -- CALLDATALOAD itself can be the exported word; it is immutable but is not
  -- one of Projection.pureWord's arithmetic operators.
  let direct := program "5f356005565b5000"
  let v := view direct
  check (direct.valueFlow.dead.contains 1 &&
    (v.rows[1]?.bind (Projection.instruction v)).isSome)
    "an exported immutable sample was omitted from a retained interface"
  Regression.Stackless.compare direct.executable entry
  -- Retaining a formerly dead interface also adds uses of its inputs. The
  -- older single-use fact cannot authorize re-running this SLOAD after the
  -- intervening SSTORE merely to reconstruct the carried address.
  let sampled := program "5f54806001015f556020015b602a905200"
  let v := view sampled
  check (!v.flow.single.contains 1 && v.flow.captured.contains 1)
    "reviving an interface reused stale single-use metadata for its sampled leaf"
  for text in both sampled do
    check ((text.splitOn "evm.sload(0)").length == 2 &&
      text.contains "v1 = evm.sload(0)")
      "a restored interface re-sampled an SLOAD after a storage change"
  let account := {Account.empty with code := sampled.source,storage := Account.empty.storage.set 0 42}
  let input := {entry with accounts := entry.accounts.set entry.environment.address account}
  Regression.Stackless.compare sampled.executable input

/-- A captured byte value keeps the earlier SLOAD even after an SSTORE.
    Pure-RHS inlining is not permission to re-run its effectful leaves at a
    later byte consumer. Validate the actual returned bytes as well as text. -/
private def effectfulCapture (entry : Invocation) : IO Unit := do
  let p := program "5f545f5260095f556001601ff3"
  for text in both p do
    check (((text.splitOn "evm.sstore(0, 9)").head?.getD "").contains "v1 = evm.sload(0)" &&
      text.contains "evm.sstore(0, 9)" &&
      text.contains "return_bytes(pad_slice(be32(v1), 0x1f, 1))" &&
      (text.splitOn "evm.sload(0)").length == 2)
      "byte capture moved an SLOAD sample past an SSTORE"
  let account := {Account.empty with code := p.source,storage := Account.empty.storage.set 0 42}
  let input := {entry with accounts := entry.accounts.set entry.environment.address account}
  Regression.Stackless.compare p.executable input
  let result ← Regression.MemorySSA.execute p input
  check (result.world.hReturn == ⟨#[42]⟩ &&
    (result.world.accountMap entry.environment.address).storage 0 == 9)
    "captured bytes did not retain the value from before the storage write"
  let copied := program "5f545f525f515f5260095f556001601ff3"
  check ((view copied).flow.captured.contains 1)
    "a captured MLOAD alias lost its canonical SLOAD sampling constraint"
  for text in both copied do
    check (text.contains "v1 = evm.sload(0)" &&
      (text.splitOn "evm.sload(0)").length == 2)
      "canonicalizing a captured alias re-evaluated its effectful source"
  Regression.Stackless.compare copied.executable input
  check ((← Regression.MemorySSA.execute copied input).world.hReturn == ⟨#[42]⟩)
    "an MLOAD copy alias read the post-SSTORE value"
  -- The partial CALL input can use the immutable value directly, while its
  -- possibly short output keeps the physical MSTORE observable. That store
  -- is not a reason to retain an unread byte alias or an encode/decode pair.
  let atomic := program "602a5f5260205f60015f61432161fffffa5060205ff3"
  for text in both atomic do
    check (text.contains "mstore(0, 0x2a)" && !text.contains "bytes3" &&
      text.contains "input_data=pad_slice(be32(0x2a), 0, 1)" &&
      text.contains "return_bytes(memory[0, length=0x20])")
      "an atomic physical store retained an unread byte capture or lost its memory effect"
  let emptyChild := {Account.empty with code := Hex.hexToBytes "5f5ff3"}
  let atomicInput := {entry with accounts := entry.accounts.set 0x4321 emptyChild}
  Regression.Stackless.compare atomic.executable atomicInput
  check ((← Regression.MemorySSA.execute atomic atomicInput).world.hReturn == be32 42)
    "a short child output discarded the original atomic store"
  -- The physical store and CALL input share the original RETURNDATASIZE
  -- sample after ADD(0, x) disappears. Neither may sample it a second time;
  -- an unread byte encoding is not another consumer of that word.
  let sampled := program "3d5f015f5260205f60015f61432161fffffa5060205ff3"
  for text in both sampled do
    check (((text.splitOn "mstore(0, v0)").head?.getD "").contains "v0 = evm.returndatasize()" &&
      text.contains "mstore(0, v0)" && !text.contains "bytes4" &&
      text.contains "input_data=pad_slice(be32(v0), 0, 1)" &&
      (text.splitOn "evm.returndatasize()").length == 2)
      "an atomic raw store printed a second evaluation of its inlined byte sample"
  Regression.Stackless.compare sampled.executable atomicInput

/-- Check a published storage identity against the storage value at the
    actual SLOAD checkpoint. Earlier samples are recorded by occurrence;
    comparing only final execution of the unchanged HIR would not exercise
    the new reading aliases themselves. These fixtures use either a literal
    or an earlier SLOAD sample as the alias source. -/
private def checkStorageAliases (p : Program) (v : Projection.View) (input : Invocation)
    (expectedChecks : Nat) : IO Activation := do
  let samples ← IO.mkRef ({} : Std.HashMap Nat UInt256)
  let checked ← IO.mkRef 0
  let result ← Regression.MemorySSA.execute p input (visit := fun actual => do
    let state := actual.observe
    if !state.callStack.isEmpty || state.executionEnv.code != p.source || state.halt != .Running then return
    let pc := state.pc.toNat
    if p.source[pc]? != some 0x54 then return
    let slot := state.stack.headD 0
    let value := (state.accountMap state.executionEnv.address).storage slot
    if let some alias := v.memoryDisplay.content.scalarAliases[pc]? then
      let previous ← samples.get
      let expected := match alias with
        | .lit word => some word
        | .ref (.word producer) => previous[producer]?
        | _ => none
      check (expected == some value) s!"storage alias at {pc} reused a different sampled value"
      checked.modify (· + 1)
    samples.modify (·.insert pc value))
  check ((← checked.get) == expectedChecks) "storage alias checkpoint coverage was incomplete"
  return result

private def storageSampleAliases (entry : Invocation) : IO Unit := do
  -- Equal storage versions may share an earlier SLOAD sample, including
  -- across an unrelated SSTORE. The source must stay named at its original
  -- checkpoint when both the arithmetic and a later alias consume it.
  for hex in ["5f545f54015f5260205ff3", "5f5460096001555f54015f5260205ff3"] do
    let p := program hex
    let v := view p
    let loads := p.sourceSSA.toList.filter fun line => line.instruction.opcode == 0x54
    let [firstLine,secondLine] := loads | throw (IO.userError "storage alias fixture has the wrong samples")
    let first := firstLine.pc
    let second := secondLine.pc
    check (v.memoryDisplay.content.scalarAliases[second]? == some (.ref (.word first)) &&
      v.flow.copies[second]? == some (.word first) && !v.flow.single.contains first)
      "a repeated SLOAD identity was not connected to the shared sampled producer"
    for text in both p do
      check ((text.splitOn "evm.sload(0)").length == 2 &&
        text.contains s!"v{first} = evm.sload(0)" && !text.contains s!"v{second} = ")
        "reusing a storage sample re-read state or left a redundant sample alias"
    let account := {Account.empty with code := p.source,storage := Account.empty.storage.set 0 42}
    let input := {entry with accounts := entry.accounts.set entry.environment.address account}
    let result ← checkStorageAliases p v input 1
    check (result.world.hReturn == be32 84) "reused storage samples did not reach both arithmetic operands"
  -- A write to the same slot invalidates the old sample. Forwarding its new
  -- literal is permitted, but naming the old SLOAD would produce 84 here.
  let overwritten := program "5f5460095f555f54015f5260205ff3"
  let v := view overwritten
  check (v.memoryDisplay.content.scalarAliases[7]? == some (.lit 9) &&
    !v.flow.copies.contains 7 && v.flow.operationInputs.getD 7 [] == [])
    "a known storage write retained an old sample identity or obsolete slot operands"
  let account := {Account.empty with code := overwritten.source,storage := Account.empty.storage.set 0 42}
  let input := {entry with accounts := entry.accounts.set entry.environment.address account}
  check ((← checkStorageAliases overwritten v input 1).world.hReturn == be32 51)
    "a folded SLOAD used the value from before its same-slot write"
  -- A delegated call mutates caller storage. Its return is a storage
  -- version barrier even when both reads use the same constant key.
  let called := program "5f545f5f5f5f61432161fffff4505f54015f5260205ff3"
  let v := view called
  let loads := called.sourceSSA.toList.filter fun line => line.instruction.opcode == 0x54
  let [_,second] := loads | throw (IO.userError "delegated fixture has the wrong storage samples")
  check (!v.memoryDisplay.content.scalarAliases.contains second.pc)
    "a storage identity crossed a mutating call"
  for text in both called do
    check ((text.splitOn "evm.sload(0)").length == 3)
      "the pre-call and post-call SLOAD samples were conflated"
  let child := {Account.empty with code := Hex.hexToBytes "60095f5500"}
  let caller := {Account.empty with code := called.source,storage := Account.empty.storage.set 0 42}
  let input := {entry with accounts := (entry.accounts.set entry.environment.address caller).set 0x4321 child}
  check ((← checkStorageAliases called v input 0).world.hReturn == be32 51)
    "a delegated storage mutation did not invalidate the earlier sample"

private def gasSampling (entry : Invocation) : IO Unit := do
  let adjacent := program "5f5f5f5f6143215afa00"
  check ((view adjacent).inlineSamples.contains 7 && !adjacent.valueFlow.single.contains 7)
    "adjacent GAS formatting changed execution metadata or missed the direct consumer"
  for text in both adjacent do
    check (!text.contains "v7 = " && text.contains "gas=evm.gas()")
      "physically adjacent single-use GAS was not printed in its CALL argument"
  Regression.Stackless.compare adjacent.executable entry
  -- The intervening PUSH/POP are invisible in the reading view, but still
  -- cost gas. Printed adjacency therefore cannot justify this substitution.
  let separated := program "5f5f5f5f6143215a5f50fa00"
  check (!(view separated).inlineSamples.contains 7)
    "GAS moved across invisible metered source instructions"
  for text in both separated do
    check (text.contains "v7 = evm.gas()" && text.contains "gas=v7")
      "a delayed GAS sample lost its source binding"
  Regression.Stackless.compare separated.executable entry
  -- Following a pure expression to its final use is required too: GAS is
  -- adjacent to ADD here, but ADD itself is printed inside the later CALL.
  let arithmetic := program "5f5f5f5f61432160015a01fa00"
  check (!(view arithmetic).inlineSamples.contains 9)
    "GAS crossed a metered arithmetic instruction through a single-use chain"
  check ((render arithmetic).contains "v9 = evm.gas()")
    "a transitive GAS use lost its original sample"
  Regression.Stackless.compare arithmetic.executable entry
  -- A pure ADD exported to the next block can inline through `edgeSingle`
  -- without a DefUse.single edge. That second substitution path must not
  -- carry an adjacent GAS across the ADD/PUSH/JUMP sequence either.
  let edge := program "60015a016007565b5f5500"
  check (!(view edge).inlineSamples.contains 2)
    "GAS crossed a block edge through an exported pure consumer"
  for text in both edge do
    check (text.contains "v2 = evm.gas()")
      "an edge-inlined expression lost the original GAS binding"
  Regression.Stackless.compare edge.executable entry
  let multiple := program "5a805f5560015500"
  check (!(view multiple).inlineSamples.contains 0 &&
    ((render multiple).splitOn "evm.gas()").length == 2)
    "a multiply-used GAS sample was duplicated"
  Regression.Stackless.compare multiple.executable entry

private def returnDataSampling (entry : Invocation) : IO Unit := do
  for hex in ["3d5f5500","3d6001015f5500"] do
    let p := program hex
    check ((view p).inlineSamples.contains 0 && !p.valueFlow.single.contains 0)
      "same-block RETURNDATASIZE did not reach its final pure consumer"
    for text in both p do
      check (!text.contains "v0 = " && text.contains "evm.returndatasize()")
        "a single-use stable return-data size retained an unnecessary scalar name"
    Regression.Stackless.compare p.executable entry
  -- Every instruction family that replaces return data is a barrier. These
  -- are generic opcode fixtures; no contract selector, PC or address is
  -- used by the optimizer to recognize them.
  for call in ["5f5f5f5f5f61432161fffff1", "5f5f5f5f5f61432161fffff2",
      "5f5f5f5f61432161fffff4", "5f5f5f5f61432161fffffa",
      "5f5f5ff0", "5f5f5f5ff5"] do
    for beforeCall in ["3d","3d600101"] do
      let p := program (beforeCall ++ call ++ "505f5500")
      check (!(view p).inlineSamples.contains 0 && (render p).contains "v0 = evm.returndatasize()")
        "a return-data size crossed CALL/CREATE directly or through an inline expression"
  let crossed := program "3d5f5f5f5f61432161fffffa503d5f5560015500"
  let child := {Account.empty with code := Hex.hexToBytes "607f5f5360015ff3"}
  let input := {entry with accounts := entry.accounts.set 0x4321 child}
  Regression.Stackless.compare crossed.executable input
  let result ← Regression.MemorySSA.execute crossed input
  let storage := (result.world.accountMap entry.environment.address).storage
  check (storage 0 == 1 && storage 1 == 0 && (render crossed).contains "v0 = evm.returndatasize()")
    "return-data samples from before and after the child call were conflated"
  for hex in ["3d6004565b5f5500","3d805f5560015500"] do
    let p := program hex
    check (!(view p).inlineSamples.contains 0 && (render p).contains "v0 = evm.returndatasize()")
      "a return-data size crossed a CFG edge or was duplicated at multiple consumers"
    Regression.Stackless.compare p.executable entry
  -- Large-program def-use fallback can conservatively mark every outgoing
  -- stack slot live. Recover the simple discard-on-both-arms fact using
  -- literal source edges, without trusting any candidate jump-target list.
  let discarded := program "3d6020811015600c575f80fd5b5000"
  check ((viewWithConservativeExport discarded 0).inlineSamples.contains 0)
    "a bounds-guard spare popped on success and unused by REVERT remained falsely live"
  for continuation in ["5b5f5500", "5b5f355600"] do
    let stillLive := program ("3d6020811015600c575f80fd" ++ continuation)
    check (!(viewWithConservativeExport stillLive 0).inlineSamples.contains 0)
      "a later real use or an unknown successor was mistaken for a discarded stack spare"
  Regression.Stackless.compare discarded.executable entry
  let edge := program "3d6001016007565b5f5f5f5f61432161fffffa505f5500"
  check (!(view edge).inlineSamples.contains 0)
    "RETURNDATASIZE crossed a block edge through an exported pure consumer"
  for text in both edge do
    check (text.contains "v0 = evm.returndatasize()")
      "an edge-inlined return-data expression lost its original binding"
  Regression.Stackless.compare edge.executable input

/-- Preserve the exact public examples after combining byte recovery with
    caller-specific bindings, while retaining symbolic parameters in the
    source-order view's shared helper. These source PCs identify regression
    evidence; no optimization or analysis rule depends on an address or PC. -/
private def routerConsumers : IO Unit := do
  let raw ← IO.FS.readFile "Tests/Fixtures/router02.hex"
  let p := program raw.trimAscii.toString
  let prepared := prepareReading p
  let structured := prepared.render
  let sourceOrder := prepared.renderSourceOrder
  check (structured.contains "bytes20278 = be32(v3374)" &&
    structured.contains "bytes20286 = be32(0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2)")
    "Router caller bindings failed to propagate the masked argument or the constant"
  -- The shared helper has multiple incoming callers. Its masked inputs cannot
  -- become one caller's v3374/WETH pair: source-order rendering must keep those
  -- inputs symbolic, including any byte-local binding that freezes a block
  -- input before the bytes are used in a later block.
  -- Scalar normalization may commute AND. Both spellings must still use the
  -- same shared helper input, rather than a caller-specific replacement.
  let masked (input : String) :=
    sourceOrder.contains ("(0xffffffffffffffffffffffffffffffffffffffff & " ++ input ++ ")") ||
    sourceOrder.contains ("(" ++ input ++ " & 0xffffffffffffffffffffffffffffffffffffffff)")
  check (masked "in@20210[5]" && masked "in@20210[4]" &&
    !sourceOrder.contains "bytes20278 = be32(v3374)" &&
    !sourceOrder.contains "bytes20286 = be32(0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2)")
    "Router shared helper lost its symbolic masked inputs or acquired one caller's constants"
  for text in [structured,sourceOrder] do
    check (!text.contains "v20273 = " && !text.contains "v20281 = ")
      "Router byte captures retained a redundant scalar mask alias"
    check (!text.contains "v20372 = " && text.contains "gas=evm.gas()" &&
      !text.contains "v20398 = " && text.contains "require(evm.returndatasize() >= 0x20")
      "Router direct GAS or same-block return-data guard retained its scalar temporary"

def run (entry : Invocation) (realContracts : Bool := true) : IO Unit := do
  pureCapture entry
  rewrittenInputs entry
  interfaceProducers entry
  effectfulCapture entry
  storageSampleAliases entry
  gasSampling entry
  returnDataSampling entry
  if realContracts then routerConsumers

end Regression.ReadingValueFlow
