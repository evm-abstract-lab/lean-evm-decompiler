import Regression.MemorySSA
import Regression.ByteContent
import Decompiler.Memory.Presentation

namespace Regression.MemoryPresentation
open Decompiler EvmSemantics EVM IR

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def program (hex : String) := decompile fullTrace (Hex.hexToBytes hex)

private def contentPlan (p : Program) : MemoryBytes.FlowPlan :=
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  MemoryBytes.analyze p.layout p.source p.sourceSSA ranges

private def unambiguous (text : String) :=
  !text.contains "word@" && !text.contains "bytes@" && !text.contains "cell[" &&
  !text.contains "word_at(" && !text.contains "otherwise = memory"

/-- A multiline immutable byte window is bound before its consumer. Check that the
    consumer uses that exact result, rather than requiring the former inline
    spelling or accepting an unrelated generator somewhere in the listing. -/
private def usesGenerated (text consumer : String) : Bool :=
  (text.splitOn "\n").any fun line =>
    match line.trimAscii.toString.splitOn " = overlay_slice(" with
    | [name,_] => !name.isEmpty && text.contains (consumer ++ "(" ++ name ++ ")")
    | _ => false

private def partialWrite (entry : Invocation) : IO Unit := do
  -- The final byte is overwritten. The exact byte-content domain now joins
  -- the old 31-byte prefix with the new byte, each captured at its write.
  let p := program "602a5f5260aa601f535f5100"
  -- A final unused MLOAD is intentionally absent from the reading view.
  -- Keep its physical execution check, and exercise presentation with the
  -- same read consumed by SSTORE instead of requiring a dead binding.
  let observed := program "602a5f5260aa601f535f5160015500"
  let text := render observed
  check (text.contains "v10 = decode32((pad_slice(be32(0x2a), 0, 0x1f) ++ byte(0xaa)))" &&
    text.contains "evm.sstore(1, v10)" &&
    !text.contains "bytes3 = " && !text.contains "bytes8 = " &&
    !text.contains "mstore(" && !text.contains "mstore8(" && !text.contains "mload(" && unambiguous text)
    "partial write did not use its exact captured prefix and overwritten byte"
  check ((← Regression.MemorySSA.execute p entry).values.observe == [170])
    "partial-write display regression changed execution"
  check (((← Regression.MemorySSA.execute observed entry).world.accountMap
      entry.environment.address).storage 1 == 170)
    "the displayed partial word did not reach its observable consumer"

private def unknownAlias (entry : Invocation) : IO Unit := do
  -- The second address is unknown, but every possible old byte is known:
  -- fresh-frame zeroes followed by these two captured writes. A pure byte
  -- selection handles both full and partial aliasing without reading RAM.
  let p := program "602a60605260095f355260605100"
  let plan := contentPlan p
  let observed := program "602a60605260095f355260605160015500"
  let text := render observed
  check (plan.closed && plan.loads.contains 12 && usesGenerated text "v12 = decode32" &&
    text.contains "data=bytes9" && text.contains "data=bytes4" &&
    text.contains "evm.sstore(1, v12)" &&
    !text.contains "mstore(" && !text.contains "mload(" && unambiguous text)
    "a dynamic alias lost its exact immutable byte selection"
  for offset in ([0,64,65,95,96,97,127,128,160] : List Nat) do
    let input := {entry with environment :=
      {entry.environment with calldata := be32 (UInt256.ofNat offset)}}
    check ((← Regression.ByteContent.inspect p plan input) == 1)
      "the dynamic-alias byte expression was not checked at its real memory read"
  for (offset,expected) in [(96,9),(128,42)] do
    let input := {entry with environment := {entry.environment with calldata := be32 offset}}
    check ((← Regression.MemorySSA.execute p input).values.observe == [expected])
      "unknown-alias execution lost the selected write"
    check (((← Regression.MemorySSA.execute observed input).world.accountMap
        entry.environment.address).storage 1 == expected)
      "the displayed alias selection did not reach its observable consumer"

private def independentFields (entry : Invocation) : IO Unit := do
  -- The partial field has an exact byte expression. The disjoint constant
  -- reaches its own consumer directly; reading it does not require retaining
  -- the former mem64 / MLOAD alias chain or a dead scalar capture.
  let p := program "602a5f52600760405260aa601f535f5160405100"
  let observed := program "602a5f52600760405260aa601f535f5160405160015560025500"
  let prepared := prepareReading observed
  for text in [prepared.render,prepared.renderSourceOrder] do
    check (text.contains "v15 = decode32((pad_slice(be32(0x2a), 0, 0x1f) ++ byte(0xaa)))" &&
      text.contains "evm.sstore(1, 7)" && text.contains "evm.sstore(2, v15)" &&
      !text.contains "mem64" && !text.contains "v18 = " && !text.contains "v4" &&
      !text.contains "mload(" && !text.contains "mstore(" && !text.contains "mstore8(" && unambiguous text)
      "exact byte recovery lost either the partial field or the disjoint scalar value"
  check ((← Regression.MemorySSA.execute p entry).values.observe == [7,170])
    "independent memory regions changed execution"
  let state := (← Regression.MemorySSA.execute observed entry).world.accountMap entry.environment.address
  check (state.storage 1 == 7 && state.storage 2 == 170)
    "the displayed independent fields did not reach their separate consumers"

private def residualPayload (entry : Invocation) : IO Unit := do
  -- Dynamic size alone does not make the contents unknown: the word and the
  -- fresh zero suffix determine every returned byte, including size > 32.
  let p := program "5f355f525f516001556020355ff3"
  let plan := contentPlan p
  let text := render p
  check (plan.closed && plan.consumers.contains (p.source.size-1) &&
    !text.contains "mstore(" && !text.contains "mload(" && !text.contains "memory[" &&
    text.contains "evm.sstore(1," && usesGenerated text "return_bytes" && unambiguous text)
    "a dynamic byte consumer lost its known word and fresh zero suffix"
  for n in ([0,1,31,32,33,64] : List Nat) do
    let input := {entry with environment :=
      {entry.environment with calldata := be32 42 ++ be32 (UInt256.ofNat n)}}
    check ((← Regression.ByteContent.inspect p plan input) == 2)
      "dynamic return and its earlier word read were not both checked against EVM memory"
    check ((← Regression.MemorySSA.execute p input).world.hReturn ==
      MachineState.readPadded (be32 42) 0 n)
      "dynamic return did not preserve its known word and zero-padded suffix"
  -- An unknown child output contributes its immutable clipped prefix. The
  -- old word remains the background for a short result, while the earlier
  -- MLOAD still uses its already sampled value.
  let p := program "5f355f525f516001556001601f5f5f61432161fffffa506020355ff3"
  let plan := contentPlan p
  let text := render p
  check (plan.closed && plan.loads.contains 5 && plan.consumers.contains (p.source.size-1) &&
    !text.contains "mstore(" && !text.contains "mload(" &&
    !text.contains "output_offset=" && !text.contains "output_size=" &&
    text.contains "prefix(returndata" && text.contains "evm.sstore(1," &&
    usesGenerated text "return_bytes" && unambiguous text)
    "a call-output byte value lost its earlier sample or its short-result background"
  for (code,word) in [("5f5ff3",42),("607f5f5360015ff3",127)] do
    let child := {Account.empty with code := Hex.hexToBytes code}
    for n in ([32,64] : List Nat) do
      let input := {entry with
        accounts := entry.accounts.set 0x4321 child
        environment := {entry.environment with calldata := be32 42 ++ be32 (UInt256.ofNat n)}}
      check ((← Regression.ByteContent.inspect p plan input) > 0)
        "the earlier sampled read was not checked before the unknown call output"
      let result ← Regression.MemorySSA.execute p input
      check (result.world.hReturn == MachineState.readPadded (be32 word) 0 n &&
        (result.world.accountMap entry.environment.address).storage 1 == 42)
        "call output changed the earlier sample or discarded the unwritten suffix"

private def callOutput (entry : Invocation) : IO Unit := do
  -- The output window overlaps the last byte of the tracked word. The byte
  -- expression must combine the captured old word and the actual prefix.
  let p := program "60606040526001605f5f5f61432161fffffa5060405100"
  -- The original final read is dead in the reading view. Observe the same
  -- overlapping read with SSTORE, keeping the source execution check too.
  let observed := program "60606040526001605f5f5f61432161fffffa5060405160015500"
  let text := render observed
  check (!text.contains "mstore(" && !text.contains "mload(" &&
    text.contains "be32(0x60)" && text.contains "prefix(returndata" &&
    usesGenerated text "v21 = decode32" &&
    !text.contains "output_offset=" && !text.contains "output_size=" &&
    text.contains "evm.sstore(1, v21)" && unambiguous text)
    "call output alias lost the exact partial overwrite in the byte value"
  for (code,expected) in [("5f5ff3",96),("607f5f5360015ff3",127)] do
    let child := {Account.empty with code := Hex.hexToBytes code}
    let input := {entry with accounts := entry.accounts.set 0x4321 child}
    check ((← Regression.MemorySSA.execute p input).values.observe == [expected])
      "call output changed the retained source read or its unwritten prefix"
    check (((← Regression.MemorySSA.execute observed input).world.accountMap
        entry.environment.address).storage 1 == expected)
      "the observed call-output overlap did not reach its real consumer"

private def shortCallOutput (entry : Invocation) : IO Unit := do
  -- A capacity of 32 does not promise that CALL writes all 32 bytes. Keep
  -- the old bytes when the child returns nothing or just its first byte.
  let p := program "602a5f5260205f5f5f61432161fffffa5060205ff3"
  let text := render p
  check (text.contains "be32(0x2a)" && text.contains "prefix(returndata" &&
    usesGenerated text "return_bytes" && !text.contains "mstore(" &&
    !text.contains "output_offset=" && !text.contains "output_size=" && unambiguous text)
    "a call output capacity incorrectly killed the earlier byte producer"
  for (code,expected) in [("5f5ff3",be32 42),
      ("607f5f5360015ff3",(⟨#[127]⟩ : ByteArray) ++ ⟨Array.replicate 30 0⟩ ++ ⟨#[42]⟩)] do
    let child := {Account.empty with code := Hex.hexToBytes code}
    let input := {entry with accounts := entry.accounts.set 0x4321 child}
    check ((← Regression.MemorySSA.execute p input).world.hReturn == expected)
      "a short call return discarded the unwritten suffix"

private def zeroLengthCopies : IO Unit := do
  -- A zero-length copy has no byte consumer or materialization in the reading
  -- view. Its metered physical checkpoint remains in the executable IR.
  for (code,source) in [("5f5f5f3700","calldata"),("5f5f5f5e00","memory")] do
    let p := program code
    let text := render p (profile := .unrestricted)
    let ir := renderIR p
    check (text.trimAscii.toString == "stop" && unambiguous text &&
      ir.contains ("@3 bytes@3 = " ++ source ++ "[v1, length=v0]") &&
      ir.contains "gas=3 requires=3")
      "an empty copy remained as a reading effect or lost its metered source checkpoint"

private def sharedWriter (entry : Invocation) : IO Unit := do
  -- The same source MSTORE runs with a different offset on each incoming
  -- path. Its PC alone cannot define one fixed scalar field or a value
  -- available in both continuations.
  let p := program "34600c5760153660406012565b601a3660205b52565b604051005b60205100"
  let plan := contentPlan p
  -- Both continuations consume the shared writer's value. Adding the first
  -- SSTORE moves the second destination from PC 26 to 29 and its load to 32;
  -- the shared write remains at PC 19, with a distinct incoming address.
  let observed := program "34600c5760153660406012565b601d3660205b52565b604051600155005b60205160015500"
  let text := render observed
  check (plan.closed && plan.loads.contains 24 && plan.loads.contains 29 &&
    text.contains "bytes19 = be32(" && text.contains "v24 = decode32(bytes19)" &&
    text.contains "v32 = decode32(bytes19)" &&
    text.contains "evm.sstore(1, v24)" && text.contains "evm.sstore(1, v32)" &&
    !text.contains "mstore(" && !text.contains "mload(" &&
    !text.contains "mem64" && !text.contains "mem32" && unambiguous text)
    "a shared writer lost its actual sampled bytes or acquired an invalid fixed-field capture"
  for value in [0,1] do
    for n in ([0,1,33] : List Nat) do
      let input := {entry with environment := {entry.environment with
        weiValue := value,calldata := ⟨Array.replicate n 0x7f⟩}}
      check ((← Regression.ByteContent.inspect p plan input) == 1)
        "a shared writer's selected continuation did not read its actual captured value"
      check ((← Regression.MemorySSA.execute p input).values.observe == [UInt256.ofNat n])
        "shared-writer argument wiring confused the two destination fields"
      check (((← Regression.MemorySSA.execute observed input).world.accountMap
          entry.environment.address).storage 1 == UInt256.ofNat n)
        "the displayed shared write did not reach the selected continuation's consumer"

private def overwrittenBytes (entry : Invocation) : IO Unit := do
  -- The one-byte RETURN is an exact slice of the second captured word. The
  -- old producer is unnecessary for reading, while both metered source
  -- instructions remain in the executable IR.
  let p := program "602a5f5260075f526001601ff3"
  let text := render p
  check (!text.contains "0x2a" && !text.contains "bytes7 = " &&
    text.contains "return_bytes(pad_slice(be32(7), 0x1f, 1))" &&
    !text.contains "mstore(" && !text.contains "memory[" && (renderIR p).contains "@3 word@3 = ")
    "a definite overwrite retained an obsolete byte dependency or removed its checkpoint"
  check ((← Regression.MemorySSA.execute p entry).world.hReturn == ⟨#[7]⟩)
    "the surviving word did not supply the raw return byte"
  -- MCOPY reads the old source bytes before writing an overlapping target.
  -- Its captured byte value must depend on the original word capture, not on
  -- a later read of the overwritten physical source window.
  let copy := program "602a5f5260205f60015e60016020f3"
  let text := render copy
  check (text.contains "return_bytes(pad_slice(be32(0x2a), 0x1f, 1))" &&
    !text.contains "bytes3 = " && !text.contains "bytes9 = " &&
    !text.contains "mstore(" && !text.contains "mcopy(" && !text.contains "memory[" && unambiguous text)
    "an overlapping copy did not retain the captured value of its pre-write source"
  check ((← Regression.MemorySSA.execute copy entry).world.hReturn == ⟨#[42]⟩)
    "overlapping MCOPY no longer reads its old source bytes"

private def capturedBeforeOverwrite (entry : Invocation) : IO Unit := do
  -- The first MLOAD is consumed only after the second write to the same
  -- address. Exact scalar recovery may forward the immutable first SLOAD
  -- sample directly; it must never substitute the second sample or a late
  -- read of mem64. MSIZE still requires both physical memory effects.
  let p := program "5f546040525b60405160075460405259505b60405160025560015500"
  let prepared := prepareReading p
  for (text,first,entryName) in [(prepared.render,"local1","arg1"),
      (prepared.renderSourceOrder,"in@17[0]","stack[0]")] do
    let afterFirst := (text.splitOn "v1 = evm.sload(0)")[1]?.getD ""
    check (afterFirst.contains "mstore(0x40, v1)" &&
      afterFirst.contains "v11 = evm.sload(7)" && afterFirst.contains "mstore(0x40, v11)" &&
      text.contains (first ++ " = phi(@16: v1, otherwise: " ++ entryName ++ ")") &&
      text.contains ("evm.sstore(1, " ++ first ++ ")") && text.contains "evm.sstore(2, v11)" &&
      !text.contains "evm.sstore(1, mem64)" && !text.contains "evm.sstore(1, v11)" &&
      text.contains "evm.msize()" &&
      (text.splitOn "evm.sload(0)").length == 2 && (text.splitOn "evm.sload(7)").length == 2)
      "a later field assignment changed an already sampled reading value"
  let storage := (Account.empty.storage.set 0 42).set 7 99
  let account := {Account.empty with code := p.source,storage}
  let input := {entry with accounts := entry.accounts.set entry.environment.address account}
  let final ← Regression.MemorySSA.execute p input
  let result := final.world.accountMap entry.environment.address
  check (result.storage 1 == 42 && result.storage 2 == 99)
    "two different memory versions were confused at their delayed consumers"

private def fallbackWiring (entry : Invocation) : IO Unit := do
  -- SSA stores only the selected DUP operand / the two SWAP operands.
  -- Without the range plan, the presentation CFG must still cross the full
  -- source instruction. MSIZE requires the producer to remain an explicit
  -- store; the cross-block MLOAD forwards the original SLOAD sample with a
  -- real assignment instead of creating another mutable field alias.
  for wiring in ["6001600281505050","60016002600391505050"] do
    let p := program ("5f546040525950" ++ wiring ++ "5b60405100")
    let loadPC := p.source.size-2
    check ((p.memoryMode.ruleAt loadPC).word == some (.argument 64))
      "wiring regression no longer exercises the cross-block scalar argument"
    let withoutRanges := prepareReading p (rangeBudget := 0)
    -- The final MLOAD in p has no reader. Add a concrete consumer to exercise
    -- the same cross-block argument without requiring a dead scalar binding.
    let observed := program ("5f546040525950" ++ wiring ++ "5b60405160015500")
    let observedWithoutRanges := prepareReading observed (rangeBudget := 0)
    for text in [observedWithoutRanges.render,observedWithoutRanges.renderSourceOrder] do
      check (text.contains "v1 = evm.sload(0)" && text.contains "mstore(0x40, v1)" &&
        !text.contains "mload(0x40)" && unambiguous text &&
        text.contains "evm.sstore(1, v1)" && text.contains "evm.msize()" &&
        (text.splitOn "evm.sload(0)").length == 2)
        "fallback lost the captured value, repeated its evaluation, or hid its memory effect"
    let account := {Account.empty with code := p.source,storage := Account.empty.storage.set 0 42}
    let input := {entry with accounts := entry.accounts.set entry.environment.address account}
    check ((← Regression.MemorySSA.execute withoutRanges.program input).values.observe == [42])
      "fallback wiring changed the source memory value"
    check (((← Regression.MemorySSA.execute observedWithoutRanges.program input).world.accountMap
        entry.environment.address).storage 1 == 42)
      "fallback wiring lost the captured source at its observable consumer"

private def storageString : IO Unit := do
  -- Both ABI views consume the actual recovered length. Reading a captured
  -- length no longer justifies the mem96 / v774 / v783 copies themselves.
  let p := program (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let prepared := prepareReading p
  let text := prepared.render
  for (listing,lengthName) in [(text,"length2885"),(prepared.renderSourceOrder,"v2885")] do
    let direct := listing.contains ("length_word=be32(" ++ lengthName ++ ")")
    -- Source order may print the ABI consumer before its physical producer.
    -- It may keep the original byte snapshot, but that snapshot must still
    -- be defined by this recovered length and used as the actual ABI word.
    let captured := listing.contains "length_word=bytes2914" &&
      (listing.contains ("bytes2914 = be32(" ++ lengthName ++ ")") ||
        (listing.contains ("mem96 = " ++ lengthName) && listing.contains "bytes2914 = be32(mem96)"))
    check ((direct || captured) && listing.contains (lengthName ++ " = ") &&
      !listing.contains "mstore(" && !listing.contains "mload(" &&
      !listing.contains "memory[" && unambiguous listing)
      "storage-string ABI lost its recovered length consumer or retained explicit memory"
  check (!text.contains "mem96" && !text.contains "v774 = " && !text.contains "v783 = ")
    "structured string return retained redundant length aliases"
  check (text.contains "log2(be32(msg.value)," && text.contains "log2(be32(v598),")
    "a residual string region disabled unrelated value-form log data"

def run (entry : Invocation) : IO Unit := do
  partialWrite entry
  unknownAlias entry
  independentFields entry
  residualPayload entry
  callOutput entry
  shortCallOutput entry
  zeroLengthCopies
  sharedWriter entry
  overwrittenBytes entry
  capturedBeforeOverwrite entry
  fallbackWiring entry
  storageString

end Regression.MemoryPresentation
