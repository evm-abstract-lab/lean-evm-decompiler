import Regression.MemorySSA
import Decompiler.Memory.Presentation

namespace Regression.MemoryPresentation
open Decompiler EvmSemantics EVM IR

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def program (hex : String) := decompile fullTrace (Hex.hexToBytes hex)

private def unambiguous (text : String) :=
  !text.contains "word@" && !text.contains "bytes@" && !text.contains "cell[" &&
  !text.contains "word_at(" && !text.contains "otherwise = memory"

private def partialWrite (entry : Invocation) : IO Unit := do
  -- The final byte is overwritten. Its consumer must keep the memory read,
  -- and the earlier full-word write must visibly write that same memory.
  let p := program "602a5f5260aa601f535f5100"
  let text := render p
  check (text.contains "mstore(0, 0x2a)" && text.contains "mstore8(0x1f, 0xaa)" &&
    text.contains "mload(0)" && unambiguous text) "partial write split its read/write representation"
  check ((← Regression.MemorySSA.execute p entry).values.observe == [170])
    "partial-write display regression changed execution"

private def unknownAlias (entry : Invocation) : IO Unit := do
  let p := program "602a60605260095f355260605100"
  let text := render p
  check (text.contains "mstore(0x60, 0x2a)" && text.contains "mstore(evm.calldataload(0), 9)" &&
    text.contains "mload(0x60)" && !text.contains "mem96 = " && unambiguous text)
    "an unresolved alias left a pure-looking definition before a residual load"
  for (offset,expected) in [(96,9),(128,42)] do
    let input := {entry with environment := {entry.environment with calldata := be32 offset}}
    check ((← Regression.MemorySSA.execute p input).values.observe == [expected])
      "unknown-alias execution lost the selected write"

private def independentFields (entry : Invocation) : IO Unit := do
  -- One field has a partial update; a disjoint field can still be represented
  -- entirely by its value. The policy must not downgrade the whole function.
  let p := program "602a5f52600760405260aa601f535f5160405100"
  let text := render p
  check (text.contains "mstore(0, 0x2a)" && text.contains "mstore8(0x1f, 0xaa)" &&
    text.contains "mload(0)" && text.contains "mem64 = 7" && text.contains " = mem64" &&
    !text.contains "mload(0x40)" && !text.contains "mstore(0x40," && unambiguous text)
    "a disjoint scalar field was mixed with, or downgraded by, a residual byte region"
  check ((← Regression.MemorySSA.execute p entry).values.observe == [7,170])
    "independent memory regions changed execution"

private def residualPayload : IO Unit := do
  -- A dynamic RETURN still consumes raw bytes. A separately proved MLOAD of
  -- the same field may use its value while the real store remains visible.
  -- A later unknown byte consumer cannot revoke a fact at an earlier read.
  let p := program "5f355f525f516001556020355ff3"
  let text := render p
  check (text.contains "mstore(0," && !text.contains "v5 = mload(" &&
    text.contains "evm.sstore(1," && text.contains "return_bytes(memory[" && unambiguous text)
    "a residual byte consumer erased an earlier known read or hid its store"

private def callOutput : IO Unit := do
  -- The output window overlaps the last byte of the tracked word. CALL's
  -- memory effect must keep the earlier store and later load in one region.
  let p := program "60606040526001605f5f5f61432161fffffa5060405100"
  let text := render p
  check (text.contains "mstore(0x40, 0x60)" && text.contains "mload(0x40)" &&
    text.contains "output_offset=0x5f" && text.contains "output_size=1" && unambiguous text)
    "call output alias did not close the residual-memory display region"

private def shortCallOutput (entry : Invocation) : IO Unit := do
  -- A capacity of 32 does not promise that CALL writes all 32 bytes. Keep
  -- the old bytes when the child returns nothing or just its first byte.
  let p := program "602a5f5260205f5f5f61432161fffffa5060205ff3"
  let text := render p
  check (text.contains "mstore(0, 0x2a)" && text.contains "output_size=0x20" && unambiguous text)
    "a call output capacity incorrectly killed the earlier byte producer"
  for (code,expected) in [("5f5ff3",be32 42),
      ("607f5f5360015ff3",(⟨#[127]⟩ : ByteArray) ++ ⟨Array.replicate 30 0⟩ ++ ⟨#[42]⟩)] do
    let child := {Account.empty with code := Hex.hexToBytes code}
    let input := {entry with accounts := entry.accounts.set 0x4321 child}
    check ((← Regression.MemorySSA.execute p input).world.hReturn == expected)
      "a short call return discarded the unwritten suffix"

private def zeroLengthCopies : IO Unit := do
  -- An empty window still prints in the same memory vocabulary as a
  -- nonempty copy; it must not fall back to a bytes@ pseudo-definition.
  for (code,operation) in [("5f5f5f3700","calldatacopy(0, 0, 0)"),
      ("5f5f5f5e00","mcopy(0, 0, 0)")] do
    let text := render (program code)
    check (text.contains operation && unambiguous text)
      "a zero-length copy reverted to ambiguous memory syntax"

private def sharedWriter : IO Unit := do
  -- The same source MSTORE runs with a different offset on each incoming
  -- path. Its PC alone cannot define one fixed scalar field or a value
  -- available in both continuations.
  let p := program "34600c5760153660406012565b601a3660205b52565b604051005b60205100"
  let text := render p
  check (text.contains "mstore(" && text.contains "mload(" &&
    !text.contains "mem64" && !text.contains "mem32" && unambiguous text)
    "a variable-offset shared writer acquired an invalid fixed-field capture"

private def overwrittenBytes (entry : Invocation) : IO Unit := do
  -- The raw one-byte RETURN observes the second full-word store. A definite
  -- complete overwrite cuts the older definition's byte-liveness, without
  -- removing either metered source instruction from the executable IR.
  let p := program "602a5f5260075f526001601ff3"
  let text := render p
  check (!text.contains "mstore(0, 0x2a)" && text.contains "mstore(0, 7)" &&
    text.contains "return_bytes(memory[0x1f, length=1])" && (renderIR p).contains "@3 word@3 = ")
    "a definite overwrite retained an obsolete byte dependency or removed its checkpoint"
  check ((← Regression.MemorySSA.execute p entry).world.hReturn == ⟨#[7]⟩)
    "the surviving word did not supply the raw return byte"
  -- MCOPY reads the old source bytes before writing an overlapping target.
  -- Its destination covers RETURN's byte, but its own source still needs
  -- the original store. Treating every write as a backward kill loses it.
  let copy := program "602a5f5260205f60015e60016020f3"
  let text := render copy
  check (text.contains "mstore(0, 0x2a)" && text.contains "mcopy(1, 0, 0x20)" && unambiguous text)
    "an overlapping copy hid the producer of its old source window"
  check ((← Regression.MemorySSA.execute copy entry).world.hReturn == ⟨#[42]⟩)
    "overlapping MCOPY no longer reads its old source bytes"

private def capturedBeforeOverwrite (entry : Invocation) : IO Unit := do
  -- Both stores have a named cross-block consumer. The first MLOAD is
  -- consumed only after the second capture updates mem64: it must retain
  -- its sampled v8, rather than substituting a late read of that variable.
  let p := program "5f546040525b60405160075460405259505b60405160025560015500"
  let text := render p
  let afterRead := (text.splitOn "v8 = mem64")[1]?.getD ""
  check (afterRead.contains "mem64 = evm.sload(7)" &&
    text.contains "local1 = phi(@16: v8, otherwise: arg1)" &&
    text.contains "evm.sstore(1, local1)" && !text.contains "evm.sstore(1, mem64)" &&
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
  -- store; the cross-block MLOAD uses a captured value with a real assignment.
  for wiring in ["6001600281505050","60016002600391505050"] do
    let p := program ("5f546040525950" ++ wiring ++ "5b60405100")
    let loadPC := p.source.size-2
    check ((p.memoryMode.ruleAt loadPC).word == some (.argument 64))
      "wiring regression no longer exercises the cross-block scalar argument"
    let withoutRanges := prepareReading p (rangeBudget := 0)
    let text := withoutRanges.render
    check (text.contains "mem64 = evm.sload(0)" && text.contains "mstore(0x40, mem64)" &&
      text.contains s!"v{loadPC} = mem64" && !text.contains "mload(0x40)" && unambiguous text &&
      (text.splitOn "evm.sload(0)").length == 2)
      "fallback lost the captured value, repeated its evaluation, or hid its memory effect"
    let account := {Account.empty with code := p.source,storage := Account.empty.storage.set 0 42}
    let input := {entry with accounts := entry.accounts.set entry.environment.address account}
    check ((← Regression.MemorySSA.execute withoutRanges.program input).values.observe == [42])
      "fallback wiring changed the source memory value"

private def storageString : IO Unit := do
  -- The guarded storage-copy loop preserves the length at 0x60. Later ABI
  -- copying still consumes bytes, so retain the store and separately capture
  -- its value. Both target reads must actually use that capture: comments
  -- identifying a writer alone are not a precision improvement.
  let p := program (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let prepared := prepareReading p
  let text := prepared.render
  for listing in [text,prepared.renderSourceOrder] do
    check (listing.contains "mem96 = v2885" && listing.contains "mstore(0x60, mem96)" &&
      listing.contains "v774 = mem96" && listing.contains "v783 = mem96" &&
      !listing.contains "v774 = mload(" && !listing.contains "v783 = mload(" && unambiguous listing)
      "storage-string reads did not use the recovered capture while retaining memory effects"
  check (text.contains "log2(be32(msg.value)," && text.contains "log2(be32(v598),")
    "a residual string region disabled unrelated value-form log data"

def run (entry : Invocation) : IO Unit := do
  partialWrite entry
  unknownAlias entry
  independentFields entry
  residualPayload
  callOutput
  shortCallOutput entry
  zeroLengthCopies
  sharedWriter
  overwrittenBytes entry
  capturedBeforeOverwrite entry
  fallbackWiring entry
  storageString

end Regression.MemoryPresentation
