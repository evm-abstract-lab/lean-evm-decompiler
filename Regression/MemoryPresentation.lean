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
  -- the same field must not make its producer look like a pure unused value.
  -- The original scalar pass forwards this MLOAD from CALLDATALOAD, so this
  -- also checks that display fallback restores its real definition and use.
  let p := program "5f355f525f516001556020355ff3"
  let text := render p
  check (text.contains "mstore(0," && text.contains "v5 = mload(0)" &&
    text.contains "evm.sstore(1, v5)" && text.contains "return_bytes(memory[" && unambiguous text)
    "a residual byte consumer crossed a scalar-only display boundary"

private def callOutput : IO Unit := do
  -- The output window overlaps the last byte of the tracked word. CALL's
  -- memory effect must keep the earlier store and later load in one region.
  let p := program "60606040526001605f5f5f61432161fffffa5060405100"
  let text := render p
  check (text.contains "mstore(0x40, 0x60)" && text.contains "mload(0x40)" &&
    text.contains "output_offset=0x5f" && text.contains "output_size=1" && unambiguous text)
    "call output alias did not close the residual-memory display region"

private def fallbackWiring (entry : Invocation) : IO Unit := do
  -- SSA stores only the selected DUP operand / the two SWAP operands.
  -- Without the range plan, the presentation CFG must still cross the full
  -- source instruction. MSIZE requires the producer to remain an explicit
  -- store; the cross-block MLOAD must not refer to an undefined mem64.
  for wiring in ["6001600281505050","60016002600391505050"] do
    let p := program ("5f546040525950" ++ wiring ++ "5b60405100")
    let loadPC := p.source.size-2
    check ((p.memoryMode.ruleAt loadPC).word == some (.argument 64))
      "wiring regression no longer exercises the cross-block scalar argument"
    let withoutRanges := {p with memoryRanges := none}
    let text := render withoutRanges
    check (text.contains "mstore(0x40, evm.sload(0))" && text.contains "mload(0x40)" &&
      !text.contains "mem64" && unambiguous text)
      "SSA wiring cut the fallback CFG between an explicit store and its load"
    let account := {Account.empty with code := p.source,storage := Account.empty.storage.set 0 42}
    let input := {entry with accounts := entry.accounts.set entry.environment.address account}
    check ((← Regression.MemorySSA.execute withoutRanges input).values.observe == [42])
      "fallback wiring changed the source memory value"

private def storageString : IO Unit := do
  -- The guarded storage-copy loop preserves the length at 0x60. Later ABI
  -- copying still has a residual byte consumer, so the region stays explicit
  -- while the two length reads identify their recovered producing store.
  let p := program (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let text := render p
  check (text.contains "mstore(v2901, v2885)  // @2914" &&
    text.contains "v774 = mload(v2901)  // reaching writes: @2914" &&
    text.contains "v783 = mload(v2901)  // reaching writes: @2914" && unambiguous text)
    "storage-string loop lost explicit memory or its recovered length origin"
  check (text.contains "log2(be32(msg.value)," && text.contains "log2(be32(v598),")
    "a residual string region disabled unrelated value-form log data"

def run (entry : Invocation) : IO Unit := do
  partialWrite entry
  unknownAlias entry
  independentFields entry
  residualPayload
  callOutput
  fallbackWiring entry
  storageString

end Regression.MemoryPresentation
