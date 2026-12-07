import Regression.MemorySSA
import Regression.Stackless

namespace Regression.ValueFlow
open Decompiler EvmSemantics EVM IR Flow

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def program (hex : String) := decompile fullTrace (Hex.hexToBytes hex)

/-- Installing a value-flow plan changes implementation metadata only. This
    checks the actual inherited language object, including edited input bodies,
    rather than only comparing its attached source bytes. -/
example (source : ByteArray) (p : Program) :
    ((Pass.simplifyValues fullTrace).run source p).toHIR = p.toHIR := by
  dsimp only [Pass.simplifyValues]
  split <;> rfl

private def metadataBoundary : IO Unit := do
  let p := program "5f35600d5760425f5360015ffd5b00"
  let withoutPlan : Program := {p with valueFlow := {}}
  check (p.valueFlow.enabled && p.valueFlow.single.contains 1)
    "single-use calldata analysis was not installed in implementation metadata"
  check ((render p).contains "require(evm.calldataload(0) != 0, failure_data = 0x42)" &&
    (render withoutPlan).contains "v1 = evm.calldataload(0)")
    "the reading view did not consume the program's implementation-owned value-flow plan"

/-- Exercise the public optimized entry against the fixed interpretation of
    its actual HIR. The ADD result is captured for its sole SSTORE consumer:
    observing fewer allocated definitions distinguishes real execution from
    merely attaching an unused analysis plan to the output. -/
private def compactValues (entry : Invocation) : IO Unit := do
  let p := program "600160020160005500"
  check (p.valueFlow.single[4]? == some 7)
    "ADD-to-SSTORE fixture did not acquire its expected single-use plan"
  let some actualMachine := prepare p | throw (IO.userError "compact-value program rejected")
  let mut actual := actualMachine.start entry
  let mut reference := (HIR.machine p.toHIR).start entry
  let mut sawCompactBank := false
  for tick in [:12] do
    let a := actual.observe
    let b := reference.observe
    check (a.pc == b.pc && a.stack == b.stack && a.execLength == b.execLength &&
      a.gasAvailable == b.gasAvailable && a.halt == b.halt &&
      a.memory == b.memory && a.activeWords == b.activeWords &&
      a.returnData == b.returnData && a.hReturn == b.hReturn &&
      a.callStack.length == b.callStack.length &&
      a.executionEnv.code == b.executionEnv.code &&
      a.substate.refundBalance == b.substate.refundBalance &&
      a.substate.accessedStorageKeys == b.substate.accessedStorageKeys &&
      (a.accountMap entry.environment.address).storage 0 ==
        (b.accountMap entry.environment.address).storage 0)
      s!"compact-value checkpoint diverged at step {tick}"
    if tick == 3 then
      check (a.pc == 5 && a.stack == [3] &&
        actual.values.definitions.size == 2 && reference.values.definitions.size == 3)
        "the public executor did not eliminate the single-use ADD register"
      sawCompactBank := true
    if actual.done then
      check (reference.done && sawCompactBank && actual.halt == .Success &&
        (actual.world.accountMap entry.environment.address).storage 0 == 3)
        "the captured ADD result did not reach SSTORE through the actual runtime"
      return
    actual := actual.step
    reference := reference.step
  throw (IO.userError "compact-value fixture exceeded its checkpoint budget")

/-- The public optimized machine must execute the stored HIR statements even
    when their source image and implementation plan were produced before an
    edit. Recompiling the attached bytecode here would incorrectly push 7. -/
private def editableCheckpoint (entry : Invocation) : IO Unit := do
  let p := program "600700"
  let edited := {p with executable := {p.executable with
    statements := p.executable.statements.modify 0 (fun i => {i with action := .constant 9})}}
  check (p.source == edited.source && edited.valueFlow.enabled)
    "editable fixture changed the source or discarded its attached value-flow plan"
  let some original := prepare p | throw (IO.userError "original optimized program rejected")
  let some changed := prepare edited | throw (IO.userError "edited optimized program rejected")
  let some fixed := HIR.prepare edited.toHIR | throw (IO.userError "edited reference program rejected")
  let before := (original.start entry).step.observe
  let after := (changed.start entry).step.observe
  let reference := (fixed.start entry).step.observe
  check (before.stack == [7] && after.stack == [9] && after.stack == reference.stack &&
    after.pc == 2 && after.pc == reference.pc &&
    after.gasAvailable == before.gasAvailable && after.gasAvailable == reference.gasAvailable &&
    after.execLength == reference.execLength && after.halt == reference.halt &&
    after.memory == reference.memory)
    "optimized execution ignored the edited HIR statement or changed its checkpoint"

private def sectionBetween (text startTag stopTag : String) : IO String := do
  let parts := text.splitOn startTag
  let some tail := parts[1]? | throw (IO.userError s!"missing section {startTag}")
  return (tail.splitOn stopTag).head!

private def wethTransfers (entry : Invocation) : IO Unit := do
  let raw ← IO.FS.readFile "Tests/Fixtures/weth9.hex"
  let p := program raw.trimAscii.toString
  let listing := render p
  let transferFrom ← sectionBetween listing "0x23b872dd => {" "0x2e1a7d4d => {"
  let transfer ← sectionBetween listing "0xa9059cbb => {" "0xd0e30db0 => {"
  let approve ← sectionBetween listing "0x095ea7b3 => {" "0x18160ddd => {"
  let mask := "0xffffffffffffffffffffffffffffffffffffffff"
  check (transferFrom.contains s!"v499 = ({mask} & evm.calldataload(4))" &&
    transferFrom.contains s!"v530 = ({mask} & evm.calldataload(0x24))" &&
    transferFrom.contains "v539 = evm.calldataload(0x44)" &&
    transferFrom.contains "require(evm.sload(keccak256(be32(v499) ++ be32(3))) >= v539, failure_data = empty)" &&
    transferFrom.contains "v1804 = iszero((v499 == msg.sender))" &&
    transferFrom.contains "log3(be32(v539), 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, v499, v530)" &&
    transferFrom.contains "return_bytes(be32(1))")
    "WETH9 transferFrom did not inline single-use loads, hashes or memory operands"
  for forbidden in ["v477 = ", "v508 = ", "(local22, local23)", "(value5, value6, value7)",
      "(local25, local26, local27)", "mem0", "mem32", "mem96", s!"{mask} & ({mask} &"] do
    check (!transferFrom.contains forbidden) s!"WETH9 transferFrom retained {forbidden}"
  check (transfer.contains s!"v921 = ({mask} & evm.calldataload(4))" &&
    transfer.contains "v930 = evm.calldataload(0x24)" &&
    transfer.contains "require(evm.sload(keccak256(be32(msg.sender) ++ be32(3))) >= v930, failure_data = empty)" &&
    transfer.contains "log3(be32(v930), 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, msg.sender, v921)" &&
    !transfer.contains "mem0" && !transfer.contains "mem32" && !transfer.contains "mem96")
    "WETH9 transfer did not specialize its shared body with msg.sender and v930"
  check (approve.contains "evm.sstore(keccak256(be32(v368) ++ be32(keccak256(be32(msg.sender) ++ be32(4)))), v377)" &&
    !approve.contains "mem32")
    "WETH9 approve did not inline its nested allowance key"
  let sender : AccountAddress := entry.environment.caller
  let owner : AccountAddress := 0x99
  let recipient : AccountAddress := 0xaa
  let balSlot (who : AccountAddress) := keccak256 (be32 who.toUInt256 ++ be32 3)
  let allowSlot (fromWho : AccountAddress) :=
    keccak256 (be32 sender.toUInt256 ++ be32 (keccak256 (be32 fromWho.toUInt256 ++ be32 4)))
  let maxWord : UInt256 := UInt256.ofNat (UInt256.size - 1)
  for (fromWho,initialAllowance,amount,expectHalt,finalAllowance) in [
      (sender, (0 : UInt256), (3 : UInt256), HaltKind.Returned, (0 : UInt256)),
      (owner, 9, 3, .Returned, 6),
      (owner, maxWord, 3, .Returned, maxWord),
      (owner, 2, 3, .Reverted, 2)] do
    let storage := ((Account.empty.storage.set (balSlot fromWho) 10).set (balSlot recipient) 1).set
      (allowSlot fromWho) initialAllowance
    let acct := {Account.empty with code := p.source, storage}
    let calldata := Hex.hexToBytes "23b872dd" ++ be32 fromWho.toUInt256 ++ be32 recipient.toUInt256 ++ be32 amount
    let input := {entry with
      accounts := entry.accounts.set entry.environment.address acct
      environment := {entry.environment with calldata}}
    Regression.Stackless.compare p.executable input
    let fin ← Regression.MemorySSA.execute p input (fuel := 1024)
    check (fin.halt == expectHalt) "unexpected transferFrom halt"
    if expectHalt == .Returned then
      let post := (fin.world.accountMap input.environment.address).storage
      check (fin.world.hReturn == be32 1 &&
        post (balSlot fromWho) == 10 - amount &&
        post (balSlot recipient) == 1 + amount &&
        post (allowSlot fromWho) == finalAllowance)
        "transferFrom storage or return value mismatch"

private def orderingAndMasks (entry : Invocation) : IO Unit := do
  -- SSTORE between SLOAD(0) and its consumer must block SLOAD inlining and preserve the pre-write read.
  let barrier := program "5f5460095f555f5260205ff3"
  let barrierText := render barrier
  check (barrierText.contains "v1 = evm.sload(0)" && barrierText.contains "evm.sstore(0, 9)" &&
    barrierText.contains "return_bytes(be32(v1))")
    "SLOAD crossed an intervening SSTORE barrier"
  let seeded := {Account.empty with code := barrier.source, storage := Account.empty.storage.set 0 42}
  let barrierIn := {entry with accounts := entry.accounts.set entry.environment.address seeded}
  Regression.Stackless.compare barrier.executable barrierIn
  let barrierOut ← Regression.MemorySSA.execute barrier barrierIn
  check (barrierOut.halt == .Returned && barrierOut.world.hReturn == be32 42 &&
    (barrierOut.world.accountMap barrierIn.environment.address).storage 0 == 9)
    "SLOAD/SSTORE barrier execution returned post-store value"
  -- Two read-only SLOADs without an intervening effect both inline cleanly.
  let twoLoads := program "5f54600154015f5260205ff3"
  check (!(render twoLoads).contains "v1 = " && !(render twoLoads).contains "v4 = " &&
    (render twoLoads).contains "return_bytes(be32((evm.sload(1) + evm.sload(0))))")
    "adjacent read-only SLOADs blocked each other"
  let twoAcct := {Account.empty with
    code := twoLoads.source
    storage := (Account.empty.storage.set 0 10).set 1 32}
  let twoIn := {entry with accounts := entry.accounts.set entry.environment.address twoAcct}
  Regression.Stackless.compare twoLoads.executable twoIn
  let twoOut ← Regression.MemorySSA.execute twoLoads twoIn
  check (twoOut.halt == .Returned && twoOut.world.hReturn == be32 42) "adjacent SLOAD sum mismatch"
  -- Idempotent 160-bit mask collapses, while distinct mask widths are both preserved.
  let maskHex := "73ffffffffffffffffffffffffffffffffffffffff"
  let idempotent := program ("5f35" ++ maskHex ++ "16" ++ maskHex ++ "165f5260205ff3")
  check (((render idempotent).splitOn "&").length == 2 && idempotent.valueFlow.copies.contains 45)
    "idempotent 160-bit mask was not simplified"
  let distinct := program "5f3561ffff1660ff165f5260205ff3"
  check ((render distinct).contains "(0xff & (0xffff & evm.calldataload(0)))" &&
    distinct.valueFlow.copies.isEmpty)
    "distinct narrower mask was conflated with an outer mask"
  let maskIn := {entry with environment := {entry.environment with calldata := be32 0x123456}}
  Regression.Stackless.compare idempotent.executable maskIn
  Regression.Stackless.compare distinct.executable maskIn
  let distinctOut ← Regression.MemorySSA.execute distinct maskIn
  check (distinctOut.world.hReturn == be32 0x56) "distinct mask execution mismatch"

private def localStoresAndLoops (entry : Invocation) : IO Unit := do
  -- Second intra-block store overwrites the first at offset 0.
  let overwrite := program "5f355f526020355f5260205ff3"
  check ((render overwrite).contains "return_bytes(be32(evm.calldataload(0x20)))" &&
    !(render overwrite).contains "calldataload(0)")
    "overwritten intra-block store leaked into RETURN"
  let overIn := {entry with environment := {entry.environment with calldata := be32 11 ++ be32 22}}
  Regression.Stackless.compare overwrite.executable overIn
  check ((← Regression.MemorySSA.execute overwrite overIn).world.hReturn == be32 22)
    "overwritten store returned stale word"
  -- MSTORE8 invalidates the intra-block wordSource.
  let byteClobber := program "5f355f5260aa601f535f515f5260205ff3"
  check ((byteClobber.memoryMode.ruleAt 10).wordSource.isNone)
    "partial MSTORE8 overwrite retained stale wordSource"
  let clobberIn := {entry with environment := {entry.environment with calldata := be32 0x1200}}
  Regression.Stackless.compare byteClobber.executable clobberIn
  check ((← Regression.MemorySSA.execute byteClobber clobberIn).world.hReturn == be32 0x12aa)
    "partial byte overwrite returned unpatched word"
  -- Converged cross-block EntryFlow propagates masked producer across a diamond join.
  let maskHex := "73ffffffffffffffffffffffffffffffffffffffff"
  let converged := program ("5f35" ++ maskHex ++ "1634602057806022565b805b" ++ maskHex ++ "165f5260205ff3")
  check (converged.valueFlow.entries.contains 34 &&
    ((render converged).splitOn "&").length == 2)
    "converged cross-block address mask was not propagated through EntryFlow"
  for wei in ([0, 1] : List UInt256) do
    let convIn := {entry with environment := {entry.environment with weiValue := wei, calldata := be32 0xabcdef}}
    Regression.Stackless.compare converged.executable convIn
    check ((← Regression.MemorySSA.execute converged convIn).world.hReturn == be32 0xabcdef)
      "converged EntryFlow execution mismatch"
  -- Loop revisiting inline single-use SLOAD across iterations retains each iteration's sampled word.
  let loop := program "60035b80545f54015f556001900380600257505f545f5260205ff3"
  let loopStorage := (((Account.empty.storage.set 0 0).set 1 10).set 2 20).set 3 30
  let loopAcct := {Account.empty with code := loop.source, storage := loopStorage}
  let loopIn := {entry with accounts := entry.accounts.set entry.environment.address loopAcct}
  Regression.Stackless.compare loop.executable loopIn
  check ((← Regression.MemorySSA.execute loop loopIn).world.hReturn == be32 60)
    "loop inline SLOAD reused an earlier iteration's value"

def run (entry : Invocation) : IO Unit := do
  metadataBoundary
  compactValues entry
  editableCheckpoint entry
  wethTransfers entry
  orderingAndMasks entry
  localStoresAndLoops entry

end Regression.ValueFlow
