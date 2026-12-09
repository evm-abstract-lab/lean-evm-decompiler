import Regression.ByteContent
import Decompiler.Reading.Cooperative

namespace Regression.RouterRegionChecks

open Decompiler EvmSemantics EVM IR MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def encode (values : List Nat) : ByteArray :=
  values.foldl (fun bytes value => bytes ++ be32 (UInt256.ofNat value)) .empty

/-- Independent small-number oracle for the fixture's three 100/200 reserve
    pairs. All intermediates are below UInt256's modulus. The runtime test
    still compares the executable IR with the reference EVM at every step. -/
private def amountsOut : List Nat := Id.run do
  let mut values := [10]
  let mut amount := 10
  for _ in [:3] do
    amount := (amount*997*200)/(100*1000+amount*997)
    values := values ++ [amount]
  return values

private def amountsIn : List Nat := Id.run do
  let mut values := [10]
  let mut amount := 10
  for _ in [:3] do
    amount := (100*amount*1000)/((200-amount)*997)+1
    values := amount :: values
  return values

private def fixtureAccounts : AccountMap := Id.run do
  let factory := Hex.hexToBytes "5c69bee701ef814a2b6a3edd4b1652cb9cc5aa6f"
  let initHash := Hex.hexToBytes "96e8ac4277198ff8b6f785478aa9a39f403cb768dd02cbee326c3e7da348845f"
  let reserves := {Account.empty with
    code := Hex.hexToBytes "60645f5260c86020525f60405260605ff3"}
  let mut accounts := AccountMap.empty
  for token in [0x1001,0x1002,0x1003] do
    let salt := keccak256 ((be32 (UInt256.ofNat token)).extract 12 32 ++
      (be32 (UInt256.ofNat (token+1))).extract 12 32)
    let pair := AccountAddress.ofUInt256
      (keccak256 (Hex.hexToBytes "ff" ++ factory ++ be32 salt ++ initHash))
    accounts := accounts.set pair reserves
  return accounts

/-- This intentionally substantial integration gate computes the actual
    Router program and coupled plan once, then reuses both for the forward
    and reverse array recurrence. Each real phi tuple and each executed byte
    claim is checked against physical EVM memory by ByteContent.inspect. -/
def run : IO Unit := do
  let source := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/router02.hex").trimAscii.toString
  let program := decompile fullTrace source
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  let analyzed := Reading.Cooperative.analyze {
    tree := program.layout
    source := program.source
    lines := program.sourceSSA
    ranges := ranges
    profile := .evm64 }
  let plan := analyzed.content
  check (plan.complete && plan.closed && !analyzed.exhausted)
    "the actual Router byte analysis did not close"
  IO.println s!"Router plan: loads={plan.loads.size} consumers={plan.consumers.size} phis={plan.regionPhis.length}"
  let environment : ExecutionEnv := {
    address := 0x1234, origin := 0x80, caller := 0x80, weiValue := 0
    calldata := .empty, code := .empty, codeAddr := 0x1234, gasPrice := 0
    header := default, depth := 0, permitStateMutation := true, blobVersionedHashes := #[]
    fork := .Osaka }
  let accounts := fixtureAccounts
  check (amountsOut == [10,18,30,46] && amountsIn == [3,4,6,10])
    "the independent fixed-reserve recurrence changed"
  for (name,selector,header,read,expected) in [
      ("getAmountsOut","d06ca61f",16437,16531,amountsOut),
      ("getAmountsIn","1f00ca74",18177,18252,amountsIn)] do
    let full := plan.regionPhis.filter fun phi =>
      phi.slot.reference.header == header && constant phi.slot.size == none
    check (full.length == 1)
      s!"{name} did not publish its initialized complete dynamic payload"
    let calldata := Hex.hexToBytes selector ++ encode [10,64,4,0x1001,0x1002,0x1003,0x1004]
    let input : Invocation := ⟨{environment with calldata},accounts,Substate.empty,1000000⟩
    let checked ← ByteContent.inspect program plan input
    let visits ← IO.mkRef 0
    let elementReads ← IO.mkRef 0
    let final ← Regression.MemorySSA.execute program input 15000 fun activation => do
      if activation.done || !activation.callers.isEmpty then return
      let pc := activation.observe.pc.toNat
      if pc == header then visits.modify (·+1)
      if pc == read then elementReads.modify (·+1)
    check ((← visits.get) == 4 && (← elementReads.get) == 3)
      s!"{name} did not exercise each real loop entry and effectful array step"
    check (checked > 0 && final.halt == .Returned &&
      final.world.hReturn == encode (32 :: 4 :: expected))
      s!"{name} disagreed with the independent final ABI payload"
    let indexed := (plan.loads[read]?).any fun value =>
      value.regionRefs.any (·.header == header)
    IO.println s!"{name}: {checked} byte checkpoints, 4 checked complete-region entries, 3 element reads; region-valued read={indexed}; amounts={expected}"

end Regression.RouterRegionChecks

def main : IO Unit := Regression.RouterRegionChecks.run
