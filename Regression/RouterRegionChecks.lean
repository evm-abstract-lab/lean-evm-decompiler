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
def run (profile : Reading.Profile := .evm64) (diagnostics : Bool := false) : IO Unit := do
  let source := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/router02.hex").trimAscii.toString
  let program := decompile fullTrace source
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  let analyzed := Reading.Cooperative.analyze {
    tree := program.layout
    source := program.source
    lines := program.sourceSSA
    ranges := ranges
    profile }
  let plan := analyzed.content
  check (plan.complete && plan.closed && !analyzed.exhausted)
    "the actual Router byte analysis did not close"
  IO.println s!"Router plan ({repr profile}): loads={plan.loads.size} consumers={plan.consumers.size} phis={plan.regionPhis.length} cells={plan.cellInvariants.length} regionAttempts={plan.regionAttempts} regionAttemptCost={plan.regionAttemptCost} cellAttempts={plan.cellAttempts} cellAttemptCost={plan.cellAttemptCost} cost={plan.analysisCost}"
  if diagnostics then
    IO.println s!"regionRejected={repr plan.regionRejected}; regionFailure={repr plan.regionFailure}"
    IO.println s!"cellRegionRejected={repr plan.cellRegionRejected}; cellFailure={repr plan.cellFailure}"
    IO.println s!"cellCandidates={repr plan.cellCandidates}; cellInvariants={repr plan.cellInvariants}; cellRejected={repr plan.cellRejected}"
    IO.println s!"PHIS {repr (plan.regionPhis.map (·.slot))}"
    for site in [16441,16515,16531,18197,18236,18252] do
      IO.println s!"LOAD {site}: {repr plan.loads[site]?}"
  let environment : ExecutionEnv := {
    address := 0x1234, origin := 0x80, caller := 0x80, weiValue := 0
    calldata := .empty, code := .empty, codeAddr := 0x1234, gasPrice := 0
    header := default, depth := 0, permitStateMutation := true, blobVersionedHashes := #[]
    fork := .Osaka }
  let accounts := fixtureAccounts
  check (amountsOut == [10,18,30,46] && amountsIn == [3,4,6,10])
    "the independent fixed-reserve recurrence changed"
  if profile == .evm64 then
    -- Preserve the two pre-existing allocator parameters by their actual
    -- roles. Slot numbers may change when another candidate becomes live.
    for header in [15291,15673] do
      check ((plan.regionPhis.filter fun phi =>
        phi.slot.reference.header == header && phi.slot.start == numeral 64 &&
          phi.slot.size == numeral 32 && !phi.incoming.isEmpty).length == 1)
        s!"the existing allocator region at {header} disappeared"
    check (plan.loads.size ≥ 187 && plan.consumers.size ≥ 172)
      "cell invariant attempts regressed the previously closed Router byte claims"
  for (name,selector,header,read,pointerPC,lengthPC,headerLength,bodyLength,expected) in [
      ("getAmountsOut","d06ca61f",16437,16531,16367,16414,16441,16515,amountsOut),
      ("getAmountsIn","1f00ca74",18177,18252,18071,18142,18197,18236,amountsIn)] do
    let pointer := Expr.ref (.word pointerPC)
    let length := Expr.ref (.word lengthPC)
    let payloadSize := Expr.binary 2 length (numeral 32)
    -- Both arrays are dynamically sized. Match the original amounts region
    -- by its exact allocation and extent, rather than counting every array
    -- at this header as if it had the same role.
    let [amountsPhi] := plan.regionPhis.filter (fun phi =>
      phi.slot.reference.header == header && phi.slot.start == add pointer (numeral 32) &&
        phi.slot.size == payloadSize && !phi.incoming.isEmpty) |
      throw (IO.userError s!"{name} did not preserve its complete initialized amounts payload")
    if profile == .evm64 then
      check ((plan.regionPhis.filter fun phi =>
        phi.slot.reference.header == header && phi.slot.start == numeral 160 &&
          phi.slot.size == payloadSize && !phi.incoming.isEmpty).length == 1)
        s!"{name} did not close every incoming edge of the path payload"
      -- Four old metadata phi slots disappear only because their exact
      -- equalities are now inductive memory assertions. Require both the
      -- accepted assertions and the actual published scalar replacements;
      -- every executed assertion is checked again by inspect below.
      for address in [numeral 128,pointer] do
        check (plan.cellInvariants.any fun seed => seed.header == header &&
          seed.cell.address == address && seed.cell.predicate == .equal length)
          s!"{name} lost a metadata region without its exact checked cell replacement"
      for site in [headerLength,bodyLength] do
        check (plan.loads[site]? == some (.word length))
          s!"{name} metadata read {site} did not use the proved length identity"
      -- The recovered core read must use this amounts version, its actual
      -- header induction variable, and the exact 32-byte element window.
      -- A reference to the other array or a residual scratch overlay does
      -- not meet this obligation.
      let expectedRead : Value := .imageSlice
        (.region amountsPhi.slot.reference payloadSize)
        (.binary 2 (.ref (.entry header 0)) (numeral 32)) (numeral 32)
      check (plan.loads[read]? == some expectedRead)
        s!"{name} core read was not the exact indexed amounts-region slice"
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
      value.regionRefs.contains amountsPhi.slot.reference
    IO.println s!"{name}: {checked} byte checkpoints, 4 checked complete-region entries, 3 element reads; region-valued read={indexed}; amounts={expected}"

end Regression.RouterRegionChecks

def main (args : List String) : IO Unit :=
  Regression.RouterRegionChecks.run
    (if args.contains "unrestricted" then .unrestricted else .evm64)
    (args.contains "--diagnostics")
