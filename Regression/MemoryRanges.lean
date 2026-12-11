import Regression.MemorySSA
import Decompiler.Memory.RangeFlow

namespace Regression.MemoryRanges
open Decompiler EvmSemantics EVM

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- The new reading analysis cannot replace the actual output or select a
    different executor. These statements include arbitrary edited HIR bodies. -/
example (source : ByteArray) (p : Program) :
    ((Pass.propagateMemoryRanges fullTrace).run source p).toHIR = p.toHIR := rfl

example (source : ByteArray) (p : Program) :
    prepare ((Pass.propagateMemoryRanges fullTrace).run source p) = prepare p := rfl

example (p : Program) (budget : Nat) :
    (prepareReading p budget).program.toHIR = p.toHIR := rfl

example (p : Program) (budget : Nat) :
    prepare (prepareReading p budget).program = prepare p := rfl

/-- Fixture labels are assembled independently of the analysis. All PUSHes
    use PUSH2 so inserting a block cannot accidentally keep a special PC. -/
private inductive Item where
  | op (byte : UInt8)
  | push (value : Nat)
  | target (name : String)
  | label (name : String)
  | site (name : String) (byte : UInt8)

private structure Fixture where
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

private def sitePC (f : Fixture) (name : String) := f.sites.getD name 0

/-- The stored length is an arbitrary calldata word divided by two. Its
    rounded allocation starts after the length field, without knowing the
    input value. A real JUMP separates the producer and its later use. -/
private def allocation (field : Nat) : Fixture := assemble [
  .push 2, .push 0, .op 0x35, .op 0x04,
  .op 0x80, .push field, .site "length" 0x52,
  .push 31, .op 0x01, .push 32, .op 0x90, .op 0x04,
  .push 32, .op 0x02, .push (field+32), .op 0x01,
  .op 0x80, .push 64, .op 0x52,
  .push 32, .op 0x90, .site "dynamic" 0x52,
  .target "exit", .op 0x56, .label "exit",
  .push field, .site "load" 0x51, .op 0x00]

/-- Every iteration writes one word after the header. The unsigned continue
    condition must constrain the next pointer before it returns to the loop
    head; merely enumerating two or three offsets is insufficient. -/
private def copyingLoop (field : Nat) : Fixture := assemble [
  .push 2, .push 0, .op 0x35, .op 0x04,
  .op 0x80, .push field, .site "length" 0x52,
  .push (field+32), .op 0x01, .push (field+32),
  .label "loop", .push 9, .op 0x81, .site "dynamic" 0x52,
  .push 32, .op 0x01, .op 0x80, .op 0x82, .op 0x11, .op 0x15,
  .target "exit", .op 0x57, .target "loop", .op 0x56,
  .label "exit", .op 0x50, .op 0x50,
  .push field, .site "load" 0x51, .op 0x00]

private def wrapping : Fixture := assemble [
  .push 42, .push 96, .site "old" 0x52,
  .push 9, .push 128, .push 0, .op 0x35, .op 0x01,
  .site "dynamic" 0x52, .push 96, .site "load" 0x51, .op 0x00]

private def partialWrite : Fixture := assemble [
  .push 42, .push 96, .site "old" 0x52,
  .push 170, .push 127, .op 0x53,
  .push 96, .site "load" 0x51, .op 0x00]

private def callOutput : Fixture := assemble [
  .push 42, .push 96, .site "old" 0x52,
  .push 32, .push 96, .push 0, .push 0, .push 0, .push 5, .push 10000,
  .op 0xf1, .op 0x50, .push 96, .site "load" 0x51, .op 0x00]

private def planFor (p : Program) : IO MemoryRangeFlow.Plan := do
  let prepared := prepareReading p
  let some plan := prepared.program.memoryRanges | throw (IO.userError "missing on-demand memory-range plan")
  check (plan.matchesBody p.executable) "range plan does not match the actual HIR body"
  return plan

private def withInput (entry : Invocation) (n : UInt256) : Invocation :=
  {entry with environment := {entry.environment with calldata := IR.be32 n}}

private def genericForwarding (entry : Invocation) : IO Unit := do
  for field in [96,160] do
    for fixture in [allocation field,copyingLoop field] do
      let p := decompile fullTrace fixture.code
      let plan ← planFor p
      let rows := plan.rows
      let sources := (rows[sitePC fixture "load"]?.getD default).sources
      check (sources == [sitePC fixture "length"])
        s!"lost the length definition across dynamic writes at field {field}: {sources}"
      check ((rows[sitePC fixture "dynamic"]?.getD default).range.lo ≥ field+32)
        "the dynamic write has no lower address bound"
      for n in [0,1,4,32,65,129] do
        let final ← Regression.MemorySSA.execute p (withInput entry (UInt256.ofNat (2*n))) (fuel := 1024)
        check (final.halt == .Success && final.values.observe == [UInt256.ofNat n])
          "dynamic allocation or copying overwrote its own length header"

private def rejectClobbers (entry : Invocation) : IO Unit := do
  for fixture in [wrapping,partialWrite,callOutput] do
    let p := decompile fullTrace fixture.code
    let plan ← planFor p
    check (!(plan.rows[sitePC fixture "load"]?.getD default).sources.contains (sitePC fixture "old"))
      "a possible overlapping write retained the old defining store"
  let p := decompile fullTrace wrapping.code
  -- Adding 128 to this word wraps to 96, so the dynamic store really does
  -- replace the header. A naive non-negative-offset rule would return 42.
  let wrapped ← Regression.MemorySSA.execute p (withInput entry (UInt256.ofNat (UInt256.size-32)))
  check (wrapped.values.observe == [9]) "256-bit wrapped address failed to overwrite the header"
  let separate ← Regression.MemorySSA.execute p (withInput entry 0)
  check (separate.values.observe == [42]) "nonoverlapping dynamic write changed the header"
  let partial_ ← Regression.MemorySSA.execute (decompile fullTrace partialWrite.code) entry
  check (partial_.values.observe == [170]) "partial byte overwrite reused a stale word"
  let jump := decompile fullTrace (Hex.hexToBytes "5f355660075f525b5f5100")
  let plan ← planFor jump
  check ((plan.rows[9]?.getD default).sources.isEmpty)
    "an unknown jump bypassing the store acquired its definition"
  -- A shared helper executes CALLDATALOAD at the same PC twice. A retained
  -- comparison of the first result must not constrain the second result.
  let repeated := decompile fullTrace (Hex.hexToBytes
    "61002a61006052610011610000610033565b61007f9011610021610020610033565b9061002857005b610009905261006051005b359056")
  let repeatedPlan ← planFor repeated
  let repeatedRows := repeatedPlan.rows
  check ((repeatedRows[49]?.getD default).sources.isEmpty)
    "a predicate for an older dynamic value refined a repeated producer"
  let input := {entry with environment := {entry.environment with calldata := IR.be32 128 ++ IR.be32 96}}
  let repeatedFinal ← Regression.MemorySSA.execute repeated input
  check (repeatedFinal.values.observe == [9])
    "repeated source PC kept a stale comparison or an overwritten header"

private def pad (data : ByteArray) : ByteArray :=
  data ++ ⟨Array.replicate ((32-data.size%32)%32) 0⟩

/-- Construct both Solidity storage encodings, including strings longer than
    the deployed WETH symbol. The bytecode analysis must not assume the live
    mainnet storage value is always the four-byte string WETH. -/
private def stringAccount (p : Program) (slot : UInt256) (data : ByteArray) : Account := Id.run do
  let mut storage := Account.empty.storage
  if data.size < 32 then
    let word := data ++ ⟨Array.replicate (31-data.size) 0⟩ ++ ⟨#[UInt8.ofNat (2*data.size)]⟩
    storage := storage.set slot (UInt256.ofNat (Data.Bytes.bytesToBigEndianNat word))
  else
    storage := storage.set slot (UInt256.ofNat (2*data.size+1))
    let root := keccak256 (IR.be32 slot)
    let padded := pad data
    for i in [:padded.size/32] do
      let word := padded.extract (32*i) (32*i+32)
      storage := storage.set (root+UInt256.ofNat i) (UInt256.ofNat (Data.Bytes.bytesToBigEndianNat word))
  return {Account.empty with code := p.source,storage}

private def wethStrings (entry : Invocation) : IO Unit := do
  let source := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let p := decompile fullTrace source
  let plan ← planFor p
  let rows := plan.rows
  for pc in [774,783] do
    check ((rows[pc]?.getD default).sources == [2914])
      s!"WETH symbol length at PC {pc} is not connected to its defining store"
  for (selector,slot) in [("95d89b41",(1 : UInt256)),("06fdde03",(0 : UInt256))] do
    for size in [0,4,31,32,65] do
      let data : ByteArray := ⟨(Array.range size).map (fun n => UInt8.ofNat (65+n%26))⟩
      let input := {entry with
        accounts := entry.accounts.set entry.environment.address (stringAccount p slot data)
        environment := {entry.environment with calldata := Hex.hexToBytes selector}}
      let final ← Regression.MemorySSA.execute p input (fuel := 2048)
      check (final.halt == .Returned &&
        final.world.hReturn == IR.be32 32 ++ IR.be32 (UInt256.ofNat size) ++ pad data)
        s!"WETH string result changed for selector {selector}, length {size}"

private def invalidation : IO Unit := do
  let fixture := allocation 96
  let p := decompile fullTrace fixture.code
  check (p.memoryRanges.isNone && p.memoryRangeReport.isNone)
    "execution/IR/SSA preparation ran the reading-only range analysis"
  let plan ← planFor p
  let changedStatements := p.executable.statements.modify 0 (fun i => {i with action := .constant 0})
  let changed := {p.executable with statements := changedStatements}
  check (!plan.matchesBody changed) "edited actual HIR reused a stale range certificate"
  let (limited,report) := MemoryRangeFlow.analyze p.executable 1
  check (limited.isNone && report.status == .budget)
    "an unfinished range search published an unconditional forwarding plan"
  let prepared := prepareReading p (rangeBudget := 0)
  check (prepared.program.memoryRanges.isNone &&
    prepared.program.memoryRangeReport.any (·.status == .budget))
    "a zero reading budget ran a full search or retained partial range facts"

def run (entry : Invocation) : IO Unit := do
  genericForwarding entry
  rejectClobbers entry
  wethStrings entry
  invalidation

end Regression.MemoryRanges
