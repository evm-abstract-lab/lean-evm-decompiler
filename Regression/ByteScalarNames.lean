import Regression.ByteContent
import Decompiler.Memory.ByteScalarNames

namespace Regression.ByteScalarNames

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Item where
  | op (opcode : UInt8)
  | push (value : Nat)
  | site (name : String) (opcode : UInt8)
  | label (name : String)
  | target (name : String)

private structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

private def assemble (items : List Item) : Fixture := Id.run do
  let mut sites : Std.HashMap String Nat := {}
  let mut pc := 0
  for item in items do
    match item with
    | .site name _ | .label name => sites := sites.insert name pc
    | _ => pure ()
    pc := pc + match item with | .push _ | .target _ => 3 | _ => 1
  let push (value : Nat) := [0x61,UInt8.ofNat (value/256),UInt8.ofNat value]
  let code := items.flatMap fun item => match item with
    | .op opcode | .site _ opcode => [opcode]
    | .push value => push value
    | .target label => push (sites.getD label 0)
    | .label _ => [0x5b]
  return ⟨⟨code.toArray⟩,sites⟩

private def calculation (name : String) : List Item :=
  [.op 0x5f,.op 0x54,.push 1,.op 1,.push 2,.site name 2]

private def fromStack (name : String) : List Item :=
  [.op 0x80,.push 1,.op 1,.push 2,.site name 2]

private def output : List Item :=
  [.op 0x80,.op 0x5f,.push 128,.site "copy" 0x37,.push 128,.site "return" 0xf3]

private def planned (fixture : Fixture) : Program × FlowPlan :=
  let p := decompile fullTrace fixture.code
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  (p,MemoryBytes.analyze p.layout p.source p.sourceSSA ranges)

private def inputFor (entry : Invocation) (p : Program) (stored : Nat) (wei : Nat := 0) : Invocation :=
  let account := {Account.empty with code := p.source,storage := Account.empty.storage.set 0 (UInt256.ofNat stored)}
  {entry with
    accounts := entry.accounts.set entry.environment.address account
    environment := {entry.environment with
      weiValue := UInt256.ofNat wei
      calldata := ⟨(List.range 128).toArray.map UInt8.ofNat⟩}}

private def executeBytes (p : Program) (plan : FlowPlan) (input : Invocation) (size : Nat) : IO Unit := do
  check (plan.complete && plan.closed) "named-scalar byte analysis did not close"
  check ((← Regression.ByteContent.inspect p plan input) > 0)
    "the named byte operand was not checked at a real memory consumer"
  let result ← Regression.MemorySSA.execute p input
  check (result.world.hReturn == MachineState.readPadded input.environment.calldata 0 size)
    "named byte lengths changed the returned calldata window"

private def repeated (entry : Invocation) : IO Unit := do
  -- The first calculation is physically discarded. Its value must be
  -- revived when later byte consumers and an identical computation name it.
  let fixture := assemble (calculation "first" ++ [.op 0x50] ++ calculation "second" ++ output)
  let (p,plan) := planned fixture
  let first := fixture.sites.getD "first" 0
  let second := fixture.sites.getD "second" 0
  let exit := fixture.sites.getD "return" 0
  check (plan.scalarAliases[second]? == some (.ref (.word first)))
    "an identical pure formula did not reuse its earlier evaluated result"
  check ((plan.consumers[exit]?).any fun value => value.exprs.contains (.ref (.word first)))
    "a recovered byte length repeated its expanded formula instead of its available value"
  for stored in [0,1,4,15] do executeBytes p plan (inputFor entry p stored) (2*(stored+1))

private def branches (entry : Invocation) : IO Unit := do
  for common in [false,true] do
    let first := fromStack "first" ++ [.op 0x50]
    let fixture := assemble <|
      [.op 0x5f,.op 0x54] ++ (if common then first else []) ++
      [.op 0x34,.target "skip",.op 0x57] ++ (if common then [] else first) ++
      [.target "join",.op 0x56,.label "skip",.op 0x5f,.op 0x50,.label "join"] ++
      fromStack "second" ++ output
    let (p,plan) := planned fixture
    let first := fixture.sites.getD "first" 0
    let second := fixture.sites.getD "second" 0
    let «alias» := plan.scalarAliases[second]?
    check (if common then «alias» == some (.ref (.word first)) else «alias».isNone)
      "a scalar name was lost across both arms or leaked out of just one arm"
    for wei in [0,1] do executeBytes p plan (inputFor entry p 4 wei) 10

private def storageVersions (entry : Invocation) : IO Unit := do
  for call in [false,true] do
    let effect := if call then
        [.op 0x5f,.op 0x5f,.op 0x5f,.op 0x5f,.push 0x4321,.push 65535,.op 0xf4,.op 0x50]
      else [.push 9,.op 0x5f,.op 0x55]
    let fixture := assemble (calculation "first" ++ [.op 0x50] ++ effect ++ calculation "second" ++ output)
    let (p,plan) := planned fixture
    let first := fixture.sites.getD "first" 0
    let second := fixture.sites.getD "second" 0
    check (plan.scalarAliases[second]? != some (.ref (.word first)))
      "a pure formula reused an earlier storage version after a write or delegated call"
    let child := {Account.empty with code := Hex.hexToBytes "60095f5500"}
    let input := inputFor entry p 4
    let input := {input with accounts := input.accounts.set 0x4321 child}
    executeBytes p plan input 20

private def backwardHelper (entry : Invocation) : IO Unit := do
  -- Byte offsets are not execution order: the caller computes a value at a
  -- larger PC, then invokes this earlier RETURN helper with the saved size.
  let fixture := assemble <|
    [.target "caller",.op 0x56,.label "helper",.push 128,.site "return" 0xf3,.label "caller"] ++
    calculation "first" ++ [.op 0x80,.op 0x5f,.push 128,.site "copy" 0x37,.target "helper",.op 0x56]
  let (p,plan) := planned fixture
  let first := fixture.sites.getD "first" 0
  let exit := fixture.sites.getD "return" 0
  check (exit < first && (plan.scalarNames[exit]?).any (·.any fun name => name.2 == first))
    "scalar availability incorrectly used increasing byte offsets as execution order"
  check ((plan.consumers[exit]?).any fun value => value.exprs.contains (.ref (.word first)))
    "an earlier RETURN helper lost its caller's available length formula"
  for stored in [0,4,15] do executeBytes p plan (inputFor entry p stored) (2*(stored+1))

private def loopSamples (entry : Invocation) : IO Unit := do
  let fixture := assemble <|
    [.push 3,.label "loop"] ++ calculation "first" ++ [.op 0x5f,.op 0x52] ++
    calculation "second" ++ [.op 0x5f,.site "store" 0x52] ++
    [.op 0x5f,.op 0x54,.push 1,.op 1,.op 0x5f,.op 0x55,
     .push 1,.op 0x90,.op 3,.op 0x80,.target "loop",.op 0x57,.op 0x50,
     .push 32,.op 0x5f,.site "return" 0xf3]
  let (p,plan) := planned fixture
  let first := fixture.sites.getD "first" 0
  let second := fixture.sites.getD "second" 0
  check (plan.scalarAliases[first]?.isNone &&
    plan.scalarAliases[second]? == some (.ref (.word first)))
    "a loop reused a previous iteration's first calculation or lost its current local identity"
  for stored in [0,4] do
    let input := inputFor entry p stored
    check ((← Regression.ByteContent.inspect p plan input) > 0)
      "the repeated loop byte value was not inspected"
    let result ← Regression.MemorySSA.execute p input
    check (result.world.hReturn == IR.be32 (UInt256.ofNat (2*(stored+3))))
      "a loop byte capture reused a scalar value from an earlier iteration"

def run (entry : Invocation) : IO Unit := do
  repeated entry
  branches entry
  storageVersions entry
  backwardHelper entry
  loopSamples entry

end Regression.ByteScalarNames
