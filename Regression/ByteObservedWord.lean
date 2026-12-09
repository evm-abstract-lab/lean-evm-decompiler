import Regression.ByteContent
import Decompiler.Memory.ByteObservedWordFacts

namespace Regression.ByteObservedWord

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Item where
  | op (code : UInt8)
  | push (value : Nat)
  | site (name : String) (code : UInt8)
  | label (name : String)
  | target (name : String)

private def push (n : Nat) : List UInt8 :=
  let width := max 1 (n.log2 / 8 + 1)
  UInt8.ofNat (0x5f+width) ::
    (List.range width).map (fun i => UInt8.ofNat (n / 256^(width-1-i)))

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
    pc := pc + match item with | .push n => (push n).length | .target _ => 3 | _ => 1
  let bytes := items.flatMap fun item => match item with
    | .op code | .site _ code => [code]
    | .push n => push n
    | .label _ => [0x5b]
    | .target name => let n := sites.getD name 0; [0x61,UInt8.ofNat (n/256),UInt8.ofNat n]
  return ⟨⟨bytes.toArray⟩,sites⟩

private def planned (fixture : Fixture) : Program × FlowPlan :=
  let program := decompile fullTrace fixture.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  (program,MemoryBytes.analyze program.layout program.source program.sourceSSA ranges)

private def invoke : List Item :=
  [.push 32,.push 128,.push 0,.push 0,.push 0,.push 0x4321,.push 65535,.op 0xf1,.op 0x50]

/-- Start after an ordinary loop with a memory effect, where no complete
    initial image survives. Actual tests take its zero-trip edge. A raw read
    must then observe memory instead of relying on the fresh-frame zero image
    (which can already reconstruct even short CALL output without this rule). -/
private def sparseEntry : List Item := [
  .op 0x34,.label "forget",.op 0x80,.op 0x15,.target "ready",.op 0x57,
  .push 1,.push 768,.op 0x52,.push 1,.op 0x90,.op 0x03,.target "forget",.op 0x56,
  .label "ready",.op 0x50]

private def child (length : Nat) : ByteArray :=
  (assemble [.push ((256^32-1)/255*0xab),.push 0,.op 0x52,
    .push ((256^32-1)/255*0xcd),.push 32,.op 0x52,.push length,.push 0,.op 0xf3]).code

private def output (length : Nat) : ByteArray :=
  ⟨((List.range length).map fun i => if i < 32 then 0xab else 0xcd).toArray⟩

private inductive Mutation where
  | none | disjoint | unknownAlias
  deriving DecidableEq

/-- The CALL's output length is deliberately unobserved. Its first 32-byte
    load therefore needs a real scalar sample even when the child happens to
    return a complete word. A possible intervening alias must invalidate that
    observation; a disjoint store must preserve it. -/
private def repeatedFixture (mutation : Mutation) : Fixture :=
  let write := match mutation with
    | .none => []
    | .disjoint => [.push 7,.push 512,.op 0x52]
    | .unknownAlias => [.push 7,.push 0,.op 0x35,.op 0x52]
  assemble <| sparseEntry ++ invoke ++ [
    .push 128,.site "first" 0x51,.op 0x50] ++ write ++ [
    .push 128,.site "second" 0x51,.op 0x50,
    .push 128,.site "third" 0x51,.op 0x50,
    .push 32,.push 128,.site "result" 0xf3]

private def repeated (entry : Invocation) : IO Unit := do
  for mutation in [Mutation.none,.disjoint,.unknownAlias] do
    let f := repeatedFixture mutation
    let (program,plan) := planned f
    let first := f.sites.getD "first" 0
    let second := f.sites.getD "second" 0
    let third := f.sites.getD "third" 0
    let result := f.sites.getD "result" 0
    check (plan.complete && plan.closed && !plan.loads.contains first &&
      !plan.captures.contains first && !plan.writes.contains first)
      s!"raw producer {first}: complete={plan.complete}, closed={plan.closed}, load={repr plan.loads[first]?}, capture={plan.captures.contains first}, write={plan.writes.contains first}"
    let observed := if mutation == .unknownAlias then second else first
    check ((plan.loads[second]?).isSome == (mutation != .unknownAlias) &&
      plan.loads[third]? == some (.word (.ref (.word observed))) &&
      plan.consumers[result]? == some (.word (.ref (.word observed))))
      "repeated loads failed to preserve, invalidate, or reuse the actual observation"
    if mutation != .unknownAlias then
      check (plan.loads[second]? == some (.word (.ref (.word first))))
        "a later recovered load hid the earlier exact scalar identity"
    for returned in [0,1,31,32,48] do
      for point in (if mutation == .unknownAlias then [0,128,129,512] else [512]) do
        let memory := EVM.State.writeReturn .empty (output returned) 128 32
        let memory := if mutation == .none then memory else
          MachineState.writeBytes memory (IR.be32 7) point
        let expected := MachineState.readPadded memory 128 32
        let input := {entry with
          gas := 1000000
          accounts := entry.accounts.set 0x4321 {Account.empty with code := child returned}
          environment := {entry.environment with weiValue := 0,calldata := IR.be32 (UInt256.ofNat point)}}
        let seen ← IO.mkRef ([] : List Nat)
        let _ ← ByteContent.inspect program plan input fun pc _ _ bytes => do
          if pc == second || pc == third || pc == result then
            check (bytes == expected) "observed word differed from the concrete post-write bytes"
            seen.modify (pc :: ·)
        check ((← seen.get).contains third && (← seen.get).contains result)
          "the repeated-read observations were never exercised"
        let final ← Regression.MemorySSA.execute program input
        check (final.halt == .Returned && final.world.hReturn == expected)
          "observed-word presentation disagreed with the reference EVM return"

/-- The child changes storage on every invocation and returns the new value.
    Both MLOAD PCs are revisited. Only the second load may use this iteration's
    first observation; a source PC alone cannot freeze last iteration's word. -/
private def revisitedFixture : Fixture := assemble <| [
  .op 0x34,.push 3,.op 0x16,.push 0,
  .label "loop",.op 0x81,.op 0x81,.op 0x10,.op 0x15,.target "exit",.op 0x57] ++
  invoke ++ [
  .push 128,.site "first" 0x51,.op 0x50,
  .push 128,.site "second" 0x51,.op 0x50,
  .push 1,.op 0x01,.target "loop",.op 0x56,
  .label "exit",.op 0x50,.op 0x50,.op 0x00]

private def revisited (entry : Invocation) : IO Unit := do
  let f := revisitedFixture
  let (program,plan) := planned f
  let first := f.sites.getD "first" 0
  let second := f.sites.getD "second" 0
  check (plan.complete && plan.closed && !plan.loads.contains first &&
    plan.loads[second]? == some (.word (.ref (.word first))))
    "revisited raw loads reused an old producer or lost their current observation"
  let counterChild := Hex.hexToBytes "5f54600101805f555f5260205ff3"
  for trips in [0,1,3] do
    let input := {entry with
      gas := 1000000
      accounts := entry.accounts.set 0x4321 {Account.empty with code := counterChild}
      environment := {entry.environment with weiValue := UInt256.ofNat trips}}
    let seen ← IO.mkRef 0
    let _ ← ByteContent.inspect program plan input fun pc _ _ bytes => do
      if pc == second then
        let visit := (← seen.get)+1
        check (bytes == IR.be32 (UInt256.ofNat visit))
          "one MLOAD PC named bytes sampled in a different loop iteration"
        seen.set visit
    check ((← seen.get) == trips) "the dynamic observation revisit was not exercised"
    let final ← Regression.MemorySSA.execute program input
    check ((final.world.accountMap 0x4321).storage 0 == UInt256.ofNat trips)
      "the reference execution did not perform each changing child call"

/-- Reads beyond allocation still sample a complete zero-padded word and
    preserve that fact when a later read grows the active memory watermark. -/
private def padded (entry : Invocation) : IO Unit := do
  let f := assemble <| sparseEntry ++ [
    .push 15,.site "first" 0x51,.op 0x50,
    .push 512,.site "expand" 0x51,.op 0x50,
    .push 15,.site "second" 0x51,.op 0x50,
    .push 32,.push 15,.site "result" 0xf3]
  let (program,plan) := planned f
  let first := f.sites.getD "first" 0
  let second := f.sites.getD "second" 0
  check (!plan.loads.contains first && !plan.loads.contains (f.sites.getD "expand" 0) &&
    plan.loads[second]? == some (.word (.ref (.word first))))
    "allocation growth erased an unchanged zero-padded observation"
  let input := {entry with gas := 1000000,environment := {entry.environment with weiValue := 0}}
  check ((← ByteContent.inspect program plan input) == 2)
    "zero-padded observations were not compared at both consumers"

def run (entry : Invocation) : IO Unit := do
  repeated entry
  revisited entry
  padded entry

end Regression.ByteObservedWord
