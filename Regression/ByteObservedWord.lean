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
  | none | disjoint | unknownAlias | unknownByteAlias
  deriving DecidableEq

/-- The CALL's output length is deliberately unobserved. Its first 32-byte
    load therefore needs a real scalar sample even when the child happens to
    return a complete word. A store at an unknown address may overwrite any
    part of the sample. The next read must apply that actual write to the
    old bytes. A disjoint store preserves the original scalar identity. -/
private def repeatedFixture (mutation : Mutation) : Fixture :=
  let write := match mutation with
    | .none => []
    | .disjoint => [.push 7,.push 512,.op 0x52]
    | .unknownAlias | .unknownByteAlias =>
      [.push (if mutation == .unknownByteAlias then 0x107 else 7),.push 0,
       .site "destination" 0x35,.site "store" (if mutation == .unknownByteAlias then 0x53 else 0x52)]
  assemble <| sparseEntry ++ invoke ++ [
    .push 128,.site "first" 0x51,.op 0x50] ++ write ++ [
    .push 128,.site "second" 0x51,.op 0x50,
    .push 128,.site "third" 0x51,.op 0x50,
    .push 32,.push 128,.site "result" 0xf3]

/-- The first read covers [128, 160). Reconstruct exactly that window by
    applying the captured store at its actual runtime destination. -/
private def patchedWord (fixture : Fixture) (first width : Nat) : Value :=
  ByteRegionPatch.value (.word (.ref (.word first))) (numeral 128) (numeral 32)
    (.ref (.word (fixture.sites.getD "destination" 0)))
    (.saved (fixture.sites.getD "store" 0) (numeral width))

private def repeated (entry : Invocation) : IO Unit := do
  for mutation in [Mutation.none,.disjoint,.unknownAlias,.unknownByteAlias] do
    let f := repeatedFixture mutation
    let (program,plan) := planned f
    let first := f.sites.getD "first" 0
    let second := f.sites.getD "second" 0
    let third := f.sites.getD "third" 0
    let result := f.sites.getD "result" 0
    check (plan.complete && plan.closed && !plan.loads.contains first &&
      !plan.captures.contains first && !plan.writes.contains first)
      s!"raw producer {first}: complete={plan.complete}, closed={plan.closed}, load={repr plan.loads[first]?}, capture={plan.captures.contains first}, write={plan.writes.contains first}"
    let «alias» := mutation == .unknownAlias || mutation == .unknownByteAlias
    let old : Value := .word (.ref (.word first))
    if «alias» then
      let store := f.sites.getD "store" 0
      let width := if mutation == .unknownByteAlias then 1 else 32
      -- The old scalar alone is stale when the address overlaps. The exact
      -- replacement combines it with the bytes captured at the physical store.
      check (plan.writes.contains store && plan.captures.contains store &&
        plan.loads[second]? == some (patchedWord f first width))
        s!"read {second} lost its {width}-byte write at {store}: {repr plan.loads[second]?}"
    else
      check (plan.loads[second]? == some old)
        "a later recovered load hid the earlier exact scalar identity"
    let observed := if «alias» then second else first
    check (plan.loads[third]? == some (.word (.ref (.word observed))) &&
      plan.consumers[result]? == some (.word (.ref (.word observed))))
      "the later read or return failed to reuse the current sampled word"
    for returned in [0,1,31,32,48] do
      -- A word write at 127 straddles the left edge, while a write at 159
      -- can change only the last sampled byte. Also cover exact and disjoint writes.
      for point in (if «alias» then [0,127,128,129,159,512] else [512]) do
        let memory := EVM.State.writeReturn .empty (output returned) 128 32
        let written := if mutation == .unknownByteAlias then ByteArray.mk #[7] else IR.be32 7
        let memory := if mutation == .none then memory else
          MachineState.writeBytes memory written point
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
        check ((← seen.get) == [result,third,second])
          "the recovered read, subsequent read, and return did not all execute"
        let final ← Regression.MemorySSA.execute program input
        check (final.halt == .Returned && final.world.hReturn == expected)
          "observed-word presentation disagreed with the reference EVM return"

/-- The child changes storage on every invocation and returns the new value.
    The optional byte store writes the current loop counter. Revisiting the
    same PCs must refresh both the sampled child output and the store capture. -/
private def revisitedFixture (writeByte : Bool) : Fixture :=
  let write : List Item := if writeByte then
    [.op 0x80,.push 0,.site "destination" 0x35,.site "store" 0x53] else []
  assemble <| [
    .op 0x34,.push 3,.op 0x16,.push 0,
    .label "loop",.op 0x81,.op 0x81,.op 0x10,.op 0x15,.target "exit",.op 0x57] ++
    invoke ++ [.push 128,.site "first" 0x51,.op 0x50] ++ write ++ [
    .push 128,.site "second" 0x51,.op 0x50,
    .push 1,.op 0x01,.target "loop",.op 0x56,
    .label "exit",.op 0x50,.op 0x50,.op 0x00]

private def revisited (entry : Invocation) : IO Unit := do
  let counterChild := Hex.hexToBytes "5f54600101805f555f5260205ff3"
  for writeByte in [false,true] do
    let f := revisitedFixture writeByte
    let (program,plan) := planned f
    let first := f.sites.getD "first" 0
    let second := f.sites.getD "second" 0
    let read := if writeByte then patchedWord f first 1 else .word (.ref (.word first))
    check (plan.complete && plan.closed && !plan.loads.contains first && plan.loads[second]? == some read)
      "revisited raw loads reused an old producer or lost their current observation"
    let calldata := if writeByte then IR.be32 128 else entry.environment.calldata
    for trips in [0,1,3] do
      let input := {entry with
        gas := 1000000
        accounts := entry.accounts.set 0x4321 {Account.empty with code := counterChild}
        environment := {entry.environment with weiValue := UInt256.ofNat trips,calldata}
      }
      let seen ← IO.mkRef 0
      let _ ← ByteContent.inspect program plan input fun pc _ _ bytes => do
        if pc == second then
          let visit := (← seen.get)+1
          let sampled := IR.be32 (UInt256.ofNat visit)
          -- The child puts its fresh value in the last byte. The current
          -- iteration writes its zero-based counter to the first byte.
          let expected := if writeByte then
            MachineState.writeBytes sampled (ByteArray.mk #[UInt8.ofNat (visit-1)]) 0 else sampled
          check (bytes == expected) "one MLOAD PC used bytes captured in a different loop iteration"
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

/-- Exact byte knowledge is not necessarily a decoded scalar identity. A
    partial CALL result has a complete fresh-frame byte expression, but its
    first decode must be sampled before a later load can name that word. -/
private def resolved (entry : Invocation) : IO Unit := do
  let f := assemble <| invoke ++ [
    .push 128,.site "first" 0x51,.op 0x50,
    .push 128,.site "second" 0x51,.op 0x50,
    .push 32,.push 128,.site "result" 0xf3]
  let (program,plan) := planned f
  let first := f.sites.getD "first" 0
  let second := f.sites.getD "second" 0
  let some original := plan.loads[first]? |
    throw (IO.userError "the first short-CALL word lost its exact byte expression")
  check (!original.exprs.contains (.ref (.word first)) &&
    plan.loads[second]? == some (.word (.ref (.word first))) &&
    !plan.scalarAliases.contains first)
    "a byte-recovered decode failed to establish its actual sampled scalar"
  let text := render program
  check (text.contains s!"v{first} = decode32(")
    "the observed producer's actual decode disappeared from the reading program"
  for returned in [0,1,31,32,48] do
    let input := {entry with
      gas := 1000000
      accounts := entry.accounts.set 0x4321 {Account.empty with code := child returned}}
    let seen ← IO.mkRef ([] : List Nat)
    let result := f.sites.getD "result" 0
    let _ ← ByteContent.inspect program plan input fun pc _ _ _ => do
      if pc == first || pc == second || pc == result then seen.modify (pc :: ·)
    check ((← seen.get) == [result,second,first])
      "both recovered decodes and the final byte consumer were not executed"
  -- Already decoded stores and zero bytes keep their more precise scalar
  -- identities. The new observation must not replace these with a sample.
  for stored in [false,true] do
    let initialized : List Item := if stored then [.push 42,.push 128,.op 0x52] else []
    let known := assemble <| initialized ++ [
      .push 128,.site "first" 0x51,.op 0x50,
      .push 128,.site "second" 0x51,.op 0x50,
      .push 32,.push 128,.site "result" 0xf3]
    let (program,plan) := planned known
    let expected := numeral (if stored then 42 else 0)
    check (plan.scalarAliases[known.sites.getD "first" 0]? == some expected &&
      plan.scalarAliases[known.sites.getD "second" 0]? == some expected)
      "word observations obscured an already decoded constant or zero"
    check ((← ByteContent.inspect program plan {entry with gas := 1000000}) == 3)
      "known scalar reads were not checked against concrete memory"

/-- The first metadata read is already recovered from copied bytes. Its
    actual scalar is range-checked, then read again before allocating and
    initializing a dynamic array. Losing that identity invents a zero-length
    skip path with no complete region at the following ordinary compute loop.
    The real conditions, copy and backedge are all in the bytecode. -/
private def guardedArrayFixture : Fixture := assemble [
  .push 32,.push 0,.push 128,.op 0x37,
  .push 128,.site "first" 0x51,
  .op 0x80,.push 2,.op 0x90,.op 0x10,.target "bad",.op 0x57,
  .op 0x80,.push 4,.op 0x90,.op 0x11,.target "bad",.op 0x57,.op 0x50,
  .push 128,.site "second" 0x51,
  .op 0x80,.op 0x15,.target "skip",.op 0x57,
  .op 0x80,.push 32,.op 0x02,.push 32,.push 256,.op 0x37,
  .label "skip",.push 0,
  .label "loop",.op 0x81,.op 0x81,.op 0x10,.op 0x15,.target "exit",.op 0x57,
  .op 0x80,.push 32,.op 0x02,.push 256,.op 0x01,
  .op 0x80,.site "element" 0x51,.push 1,.op 0x01,.op 0x90,.op 0x52,
  .push 1,.op 0x01,.target "loop",.op 0x56,
  .label "exit",.op 0x50,.push 32,.op 0x02,.push 256,.site "result" 0xf3,
  .label "bad",.push 0,.push 0,.op 0xfd]

private def guardedArray (entry : Invocation) : IO Unit := do
  let f := guardedArrayFixture
  let (program,plan) := planned f
  let first := f.sites.getD "first" 0
  let second := f.sites.getD "second" 0
  let header := f.sites.getD "loop" 0
  let element := f.sites.getD "element" 0
  let result := f.sites.getD "result" 0
  check (plan.complete && plan.closed && plan.loops.isEmpty &&
    plan.loads.contains first && plan.loads[second]? == some (.word (.ref (.word first))) &&
    plan.regionPhis.any (fun phi => phi.slot.reference.header == header &&
      phi.slot.start == numeral 256 && constant phi.slot.size == none) &&
    (plan.loads[element]?).any (fun value => !value.regionRefs.isEmpty) &&
    plan.consumers.contains result)
    "a recovered metadata decode did not carry its checked length into the complete array loop"
  check ((render program).contains s!"v{first} = decode32(")
    "the range-checked metadata sample has no actual decoded definition"
  for count in [0,1,2,3,4,5] do
    let initial : ByteArray := ⟨((List.range (32*count)).map fun i => UInt8.ofNat (i*7+11)).toArray⟩
    let input := {entry with
      gas := 1000000
      environment := {entry.environment with calldata := IR.be32 (UInt256.ofNat count) ++ initial}}
    let mut expected := initial
    for i in [:count] do
      expected := MachineState.writeBytes expected
        (IR.be32 (UInt256.add (MachineState.readWord expected (32*i)) 1)) (32*i)
    let seen ← IO.mkRef false
    let _ ← ByteContent.inspect program plan input fun pc _ _ bytes => do
      if pc == result then
        check (bytes == expected) "the guarded loop returned an obsolete or incomplete array version"
        seen.set true
    let accepted := 2 ≤ count && count ≤ 4
    check ((← seen.get) == accepted) "metadata guards admitted a rejected array length"
    let final ← Regression.MemorySSA.execute program input
    check (if accepted then final.halt == .Returned && final.world.hReturn == expected
      else final.halt == .Reverted)
      "the observed metadata bounds changed the actual reference execution"

private inductive RelativeMutation where
  | element | payload | overlapping | independent | freePointer | unboundedPayload
  deriving DecidableEq, Repr

/-- The prefix pointer comes from an unbounded input word. After the sparse
    loop, the first MLOAD is an actual observation. A following element or
    bounded payload starts at p+32 in word arithmetic, whereas the other
    variants must invalidate that observation. In particular a store at 64
    may really overwrite it: there is no assumed allocator lower bound. -/
private def relativeFixture (mutation : RelativeMutation) : Fixture :=
  let write : List Item := match mutation with
    | .element | .overlapping => [
      .push 7,.op 0x81,.push (if mutation == .element then 32 else 31),.op 0x01,.op 0x52]
    | .independent => [.push 7,.push 32,.op 0x35,.op 0x52]
    | .freePointer => [.push 7,.push 64,.op 0x52]
    | .payload | .unboundedPayload =>
      [.push 64,.op 0x35] ++ (if mutation == .payload then [.push 255,.op 0x16] else []) ++
      [.push 96,.op 0x82,.push 32,.op 0x01,.op 0x37]
  assemble <| [.push 77,.push 0,.op 0x35,.op 0x52] ++ sparseEntry ++ [
    .push 0,.op 0x35,.op 0x80,.site "first" 0x51,.op 0x50] ++ write ++ [
    .op 0x80,.site "second" 0x51,.op 0x50,
    .op 0x80,.site "third" 0x51,.op 0x50,
    .push 32,.op 0x90,.site "result" 0xf3]

private def relativeWrites (entry : Invocation) : IO Unit := do
  for mutation in [RelativeMutation.element,.payload,.overlapping,.independent,
      .freePointer,.unboundedPayload] do
    let f := relativeFixture mutation
    let (program,plan) := planned f
    let first := f.sites.getD "first" 0
    let second := f.sites.getD "second" 0
    let third := f.sites.getD "third" 0
    let result := f.sites.getD "result" 0
    let preserves := mutation == .element || mutation == .payload
    let sample := if preserves then first else second
    check (plan.complete && plan.closed && !plan.loads.contains first &&
      (plan.loads[second]?).isSome == preserves &&
      plan.loads[third]? == some (.word (.ref (.word sample))) &&
      plan.consumers[result]? == some (.word (.ref (.word sample))) &&
      (!preserves || plan.loads[second]? == some (.word (.ref (.word first)))))
      s!"relative writer retained the wrong metadata sample ({repr mutation}): first={repr plan.loads[first]?}; second={repr plan.loads[second]?}; third={repr plan.loads[third]?}"
    let copied : ByteArray := ⟨((List.range 47).map fun i => UInt8.ofNat (i*3+9)).toArray⟩
    for pointer in [0,33,64,128,255] do
      let other := if pointer == 64 then 64 else pointer+1
      let calldata := IR.be32 (UInt256.ofNat pointer) ++ IR.be32 (UInt256.ofNat other) ++
        IR.be32 47 ++ copied
      let initial := MachineState.writeBytes .empty (IR.be32 77) pointer
      let finalMemory := match mutation with
        | .payload | .unboundedPayload => MachineState.writeBytes initial copied (pointer+32)
        | .element => MachineState.writeBytes initial (IR.be32 7) (pointer+32)
        | .overlapping => MachineState.writeBytes initial (IR.be32 7) (pointer+31)
        | .independent => MachineState.writeBytes initial (IR.be32 7) other
        | .freePointer => MachineState.writeBytes initial (IR.be32 7) 64
      let expected := MachineState.readPadded finalMemory pointer 32
      let input := {entry with
        gas := 1000000
        environment := {entry.environment with weiValue := 0,calldata := calldata}}
      let observed ← IO.mkRef ([] : List Nat)
      let _ ← ByteContent.inspect program plan input fun pc _ _ bytes => do
        if pc == second || pc == third || pc == result then
          check (bytes == expected) "metadata sample changed across a supposedly separated write"
          observed.modify (pc :: ·)
      check ((← observed.get).contains third && (← observed.get).contains result)
        "the post-write metadata sample was never checked at a real consumer"
      let final ← MemorySSA.execute program input
      check (final.halt == .Returned && final.world.hReturn == expected)
        "relative-window recovery changed the physical EVM return bytes"

private def relativeBoundaries : IO Unit := do
  let p := Expr.ref (.word 11)
  let q := Expr.binary 1 p (numeral 32)
  check (ByteModularSeparation.disjoint [] p (numeral 32) q (numeral 96))
    "adjacent symbolic windows still require an unnecessary base upper bound"
  let d := Expr.ref (.word 13)
  let shifted := Expr.binary 1 p d
  check (ByteModularSeparation.disjoint [(d,⟨32,96⟩)]
    p (numeral 32) shifted (numeral 64))
    "the modular displacement rule ignored a proved dynamic gap"
  check (!ByteModularSeparation.disjoint [] p (numeral 32)
      (.ref (.word 17)) (numeral 32) &&
    !ByteModularSeparation.disjoint [] p (numeral 32) q (.ref (.word 19)) &&
    !ByteModularSeparation.disjoint [] p (numeral 33) q (numeral 32) &&
    !ByteModularSeparation.disjoint [] p (numeral 32) q (numeral (UInt256.size-16)) &&
    !ByteModularSeparation.disjoint [] p (numeral (UInt256.size-1)) q (numeral 32))
    "unknown, overlapping, or full-length windows passed modular separation"
  let bad := Expr.binary 0xff p (numeral 1)
  check (!ByteModularSeparation.disjoint [] bad (numeral 32)
    (.binary 1 bad (numeral 32)) (numeral 32))
    "cancellation erased failure of an unsupported address expression"
  -- These natural endpoints exercise both sides of the wrap case without
  -- trying to allocate an impossible 2^256-byte native regression buffer.
  for base in [UInt256.size-33,UInt256.size-32,UInt256.size-16,UInt256.size-1] do
    let after := (base+32)%UInt256.size
    check (ByteModularSeparation.disjoint [] (numeral base) (numeral 32)
        (numeral after) (numeral 96) &&
      (base+32 ≤ after || after+96 ≤ base))
      "near-wrap separation disagreed with actual natural byte intervals"

def run (entry : Invocation) : IO Unit := do
  repeated entry
  revisited entry
  padded entry
  resolved entry
  guardedArray entry
  relativeBoundaries
  relativeWrites entry

end Regression.ByteObservedWord
