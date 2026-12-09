import Regression.ByteContent

namespace Regression.ByteLoopFlow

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

private inductive CallMode where
  | none | scratch | aliasing
  deriving DecidableEq, Repr

/-- Both variants initialize one complete array before an ordinary compute
    loop. The fixed variant revisits its two elements with `i & 1`, making
    later results depend on previous iterations. The dynamic variant obtains
    its base and length from bounded calldata expressions. These executable
    masks are part of the fixture; the analyzer must not invent a source guard.

    A real child may overwrite either disjoint scratch or an unconstrained
    output pointer before each array read. Its full RETURNDATASIZE also enters
    the arithmetic even when only a short prefix fits the output capacity. -/
private def fixture (dynamic : Bool) (calls : CallMode) (reassociated : Bool := false) : Fixture :=
  let initial : List Item := if dynamic then [
      .push 32,.op 0x35,.push 31,.op 0x16,.push 128,.op 0x01,
      .push 0,.op 0x35,.push 3,.op 0x16,.push 2,.op 0x01,
      .op 0x80,.push 32,.op 0x02,.push 96,.op 0x83] ++
      (if reassociated then [.push 32,.op 0x01] else []) ++
      [.site "initialize" 0x37,.push 0]
    else [.push 64,.push 96,.push 128,.site "initialize" 0x37,
      .push 128,.op 0x34,.push 7,.op 0x16,.push 0]
  let invoke : List Item := match calls with
    | .none => []
    | mode => [.push 16] ++
      (if mode == .scratch then [.push 512] else [.push 64,.op 0x35]) ++
      [.push 0,.push 0,.push 0x4321,.push 65535,.site "call" 0xfa,.op 0x50]
  let index : List Item := [.op 0x80] ++ (if dynamic then [] else [.push 1,.op 0x16])
  let finish : List Item := if dynamic then [.op 0x50,.push 32,.op 0x02,.op 0x90] ++
      (if reassociated then [.push 32,.op 0x01] else [])
    else [.op 0x50,.op 0x50,.push 64,.op 0x90]
  assemble <| initial ++ [
    .label "loop",.op 0x81,.op 0x81,.op 0x10,.op 0x15,.target "exit",.op 0x57] ++
    invoke ++ index ++ [.push 32,.op 0x02] ++
    (if reassociated then [.push 32,.op 0x01] else []) ++ [
      .op 0x83,.op 0x01,
      .op 0x80,.site "read" 0x51,.push 1,.op 0x01] ++
    (if calls == .none then [] else [.site "returnSize" 0x3d,.op 0x01]) ++ [
      .op 0x90,.site "write" 0x52,
      .push 1,.op 0x01,.target "loop",.op 0x56,
      .label "exit"] ++ finish ++ [.site "result" 0xf3]

private def child (size : Nat) : ByteArray :=
  (assemble [.push ((256^32-1)/255*0xab),.push 0,.op 0x52,
    .push ((256^32-1)/255*0xcd),.push 32,.op 0x52,
    .push size,.push 0,.op 0xf3]).code

private def output (size : Nat) : ByteArray :=
  ⟨(List.range size).map (fun i => if i < 32 then 0xab else 0xcd) |>.toArray⟩

private def payload (size : Nat) : ByteArray :=
  ⟨(List.range size).map (fun i => UInt8.ofNat (1+i%251)) |>.toArray⟩

/-- Independent concrete array recurrence, including the exact natural-byte
    short-return prefix and UInt256 arithmetic. The full interpreter/reference
    comparison and every recovered byte checkpoint are checked separately. -/
private def expected (dynamic : Bool) (calls : CallMode) (base count trips returned : Nat)
    (initial : ByteArray) : ByteArray := Id.run do
  let width := 32*count
  let mut memory := MachineState.writeBytes .empty initial base
  for i in [:trips] do
    if calls != .none then
      let destination := if calls == .scratch then 512 else base+31
      memory := EVM.State.writeReturn memory (output returned) destination 16
    let index := if dynamic then i else i%2
    let address := base+32*index
    let old := MachineState.readWord memory address
    let increment := if calls == .none then 1 else 1+returned
    memory := MachineState.writeBytes memory (IR.be32 (UInt256.add old (UInt256.ofNat increment))) address
  return MachineState.readPadded memory base width

/-- The backedge's last real instruction is STATICCALL itself. Its physical
    fallthrough is the loop header, so an adapter that freezes at the call's
    pre-instruction checkpoint would necessarily read stale returndata. The
    initial edge supplies only a dummy success word for the header's POP. -/
private def callLastFixture : Fixture := assemble [
  .push 64,.push 96,.push 128,.site "initialize" 0x37,
  .push 128,.op 0x34,.push 7,.op 0x16,.push 0,.push 1,.target "loop",.op 0x56,
  .label "body",.op 0x80,.push 1,.op 0x16,.push 32,.op 0x02,
  .op 0x83,.op 0x01,.op 0x80,.site "read" 0x51,.push 1,.op 0x01,
  .op 0x90,.site "write" 0x52,.push 1,.op 0x01,
  .push 16,.push 64,.op 0x35,.push 0,.push 0,.push 0x4321,.push 65535,.site "call" 0xfa,
  .label "loop",.op 0x50,.op 0x81,.op 0x81,.op 0x10,.target "body",.op 0x57,
  .op 0x50,.op 0x50,.push 64,.op 0x90,.site "result" 0xf3]

private def expectedCallLast (trips returned : Nat) (initial : ByteArray) : ByteArray := Id.run do
  let mut memory := MachineState.writeBytes .empty initial 128
  for i in [:trips] do
    let address := 128+32*(i%2)
    let next := UInt256.add (MachineState.readWord memory address) 1
    memory := MachineState.writeBytes memory (IR.be32 next) address
    memory := EVM.State.writeReturn memory (output returned) 159 16
  return MachineState.readPadded memory 128 64

private def callLast (entry : Invocation) : IO Unit := do
  let f := callLastFixture
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  let plan := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
  let site := f.sites.getD "call" 0
  let header := f.sites.getD "loop" 0
  let read := f.sites.getD "read" 0
  check (plan.complete && plan.closed && plan.loads.contains read &&
    plan.regionPhis.any (fun phi => phi.slot.reference.header == header &&
      phi.incoming.any (fun edge => edge.source == site && edge.value.sourceSites.contains site)))
    "call-ending backedge lost its real post-call region argument"
  let initial := payload 64
  for trips in [0,1,3] do
    for returned in [0,1,48] do
      let calldata := IR.be32 0 ++ IR.be32 0 ++ IR.be32 159 ++ initial
      let input := {entry with
        gas := 1000000
        accounts := entry.accounts.set 0x4321 {Account.empty with code := child returned}
        environment := {entry.environment with calldata,weiValue := UInt256.ofNat trips}}
      let observed ← IO.mkRef 0
      let _ ← ByteContent.inspect program plan input fun pc _ _ _ =>
        if pc == read then observed.modify (·+1) else pure ()
      check ((← observed.get) == trips) "call-ending backedge skipped an actual array read"
      let fin ← MemorySSA.execute program input 4096
      check (fin.halt == .Returned && fin.world.hReturn == expectedCallLast trips returned initial)
        "call-ending backedge sampled the old call result or replaced a short-return tail"

private def exercise (entry : Invocation) (dynamic : Bool) (calls : CallMode)
    (reassociated : Bool := false) : IO Unit := do
  let f := fixture dynamic calls reassociated
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  let baseline := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
    (useRegions := false)
  let plan := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
  let header := f.sites.getD "loop" 0
  let read := f.sites.getD "read" 0
  let result := f.sites.getD "result" 0
  let label := s!"dynamic={dynamic}, call={repr calls}, reassociated={reassociated}"
  check (baseline.complete && baseline.closed && plan.complete && plan.closed && plan.loops.isEmpty)
    s!"compute loop did not close its production byte plan ({label}): {repr plan.failure}"
  check (plan.regionPhis.any (·.slot.reference.header == header))
    s!"compute loop has no actual header region phi ({label}); candidates={repr plan.regionCandidates}; rejected={repr plan.regionRejected}; reason={repr plan.regionFailure}"
  check (!baseline.loads.contains read && plan.loads.contains read &&
    (plan.loads[read]?).any (fun value => !value.regionRefs.isEmpty))
    s!"carried array did not remove the old raw MLOAD ({label}); value={repr plan.loads[read]?}; slots={repr (plan.regionPhis.map (·.slot))}; args={repr plan.accessArgs[read]?}; facts={repr plan.commonFacts[read]?}"
  check (plan.consumers.contains result)
    s!"final array region did not reach the actual RETURN ({label})"
  let cases : List (Nat × Nat × Nat) := if dynamic then [(0,0,2),(1,7,3),(3,31,5)]
    else [(0,0,0),(0,0,1),(0,0,3),(0,0,6)]
  let lengths := if calls == .none then [0] else [0,1,16,48]
  for (rawCount,baseOffset,trips) in cases do
    let count := if dynamic then (rawCount%4)+2 else 2
    let base := if dynamic then 128+baseOffset+(if reassociated then 32 else 0) else 128
    let initial := payload (32*count)
    for returned in lengths do
      let calldata := IR.be32 (UInt256.ofNat rawCount) ++ IR.be32 (UInt256.ofNat baseOffset) ++
        IR.be32 (UInt256.ofNat (base+31)) ++ initial
      let input := {entry with
        gas := 1000000
        accounts := entry.accounts.set 0x4321 {Account.empty with code := child returned}
        environment := {entry.environment with calldata,weiValue := UInt256.ofNat trips}}
      let reads ← IO.mkRef 0
      let returns ← IO.mkRef 0
      let compared ← ByteContent.inspect program plan input fun pc _ _ _ => do
        if pc == read then reads.modify (·+1)
        if pc == result then returns.modify (·+1)
      check ((← reads.get) == trips && (← returns.get) == 1 && compared ≥ trips+1)
        s!"region claims skipped a real iteration or exit ({label}, trips={trips}, bytes={returned})"
      let fin ← MemorySSA.execute program input 4096
      check (fin.halt == .Returned &&
        fin.world.hReturn == expected dynamic calls base count trips returned initial)
        s!"loop-carried array changed concrete EVM output ({label}, trips={trips}, bytes={returned}); halt={repr fin.halt}"

private def relativeBoundaries : IO Unit := do
  let allocation := Expr.ref (.word 11)
  let count := Expr.ref (.word 13)
  let index := Expr.ref (.word 17)
  let laterLength := Expr.ref (.word 19)
  let start := Expr.binary 1 allocation (numeral 32)
  -- Accept a commuted width while keeping scalar identity and natural
  -- containment independent from the algebraic address rewrite.
  let size := Expr.binary 2 (numeral 32) count
  let point := Expr.binary 1
    (.binary 1 (ByteIndexedRegion.wordBytes index) (numeral 32)) allocation
  let segment : Segment := ⟨start,size,.saved 23 size⟩
  let facts : List Fact := [
    (allocation,⟨0,255⟩),(count,⟨2,8⟩),(index,⟨0,7⟩),(laterLength,⟨2,8⟩)]
  let bounded := (.binary 0x10 index count,MemoryRange.Range.exact 1) :: facts
  let some selected := ByteIndexedRegion.querySegment bounded segment point |
    throw (IO.userError "reassociated address with a commuted word width was not recovered")
  for (base,n,i) in [(0,2,0),(7,4,3),(255,8,7)] do
    let bytes := payload (32*n)
    let env : Environment := {
      words := fun ref => UInt256.ofNat (if ref == .word 11 then base else
        if ref == .word 13 then n else if ref == .word 17 then i else 0)
      saved := fun _ => bytes
      sources := fun _ _ => .empty
      storage := fun _ _ => 0 }
    let some result := selected.eval env |
      throw (IO.userError "reassociated element bytes did not evaluate")
    let memory := MachineState.writeBytes .empty bytes (base+32)
    check (result.toBytes == MachineState.readPadded memory (base+32+32*i) 32)
      "reassociated element differs from its concrete natural byte window"
  check ((ByteIndexedRegion.querySegment facts segment point).isNone &&
    (ByteIndexedRegion.querySegment
      ((.binary 0x10 index laterLength,MemoryRange.Range.exact 1) :: facts) segment point).isNone)
    "address algebra invented a bound or equated independently sampled lengths"
  let wrapping : Segment := ⟨numeral (UInt256.size-16),numeral 64,.zero (numeral 64)⟩
  check ((ByteIndexedRegion.querySegment [] wrapping (numeral 16)).isNone)
    "a wrapped modular difference was accepted as a natural array offset"

def run (entry : Invocation) : IO Unit := do
  relativeBoundaries
  callLast entry
  for dynamic in [true,false] do
    for calls in [CallMode.none,.scratch,.aliasing] do exercise entry dynamic calls
  -- The stored pointer denotes the allocation prefix; the initialized array
  -- begins 32 bytes later. The loop computes (i*32+32)+prefix, so its actual
  -- load/update must relate differently associated symbolic addresses.
  for calls in [CallMode.none,.scratch,.aliasing] do exercise entry true calls true

end Regression.ByteLoopFlow
