import Regression.ByteContent
import Decompiler.Memory.ByteCellInvariantFacts
import Decompiler.Reading.Cooperative

namespace Regression.ByteCellInvariant

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Item where
  | op (code : UInt8)
  | push (value : Nat)
  | site (name : String) (code : UInt8)
  | label (name : String)
  | target (name : String)

private structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

private def push (n : Nat) : List UInt8 :=
  let width := max 1 (n.log2 / 8 + 1)
  UInt8.ofNat (0x5f+width) ::
    (List.range width).map (fun i => UInt8.ofNat (n / 256^(width-1-i)))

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

/-- No length is kept on the loop stack. Both loop tests re-read physical
    metadata, separated by an allocating helper and a real external CALL.
    The helper advances its pointer cell by 64 each iteration and writes at
    both the old and new allocation. Only actual successful accesses under
    the selected execution profile may justify the allocator's upper bound.
    The dynamic base and length are executable masks, not assumed ABI types. -/
private def fixture (aliasOutput : Bool) : Fixture := assemble <| [
  .push 32,.op 0x35,.push 31,.op 0x16,.push 256,.op 0x01,
  .push 0,.op 0x35,.push 3,.op 0x16,.push 2,.op 0x01,
  .op 0x80,.push 128,.op 0x52,
  .op 0x80,.op 0x82,.op 0x52,
  .op 0x80,.push 32,.op 0x02,.push 32,.op 0x01,.op 0x82,.op 0x01,.push 64,.op 0x52,
  .op 0x80,.push 32,.op 0x02,.push 64,.op 0x83,.push 32,.op 0x01,.op 0x37,
  .op 0x50,.push 128,.site "initialLength" 0x51,.op 0x50,.push 0,
  .label "loop",.push 128,.site "headerLength" 0x51,
  .op 0x81,.op 0x10,.op 0x15,.target "exit",.op 0x57,
  .push 64,.site "pointer" 0x51,
  .push 7,.op 0x81,.push 32,.op 0x01,.op 0x52,
  .push 64,.op 0x01,.op 0x80,.push 64,.site "advance" 0x52,
  .push 9,.op 0x81,.site "newAllocation" 0x52] ++
  (if aliasOutput then [.op 0x50,.push 16,.push 32,.op 0x35] else [.push 16,.op 0x90]) ++ [
  .push 0,.push 0,.push 0x4321,.push 65535,.site "call" 0xfa,.op 0x50,
  .op 0x81,.site "bodyLength" 0x51,.op 0x81,.op 0x10,.op 0x15,.target "bad",.op 0x57,
  .op 0x80,.push 32,.op 0x02,.op 0x82,.op 0x01,.push 32,.op 0x01,
  .op 0x80,.site "element" 0x51,.push 1,.op 0x01,.op 0x3d,.op 0x01,
  .op 0x90,.site "write" 0x52,.push 1,.op 0x01,.target "loop",.op 0x56,
  .label "exit",.op 0x50,.op 0x80,.op 0x51,.push 32,.op 0x02,.op 0x90,
  .push 32,.op 0x01,.site "result" 0xf3,
  .label "bad",.push 0,.push 0,.op 0xfd]

private def child (size : Nat) : ByteArray :=
  (assemble [.push ((256^32-1)/255*0xab),.push 0,.op 0x52,
    .push ((256^32-1)/255*0xcd),.push 32,.op 0x52,
    .push size,.push 0,.op 0xf3]).code

/-- Each independent loop changes its pointer cell, so its proposed exact
    entry value fails induction. More such loops than the optional cell
    allowance force the real driver fallback, whose original region-only
    attempt must still carry every current word. -/
private def fallbackFixture : Fixture := assemble <|
  [.push 128,.push 64,.op 0x52] ++
  (List.range 9).flatMap (fun index => [
    .push 64,.op 0x51,.op 0x50,.op 0x34,
    .label s!"loop{index}",.op 0x80,.op 0x15,.target s!"exit{index}",.op 0x57,
    .push 64,.op 0x51,.push 32,.op 0x01,.push 64,.op 0x52,
    .push 1,.op 0x90,.op 0x03,.target s!"loop{index}",.op 0x56,
    .label s!"exit{index}",.op 0x50]) ++
  [.push 32,.push 64,.site "result" 0xf3]

private def domain : IO Unit := do
  let base := Expr.ref (.word 1)
  let pointer := Expr.ref (.word 2)
  let metadata : MemoryBytes.ByteCellInvariant.Cell := ⟨base,.equal (numeral 3)⟩
  let lower := add base (numeral 128)
  let facts : List Fact := [(base,⟨256,287⟩),(pointer,⟨0,4096⟩),
    (.binary 0x10 pointer lower,.exact 0)]
  check ((MemoryBytes.ByteCellInvariant.erase facts [metadata]
    (add pointer (numeral 32)) (numeral 16)) == [metadata])
    "a checked allocator interval did not separate its scratch write from metadata"
  let noUpper : List Fact := [(base,⟨256,287⟩),(.binary 0x10 pointer lower,.exact 0)]
  check ((MemoryBytes.ByteCellInvariant.erase noUpper [metadata]
    (add pointer (numeral 32)) (numeral 16)).isEmpty)
    "an allocator lower bound alone incorrectly excluded a near-word-wrap scratch write"
  check ((MemoryBytes.ByteCellInvariant.erase facts [metadata] base (numeral 1)).isEmpty &&
    (MemoryBytes.ByteCellInvariant.erase facts [metadata] (.ref (.word 9)) (numeral 16)).isEmpty)
    "a partial or unknown-alias output preserved a metadata equality"
  check (MemoryBytes.ByteCellInvariant.writeWord facts [metadata] base (numeral 3) == [metadata] &&
    (MemoryBytes.ByteCellInvariant.writeWord facts [metadata] base (numeral 4)).isEmpty)
    "an exact word replacement did not check the stored value"
  let invalid : MemoryBytes.ByteCellInvariant.Cell :=
    ⟨base,.between (.binary 0xff (numeral 0) (numeral 0)) 4096⟩
  check (!(invalid.predicate.accepts facts pointer))
    "a failed lower-bound expression produced a vacuous allocator order"
  let exact : MemoryBytes.ByteCellInvariant.Cell := ⟨numeral 128,.equal (numeral 3)⟩
  let memory := MachineState.writeBytes .empty (IR.be32 3) 128
  let env : Environment := {
    words := fun _ => 0
    sources := fun _ _ => .empty
    saved := fun _ => .empty
    storage := fun _ _ => 0}
  check (exact.test env memory &&
    exact.test env (EVM.State.writeReturn memory .empty 128 16) &&
    !(exact.test env (EVM.State.writeReturn memory ⟨#[0xab]⟩ 128 16)))
    "the concrete cell checker confused an empty CALL return with a short overwrite"
  let lowCell : MemoryBytes.ByteCellInvariant.Cell := ⟨numeral 0,.equal (numeral 0)⟩
  let wrapping := numeral (UInt256.size-32)
  let span := numeral 96
  -- Execute the same symbolic word-scatter kernel as the actual macro,
  -- materializing only its low 64-byte slice. Its three word starts are
  -- modulus-32, 0 and 32, so a natural-window-only invalidation is unsound.
  let scatter : Value := .imageSlice (.imageWrite .empty wrapping true
    (.concat (.word (numeral 1)) (.concat (.word (numeral 2)) (.word (numeral 3)))))
    (numeral 0) (numeral 64)
  let some lowBytes := scatter.eval env | throw (IO.userError "wrapped macro bytes failed to evaluate")
  check (lowBytes.toBytes == IR.be32 2 ++ IR.be32 3 &&
    MemoryBytes.ByteCellInvariant.erase [] [lowCell] wrapping span == [lowCell] &&
    (MemoryBytes.ByteCellInvariant.eraseWords [] [lowCell] wrapping span).isEmpty)
    "a word-start-wrapping macro retained a low memory cell it actually overwrites"
  let oldPredicate : MemoryBytes.ByteCellInvariant.Cell :=
    ⟨numeral 0,.equal (.ref (.word 12))⟩
  let oldAddress : MemoryBytes.ByteCellInvariant.Cell :=
    ⟨.ref (.entry 13 0),.equal (numeral 0)⟩
  check (MemoryBytes.ByteCellInvariant.retireRange 10 20
      [oldPredicate,oldAddress,lowCell] == [lowCell])
    "a macro retained a cell's hidden source sample or old entry address"

private def exercise (entry : Invocation) : IO Unit := do
  let f := fixture false
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  let analyze (profile : Reading.Profile) := Reading.Cooperative.analyze {
    tree := program.layout,source := program.source,lines := program.sourceSSA,ranges,profile }
  let solved := analyze .evm64
  let plan := solved.content
  let header := f.sites.getD "loop" 0
  let element := f.sites.getD "element" 0
  let result := f.sites.getD "result" 0
  let isAllocator (seed : MemoryBytes.ByteCellInvariant.Seed) :=
    seed.header == header && seed.cell.address == numeral 64 &&
      match seed.cell.predicate with | .between .. => true | _ => false
  let allocator := plan.cellInvariants.find? isAllocator
  check (plan.complete && plan.closed && allocator.isSome &&
    plan.regionPhis.any (·.slot.reference.header == header) &&
    (plan.loads[element]?).any (fun value => !value.regionRefs.isEmpty) && plan.consumers.contains result)
    s!"metadata/allocator closure did not recover the actual array element: complete={plan.complete}, closed={plan.closed}, failure={repr plan.failure}, cells={repr plan.cellInvariants}, rejected={repr plan.cellRejected}, candidates={repr plan.cellCandidates}, phis={repr (plan.regionPhis.map (·.slot))}, value={repr plan.loads[element]?}, facts={repr plan.commonFacts[element]?}"
  -- The entry pointer is the lower endpoint of the surviving interval. The
  -- pointer advances, so equality to that same expression must be excluded.
  let isInitialPointer (seed : MemoryBytes.ByteCellInvariant.Seed) :=
    seed.header == header && seed.cell.address == numeral 64 &&
      allocator.any (fun bound => seed.cell.predicate == .equal bound.cell.predicate.expression)
  check (plan.cellCandidates.any isInitialPointer && !plan.cellInvariants.any isInitialPointer)
    "the initial allocator pointer must be proposed and excluded from the published invariants"
  -- A checked proposal can omit this declaration from its trial entirely.
  -- Starting cold on the same final table exercises its actual rejection.
  let cold := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
    (refinements := solved.ranges) (profile := .evm64)
  check (cold.complete && cold.closed && cold.cellRejected.any isInitialPointer &&
    !cold.cellInvariants.any isInitialPointer)
    "the cold cell trial failed to reject the advancing allocator's initial pointer"
  let unrestricted := (analyze .unrestricted).content
  check (unrestricted.complete && unrestricted.closed &&
    !unrestricted.cellCandidates.any (fun seed => match seed.cell.predicate with | .between .. => true | _ => false))
    "unrestricted analysis imported a resource upper bound from the bounded profile"
  for rawCount in [0,1,3] do
    for baseOffset in [0,31] do
      let count := rawCount+2
      let initial := ((List.range count).map (fun i => IR.be32 (UInt256.ofNat (17+i)))).foldl (· ++ ·) .empty
      for returned in [0,1,48] do
        let input := {entry with
          gas := 1000000
          accounts := entry.accounts.set 0x4321 {Account.empty with code := child returned}
          environment := {entry.environment with
            calldata := IR.be32 (UInt256.ofNat rawCount) ++
              IR.be32 (UInt256.ofNat baseOffset) ++ initial}}
        let seen ← IO.mkRef 0
        let _ ← ByteContent.inspect program plan input fun pc _ _ _ => do
          if pc == element then seen.modify (·+1)
        check ((← seen.get) == count) "cell invariant checks skipped an actual array iteration"
        let final ← Regression.MemorySSA.execute program input 4096
        let expected := ((List.range count).map (fun i =>
          IR.be32 (UInt256.ofNat (18+i+returned)))).foldl (· ++ ·) .empty
        check (final.halt == .Returned && final.world.hReturn == expected)
          s!"metadata/allocator loop changed the reference array output (n={count}, base={baseOffset}, return={returned})"

private def fallback (entry : Invocation) : IO Unit := do
  let f := fallbackFixture
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  let plan := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
  let returned := f.sites.getD "result" 0
  check (plan.complete && plan.closed && plan.loops.isEmpty && plan.cellAttempts == 8 &&
    plan.cellFailure.isSome && plan.cellInvariants.isEmpty && plan.regionAttempts > 0 &&
    plan.regionAttempts ≤ 8 && plan.regionPhis.length == 9 && plan.consumers.contains returned)
    s!"bad optional cells consumed the original region allowance: cellAttempts={plan.cellAttempts}, regionAttempts={plan.regionAttempts}, cells={repr plan.cellInvariants}, phis={plan.regionPhis.length}, cellFailure={repr plan.cellFailure}, regionFailure={repr plan.regionFailure}"
  for trips in [0,1,3] do
    let input := {entry with gas := 1000000,environment := {entry.environment with
      weiValue := UInt256.ofNat trips}}
    let seen ← IO.mkRef false
    let _ ← ByteContent.inspect program plan input fun pc _ _ bytes => do
      if pc == returned then
        check (bytes == IR.be32 (UInt256.ofNat (128+9*32*trips)))
          "fallback region tuple changed a real loop's final word"
        seen.set true
    check (← seen.get) "fallback region result had no actual EVM byte checkpoint"
    let final ← Regression.MemorySSA.execute program input 4096
    check (final.halt == .Returned && final.world.hReturn == IR.be32 (UInt256.ofNat (128+9*32*trips)))
      "fallback cell attempts changed the actual completed EVM return"

/-- The CALL destination is the full calldata word, while the allocator base
    uses only its low five bits. The analyzer must not confuse those related
    expressions or assume the external output misses metadata. Concrete
    runs send the output to address 128: zero return preserves the original
    length; a short or long return replaces its high bytes and later REVERTs. -/
private def aliasing (entry : Invocation) : IO Unit := do
  let f := fixture true
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  let solved := Reading.Cooperative.analyze {
    tree := program.layout,source := program.source,lines := program.sourceSSA,ranges,profile := .evm64 }
  let plan := solved.content
  let header := f.sites.getD "loop" 0
  let metadata := plan.cellCandidates.filter (fun seed =>
    seed.header == header && seed.cell.address == numeral 128)
  check (plan.complete && plan.closed &&
    metadata.any (fun seed => match seed.cell.predicate with | .equal .. => true | _ => false) &&
    !(plan.cellInvariants.any (·.header == header)))
    "an unknown CALL output retained a loop cell that its short prefix may overwrite"
  -- The cold trial sees the same external destination and must explicitly
  -- reject each discovered metadata declaration before it can close.
  let cold := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
    (refinements := solved.ranges) (profile := .evm64)
  check (cold.complete && cold.closed && !(cold.cellInvariants.any (·.header == header)) &&
    metadata.all cold.cellRejected.contains)
    "the cold cell trial failed to reject metadata exposed to an aliasing CALL"
  for rawCount in [0,3] do
    let count := rawCount+2
    let initial := ((List.range count).map (fun i => IR.be32 (UInt256.ofNat (17+i)))).foldl (· ++ ·) .empty
    for returned in [0,1,48] do
      let input := {entry with
        gas := 1000000
        accounts := entry.accounts.set 0x4321 {Account.empty with code := child returned}
        environment := {entry.environment with
          calldata := IR.be32 (UInt256.ofNat rawCount) ++ IR.be32 128 ++ initial}}
      let _ ← ByteContent.inspect program plan input
      let final ← Regression.MemorySSA.execute program input 4096
      if returned == 0 then
        let expected := ((List.range count).map (fun i => IR.be32 (UInt256.ofNat (18+i)))).foldl (· ++ ·) .empty
        check (final.halt == .Returned && final.world.hReturn == expected)
          "an empty aliasing CALL changed metadata or the final array"
      else
        check (final.halt == .Reverted && final.world.hReturn.size == 0)
          "a short aliasing CALL was incorrectly treated as preserving the original length"

def run (entry : Invocation) : IO Unit := do
  domain
  exercise entry
  fallback entry
  aliasing entry

end Regression.ByteCellInvariant
