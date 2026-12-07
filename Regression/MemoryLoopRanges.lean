import Regression.MemorySSA
import Decompiler.Memory.RangeFlow

namespace Regression.MemoryLoopRanges
open Decompiler EvmSemantics EVM

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private abbrev RState := MemoryRangeFlow.State
private abbrev RValue := MemoryRangeFlow.Value

/-- An independent, small concrete interpretation of the range/equality
    fragment. The check compares actual values, not canonical name numbers. -/
private def admits (s : RState) (values : List Nat) : Bool :=
  let abstract := s.stack ++ s.cells.map (·.value)
  abstract.length == values.length &&
    (abstract.zip values).all (fun (a,n) => a.range.accepts n) &&
    (abstract.zip values).all fun (a,x) => (abstract.zip values).all fun (b,y) =>
      !a.origin.isSome || a.origin != b.origin || x == y

private def names : IO Unit := do
  let value := fun (n : Nat) => ({range := ⟨0,3⟩,origin := some n} : RValue)
  let equal : RState := {stack := [value 8,value 8]}
  let distinct : RState := {stack := [value 2,value 3]}
  let joined := equal.join distinct false []
  check (equal.subset joined && distinct.subset joined)
    "range phi join does not cover both incoming alias partitions"
  check ((joined.stack[0]!).origin != (joined.stack[1]!).origin)
    "range phi join retained an equality present on only one incoming path"
  check (!distinct.subset equal)
    "range certificate accepted an equality absent from the incoming state"
  for x in [:4] do
    for y in [:4] do
      if admits equal [x,y] || admits distinct [x,y] then
        check (admits joined [x,y]) "range phi join excluded an admitted concrete pair"
  let unknown : RState := {stack := [{range := ⟨0,3⟩},{range := ⟨0,3⟩}]}
  let normalized := unknown.normalize
  check ((normalized.stack[0]!).origin != (normalized.stack[1]!).origin &&
    admits normalized [1,2])
    "two unnamed values with equal ranges became false aliases"
  -- A dead operand used old identity 0. The surviving value is renamed from
  -- 7 to 0; the saved predicate must not acquire that new, unrelated value.
  let oldTest : MemoryRangeFlow.Test := ⟨.less,some 0,none,⟨0,3⟩,⟨2,2⟩,false⟩
  let dead : RState := {stack := [value 7,{range := ⟨0,1⟩,origin := some 8,test := some oldTest}]}
  let renamed := dead.normalize
  check (((renamed.stack[1]!).test.bind (·.left)).isNone)
    "a dead predicate operand revived when its number was reused"
  -- POP consumes a comparison operand while its boolean remains live. The
  -- successor is an ordinary instruction, not a JUMPDEST, so the cheap
  -- straight-line pruning path must make the state's order reflexive too.
  let liveTest := {oldTest with left := some 7}
  let live : RState := {stack := [value 7,{range := ⟨0,1⟩,origin := some 8,test := some liveTest}]}
  let popBody := IR.Body.ofBytes (Hex.hexToBytes "5000")
  let after := ((MemoryRangeFlow.outgoing popBody (0,live)).head!).2
  check (after.subset after && ((after.stack[0]!).test.bind (·.left)).isNone)
    "a consumed predicate operand broke subset reflexivity on a straight-line edge"
  -- A memory cell aliases the stack on one edge, but contains an independent
  -- word on the other. The merged field must retain its own phi identity.
  let cellLeft : RState := {stack := [value 4],cells := [⟨96,value 4,[10]⟩]}
  let cellRight : RState := {stack := [value 7],cells := [⟨96,value 8,[20]⟩]}
  let cellJoin := cellLeft.join cellRight false []
  check (cellLeft.subset cellJoin && cellRight.subset cellJoin &&
    (cellJoin.stack[0]!).origin != (cellJoin.cells[0]!).value.origin)
    "stack/cell aliases survived a branch on which the values differ"
  for x in [:4] do
    for y in [:4] do
      if admits cellLeft [x,y] || admits cellRight [x,y] then
        check (admits cellJoin [x,y]) "a merged memory field excluded concrete values"
  -- One predecessor aliases x and y. The other compares y only. Joint
  -- predicate renaming must follow y, not the first member of the old class.
  let testA : RValue :=
    {range := ⟨0,1⟩,origin := some 9
     test := some ⟨.less,some 8,none,⟨0,3⟩,⟨2,2⟩,false⟩}
  let testB : RValue :=
    {range := ⟨0,1⟩,origin := some 4
     test := some ⟨.less,some 3,none,⟨0,3⟩,⟨2,2⟩,false⟩}
  let a : RState := {stack := [testA,value 8,value 8]}
  let b : RState := {stack := [testB,value 2,value 3]}
  let merged := a.join b false []
  check (a.subset merged && b.subset merged &&
    ((merged.stack[0]!).test.bind (·.left)) == (merged.stack[2]!).origin &&
    ((merged.stack[0]!).test.bind (·.left)) != (merged.stack[1]!).origin)
    "a joined predicate was attached to the wrong member of a split alias class"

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
  let push := fun n => [0x61,UInt8.ofNat (n/256),UInt8.ofNat n]
  let bytes := items.flatMap fun item => match item with
    | .op byte | .site _ byte => [byte]
    | .push n => push n
    | .target name => push (sites.getD name 0)
    | .label _ => [0x5b]
  return ⟨⟨bytes.toArray⟩,sites⟩

/-- The bound tests the loop phi itself, unlike a loop that tests a freshly
    produced increment. Both the initial zero and later ADD results enter the
    same phi, so source-PC identity alone cannot propagate the guard. -/
private def boundedLoop (base : Nat) : Fixture := assemble [
  .push 42, .push 96, .site "header" 0x52,
  .push 2, .push 0, .op 0x35, .op 0x04, .push 0,
  .label "loop", .op 0x81, .op 0x81, .op 0x10, .op 0x15,
  .target "exit", .op 0x57,
  .push 9, .op 0x81, .push base, .op 0x01, .site "write" 0x52,
  .op 0x80, .push base, .op 0x01, .site "read" 0x51, .op 0x50,
  .push 32, .op 0x01, .target "loop", .op 0x56,
  .label "exit", .op 0x50, .op 0x50,
  .push 96, .site "load" 0x51, .op 0x00]

/-- The same SLOAD instruction runs before and after SSTORE changes the key.
    The old loaded word remains live. A saved comparison may refine that old
    word, but must not refine the new load and hide its overwrite of 0x60. -/
private def changedStorage : Fixture := assemble [
  .push 42, .push 96, .site "header" 0x52,
  .push 128, .push 1, .op 0x55,
  .target "first", .push 1, .target "helper", .op 0x56,
  .label "first", .op 0x80, .push 127, .op 0x90, .op 0x11,
  .push 96, .push 1, .op 0x55,
  .target "second", .push 1, .target "helper", .op 0x56,
  .label "second", .op 0x90, .target "write", .op 0x57, .op 0x00,
  .label "write", .push 9, .op 0x90, .op 0x52, .op 0x50,
  .push 96, .site "load" 0x51, .op 0x00,
  .label "helper", .op 0x54, .op 0x90, .op 0x56]

private def plan (code : ByteArray) : IO MemoryRangeFlow.Plan := do
  let (some p,_) := MemoryRangeFlow.analyze (IR.Body.ofBytes code)
    | throw (IO.userError "loop range analysis did not close")
  return p

private def loops (entry : Invocation) : IO Unit := do
  for base in [128,224] do
    let fixture := boundedLoop base
    let p ← plan fixture.code
    for name in ["read","write"] do
      let row := p.rows[fixture.sites.getD name 0]!.range
      check (row.lo ≥ base && row.hi ≤ base+2^255-2)
        s!"loop phi condition did not bound {name}: {reprStr row}"
    check (p.rows[fixture.sites.getD "load" 0]!.sources == [fixture.sites.getD "header" 0])
      "bounded loop writes discarded a disjoint fixed header"
    let program := decompile fullTrace fixture.code
    for length in [0,1,31,32,33,65,129] do
      let input := {entry with environment := {entry.environment with calldata := IR.be32 (UInt256.ofNat (2*length))}}
      let final ← Regression.MemorySSA.execute program input 1024 fun a => do
        let s := a.observe
        if s.pc.toNat == fixture.sites.getD "read" 0 || s.pc.toNat == fixture.sites.getD "write" 0 then
          check ((p.rows[s.pc.toNat]!).range.accepts (s.stack.head!.toNat))
            "a range certificate excluded an actually executed loop address"
      check (final.halt == .Success && final.values.observe == [42])
        "loop phi fixture changed the disjoint header or control flow"
  let fixture := changedStorage
  let p ← plan fixture.code
  check (p.rows[fixture.sites.getD "load" 0]!.sources.isEmpty)
    "a saved comparison constrained a repeated SLOAD after storage changed"
  let final ← Regression.MemorySSA.execute (decompile fullTrace fixture.code) entry
  check (final.halt == .Success && final.values.observe == [9])
    "changed storage fixture did not overwrite the old memory header"
  let wrap := Hex.hexToBytes "602a606052600960805f35015260605100"
  let p ← plan wrap
  check (p.rows[14]!.sources.isEmpty) "wrapped dynamic address retained a stale header source"
  let input := {entry with environment := {entry.environment with calldata := IR.be32 (UInt256.ofNat (UInt256.size-32))}}
  let final ← Regression.MemorySSA.execute (decompile fullTrace wrap) input
  check (final.values.observe == [9]) "wrapped address fixture failed to overwrite 0x60"

private def weth : IO Unit := do
  let source := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let p ← plan source
  for pc in [253,806] do
    check (p.rows[pc]!.range.lo ≥ 128 && p.rows[pc]!.range.hi ≤ 128+2^255-2)
      s!"WETH source-copy address lost the loop guard at PC {pc}"
  for pc in [321,874] do
    check (p.rows[pc]!.sources.isEmpty)
      "source-copy bounds incorrectly justified forwarding a possibly overwritten free pointer"

def run (entry : Invocation) : IO Unit := do
  names
  loops entry
  weth

end Regression.MemoryLoopRanges
