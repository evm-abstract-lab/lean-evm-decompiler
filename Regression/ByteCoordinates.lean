import Regression.ByteContent
import Decompiler.Memory.ByteCoordinatesFacts
import Decompiler.Reading.Cooperative

namespace Regression.ByteCoordinates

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

private def branch (name : String) : List Item := [
  .label name,.push 32,.site (name++"-length") 0x35,
  .op 0x80,.push 2,.op 0x90,.op 0x10,.target "bad",.op 0x57,
  .op 0x80,.push 4,.op 0x90,.op 0x11,.target "bad",.op 0x57,
  .op 0x80,.push 128,.op 0x52,
  .push 32,.op 0x02,.push 160,.op 0x01,.push 64,.op 0x52,
  .target "shared",.op 0x56]

/-- Two actual callers supply unrelated calldata samples to one array
    allocation and one effectful loop. Every context has a complete payload,
    but its expanded coordinates contain its own caller's source identity.
    The shared preheader MLOADs supply real common names for those different
    values. No relationship between the two calldata producers is assumed. -/
private def fixture : Fixture := assemble <| [
  .push 0,.op 0x35,.target "right",.op 0x57] ++ branch "left" ++ branch "right" ++ [
  .label "shared",.push 128,.site "length" 0x51,
  .push 64,.site "pointer" 0x51,.op 0x90,
  .op 0x80,.op 0x82,.op 0x52,
  .op 0x80,.push 32,.op 0x02,.push 32,.op 0x01,.op 0x82,.op 0x01,.push 64,.op 0x52,
  .op 0x80,.push 32,.op 0x02,.op 0x36,.op 0x83,.push 32,.op 0x01,.op 0x37,
  .push 0,
  .label "loop",.op 0x81,.op 0x81,.op 0x10,.op 0x15,.target "exit",.op 0x57,
  .push 32,.push 512,.push 0,.push 0,.push 0,.push 0x4321,.push 65535,.op 0xf1,.op 0x50,
  .op 0x82,.push 32,.op 0x01,.op 0x81,.push 32,.op 0x02,.op 0x01,
  .op 0x80,.site "element" 0x51,.push 512,.op 0x51,.op 0x01,.push 1,.op 0x01,
  .op 0x90,.op 0x52,.push 1,.op 0x01,.target "loop",.op 0x56,
  .label "exit",.op 0x50,.push 32,.op 0x02,.op 0x90,.push 32,.op 0x01,.site "result" 0xf3,
  .label "bad",.push 0,.push 0,.op 0xfd]

private def child (length : Nat) : ByteArray :=
  (assemble [.push ((256^32-1)/255*0xab),.push 0,.op 0x52,
    .push length,.push 0,.op 0xf3]).code

private def domain : IO Unit := do
  let n : Expr := .ref (.word 1)
  let allocation := add (.binary 2 n (numeral 32)) (numeral 160)
  let point := add (.binary 2 n (numeral 32)) (numeral 192)
  let names := [(n,10),(allocation,20)]
  let facts : List Fact := [(n,⟨2,4⟩)]
  check (ByteCoordinates.scalar facts names point == add (.ref (.word 20)) (numeral 32) &&
    ByteCoordinates.scalar facts names (.binary 2 n (numeral 32)) ==
      .binary 2 (.ref (.word 10)) (numeral 32))
    "sample coordinates lost the relative pointer or the original word-count shape"
  check (ByteCoordinates.name [] [(n,10)] (.binary 1 n (numeral 32)) == none)
    "a natural coordinate displacement ignored a possible word wrap"
  check (ByteCoordinates.name [] [(n,10)] (.binary 0xff n (numeral 0)) == none)
    "a coordinate name turned a failed expression into a successful source word"
  let frame : ByteFrame.Frame := {sourceSize := 100,rebound := ({} : Std.HashSet Nat).insert 1,writes := some []}
  check ((ByteCoordinates.stable frame names).isEmpty)
    "source rebinding retained equations whose sampled words were still allocated"
  let frame : ByteFrame.Frame := {sourceSize := 100,rebound := ({} : Std.HashSet Nat).insert 20,writes := some []}
  check (ByteCoordinates.stable frame names == [(n,10)])
    "a repeated sample kept its previous dynamic coordinate equation"

private def callers (entry : Invocation) : IO Unit := do
  let f := fixture
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  let analyzed := Reading.Cooperative.analyze {
    tree := program.layout,source := program.source,lines := program.sourceSSA,ranges,profile := .evm64 }
  let plan := analyzed.content
  let header := f.sites.getD "loop" 0
  let length := Expr.ref (.word (f.sites.getD "length" 0))
  let pointer := Expr.ref (.word (f.sites.getD "pointer" 0))
  let full := plan.regionPhis.filter fun phi => phi.slot.reference.header == header &&
    phi.slot.start == add pointer (numeral 32) && phi.slot.size == .binary 2 length (numeral 32)
  let element := f.sites.getD "element" 0
  let result := f.sites.getD "result" 0
  check (plan.complete && plan.closed && full.length == 1 &&
    (plan.loads[element]?).any (fun value => !value.regionRefs.isEmpty) && plan.consumers.contains result)
    s!"different callers did not share a checked full array region: complete={plan.complete} closed={plan.closed} failure={repr plan.failure} attempts={plan.regionAttempts} candidates={repr plan.regionCandidates}, phis={repr (plan.regionPhis.map (·.slot))}, regionFailure={repr plan.regionFailure}, depths={repr plan.regionEntryDepths.toList}, element={repr plan.loads[element]?}, args={repr plan.accessArgs[element]?}, facts={repr plan.commonFacts[element]?}, result={repr plan.consumers[result]?}"
  -- These shared reads are semantic inputs of the region interface. The
  -- final reading graph must close their dependencies. A scalar may still
  -- inline an available immutable value; absolute addresses may disappear
  -- entirely when all surviving array operations are region-relative.
  let prepared := prepareReading program (profile := .evm64)
  let view := Projection.build program.layout program.sourceSSA
    (mode := program.memoryMode.forBody program.executable) (flow := program.valueFlow)
    (ranges := prepared.program.memoryRanges) (display := prepared.display) (profile := .evm64)
  check (view.finalizeReport.status == .closed && !view.readingFallback &&
    view.regionInterfacesAvailable && !(Projection.regionParameters view header).isEmpty)
    s!"shared source-word region coordinates lost their actual reading definitions: report={repr view.finalizeReport}"
  check (prepared.renderSourceOrder.contains "phi_bytes" && prepared.render.contains "phi_bytes")
    "shared source-word regions disappeared from one of the actual reading views"
  for route in [0,1] do
    for count in [2,3,4] do
      for returned in [0,1,32] do
        let input := {entry with
          gas := 1000000
          environment := {entry.environment with calldata := IR.be32 (UInt256.ofNat route) ++ IR.be32 (UInt256.ofNat count)}
          accounts := entry.accounts.set 0x4321 {Account.empty with code := child returned}}
        let scratch : ByteArray := ⟨((List.range 32).map fun i => if i < returned then 0xab else 0).toArray⟩
        let expectedWord := UInt256.add (UInt256.ofNat (Data.Bytes.bytesToBigEndianNat scratch)) 1
        let expected := (List.replicate count (IR.be32 expectedWord)).foldl (· ++ ·) .empty
        let seen ← IO.mkRef 0
        let _ ← ByteContent.inspect program plan input fun pc _ _ _ => do
          if pc == element then seen.modify (·+1)
        check ((← seen.get) == count) "the shared array did not read each actual element"
        let final ← Regression.MemorySSA.execute program input
        check (final.halt == .Returned && final.world.hReturn == expected)
          "source-sample array coordinates changed a real caller's final payload"

def run (entry : Invocation) : IO Unit := do
  domain
  callers entry

end Regression.ByteCoordinates
