import Regression.ByteContent
import Decompiler.Reading.ByteLift
import Decompiler.Reading.ScalarViews
import Decompiler.Memory.ByteNormalize
import Decompiler.Reading.CaptureJoins

namespace Regression.ReadableReturns

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def scalarForms : IO Unit := do
  let head := Expr.ref (.word 17)
  for form in Reading.ScalarViews.lengthForms head do
    check (Reading.ScalarViews.packedLength? form == some head)
      "a commuted packed-bytes length form was not recovered"
    for raw in [0,1,2,62,63,64,128,254,255,256,UInt256.size-2,UInt256.size-1] do
      let env := fun (_ : SSA.Ref) => UInt256.ofNat raw
      check (form.eval env == some (Reading.ScalarViews.packedLength (UInt256.ofNat raw)))
        "packed length display changed an arbitrary or malformed header"
    -- A near-miss denominator is not this storage representation.
    if let .binary 4 numerator _ := form then
      check ((Reading.ScalarViews.packedLength? (.binary 4 numerator (.lit 3))).isNone)
        "packed length recognition ignored the actual divisor"

/-- Inspect the selected byte-value arm at its *real* EVM consumer. Every
    admitted normal layout must take the concatenation/preserved-value path;
    merely printing a conditional whose guard is always false is a failure. -/
private def inspectLift (display : MemoryPresentation.Plan) (reading : Projection.View)
    (successes : IO.Ref Nat) (pc : Nat) (value : Value)
    (env : Environment) (expected : ByteArray) : IO Unit := do
  let plan := display.content
  -- Layout theorems are conditional on the source facts and sample scope.
  -- This checks that the production adapter supplies those premises at the
  -- actual execution checkpoint, including its selected fast/fallback arm.
  let rec usesFallback : Reading.LayoutFacts.Plan → IO Bool
    | .fallback _ => pure true
    | .value _ => pure false
    | .slice value _ _ => usesFallback value
    | .concat left right => return (← usesFallback left) || (← usesFallback right)
    | .select condition yes no => do
      let some result := condition.eval env.words | throw (IO.userError "undefined prepared layout branch")
      if result.toNat == 0 then usesFallback no else usesFallback yes
    | .guarded tests yes no =>
      if tests.all (Reading.ByteLift.Test.eval env) then usesFallback yes else usesFallback no
  let prepared := display.layout? pc value
  if let some prepared := prepared then
    let some bytes := prepared.eval env | throw (IO.userError s!"prepared layout failed at {pc}")
    check (bytes.toBytes == expected) s!"prepared cooperative layout changed source bytes at {pc}"
  -- Algebraic theorems cover capture substitution and each byte rewrite.
  -- This checks the remaining production boundary: the projection supplied
  -- the correct captured samples, aliases and path facts at this real source
  -- checkpoint, after its coupled printing/demand closure has finished.
  if let some canonical := reading.readingBytePlans[pc]? then
    let some bytes := canonical.eval env |
      throw (IO.userError s!"canonical reading layout failed at {pc}")
    check (bytes.toBytes == expected)
      s!"canonical reading layout changed bytes at source checkpoint {pc}"
  let rec selected : Value → IO Value
    | .select condition yes no => do
      let some result := condition.eval env.words | throw (IO.userError "undefined byte guard")
      if result.toNat == 0 then selected no else selected yes
    | other => pure other
  let names := plan.scalarNames.getD pc []
  let value := value.substitute fun ref => match ref with
    | .word producer => (names.find? (·.2 == producer)).map (·.1)
    | _ => none
  let value ← selected (ByteNormalize.normalize value)
  if let some window := Reading.ByteLift.lower? value then
    let some candidate := window.candidates.find? (fun candidate => candidate.check window env) |
      throw (IO.userError s!"normal WETH byte window still falls back at {pc}")
    let fast := ByteNormalize.normalize (candidate.fast window)
    let some result := fast.eval env | throw (IO.userError "lifted bytes failed at their real consumer")
    check (result.toBytes == expected) s!"lifted return bytes differ from actual EVM memory at {pc}"
    if let some prepared := prepared then
      check (!(← usesFallback prepared)) s!"normal WETH byte layout selected its fallback at {pc}"
    successes.modify (·+1)

private def bytes (n : Nat) : ByteArray :=
  ⟨((List.range n).map fun i => UInt8.ofNat (3+17*i)).toArray⟩

private def storageFor (slot size : Nat) (contents : ByteArray) (shortTag : Bool) := Id.run do
  let mut storage := Account.empty.storage
  if size ≤ 31 then
    let word := Data.Bytes.bytesToBigEndianNat (MachineState.readPadded contents 0 32)
    return storage.set (UInt256.ofNat slot) (UInt256.ofNat (word+2*size))
  storage := storage.set (UInt256.ofNat slot) (UInt256.ofNat (2*size+(if shortTag then 0 else 1)))
  let first := keccak256 (IR.be32 (UInt256.ofNat slot))
  for i in [:((size+31)/32)] do
    let word := Data.Bytes.bytesToBigEndianNat (MachineState.readPadded contents (32*i) 32)
    storage := storage.set (first+UInt256.ofNat i) (UInt256.ofNat word)
  return storage

private def projection (prepared : Reading.Prepared) : IO Projection.View := do
  let p := prepared.program
  let some sourceView := Reading.source? p.layout p.sourceSSA |
    return Projection.build p.layout p.sourceSSA
      (mode := p.memoryMode.forBody p.executable) (flow := p.valueFlow)
      (ranges := p.memoryRanges) (display := prepared.display) (profile := prepared.profile)
  let some layout := Reading.layout? sourceView |
    return Projection.build p.layout p.sourceSSA
      (mode := p.memoryMode.forBody p.executable) (flow := p.valueFlow)
      (ranges := p.memoryRanges) (display := prepared.display) (profile := prepared.profile)
  let evidence := layout.val.operandEvidence sourceView
  return Projection.build p.layout p.sourceSSA (layout.val.argumentEdges sourceView)
    (layout.val.dischargedSites sourceView evidence.targets)
    (p.memoryMode.forBody p.executable) p.valueFlow prepared.program.memoryRanges
    prepared.display (profile := prepared.profile)

private def hasSample : Expr → Bool
  | .sampledUnary .. | .sampledHash .. => true
  | .unary _ a => hasSample a
  | .binary _ a b => hasSample a || hasSample b
  | .ternary _ a b c => hasSample a || hasSample b || hasSample c
  | _ => false

/-- Snapshot algebra assumes that the frontend supplied the original sampled
    word. Exercise that remaining integration boundary through the production
    projection and actual EVM consumers: pure arithmetic must not hide a
    storage, returndata, gas, or hash sample which is later evaluated again. -/
private def sampleEpochs (entry : Invocation) : IO Unit := do
  for (name,hex) in [
      ("storage arithmetic", "5f546001015f5260095f556001601ff3"),
      ("masked storage arithmetic", "5f5460010160ff165f5260095f556001601ff3"),
      ("returndata before call", "3d6001015f525f5f5f5f61432161fffffa506001601ff3"),
      ("gas arithmetic", "5a6001015f526001601ff3"),
      ("hash before memory overwrite", "602a5f5260205f2060010160405260095f526001605ff3")] do
    let p := decompile fullTrace (Hex.hexToBytes hex)
    let prepared := prepareReading p
    let some (display,_) := prepared.display |
      throw (IO.userError s!"missing byte display for {name}")
    let reading ← projection prepared
    let own := {Account.empty with code := p.source,storage := Account.empty.storage.set 0 42}
    let child := {Account.empty with code := Hex.hexToBytes "60ab5f5260205ff3"}
    let input := {entry with accounts :=
      (entry.accounts.set entry.environment.address own).set 0x4321 child}
    let successes ← IO.mkRef 0
    let _ ← Regression.ByteContent.inspect p display.content input fun pc _ env expected => do
      if let some canonical := reading.readingBytePlans[pc]? then
        let some actual := canonical.eval env |
          throw (IO.userError s!"{name}: canonical layout failed at {pc}")
        check (actual.toBytes == expected) s!"{name}: changed sampled bytes at {pc}"
        successes.modify (·+1)
    check ((← successes.get) > 0) s!"{name}: never inspected a canonical consumer"
    check (!(reading.readingBytePlans.toList.any fun (_,plan) => plan.exprs.any hasSample))
      s!"{name}: canonical bytes retained an operation to sample again"

def run (entry : Invocation) : IO Unit := do
  scalarForms
  sampleEpochs entry
  let source := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let p := decompile fullTrace source
  let prepared := prepareReading p
  let some display := prepared.display | throw (IO.userError "WETH byte plan missing")
  let reading ← projection prepared
  let plan := display.1.content
  -- These real source checkpoints exercise presentation's two separate
  -- interfaces: structured scope makes the store binding dead, but its
  -- original RHS still identifies the length sampled by the later MLOAD.
  -- Source order can retain that exact store definition when an unresolved
  -- jump prevents forwarding. The execution loop below visits the restored
  -- source captures and checks the final canonical return at each actual
  -- EVM consumer, including malformed heads.
  check (!reading.readingFallback) "bounded WETH capture recovery failed final dependency closure"
  for (store,length,load) in [(1295,1266,221),(2914,2885,774)] do
    check ((reading.retainedCapture store).isNone &&
      display.1.captureDefinitions[store]? == some (.word (.ref (.word length))) &&
      plan.captures[store]? == display.1.captureDefinitions[store]?)
      "bounded WETH no longer exercises an omitted capture with its original source equation"
    check ((reading.values[load]?).map Prod.fst == some (.ref (.word length)))
      "an archived WETH length capture did not recover its original sampled scalar"
  -- The actual bounded getter copies choose one already-built payload or
  -- empty. A zero-width read of an unrelated header word must not prevent
  -- the production join matcher from sharing the original branch-local
  -- builders. The normalization theorem covers the byte law; this checks
  -- that the real source pipeline delivers that shape to the next stage.
  for (header,summary) in plan.loops.toList do
    if summary.sourceKind != .memory then continue
    let some captured := plan.captures[header]? |
      throw (IO.userError "bounded WETH copy lost its actual captured payload")
    check ((Reading.CaptureJoins.candidate? header captured).isSome)
      "an empty WETH copy arm retained a false dependency and blocked payload coalescing"
  for (selector,slot) in [("06fdde03",0),("95d89b41",1)] do
    for (size,shortTag) in [(0,false),(1,false),(7,false),(31,false),(32,false),
        (33,false),(63,false),(64,false),(65,false),(95,false),(64,true)] do
      let payload := bytes size
      let account := {Account.empty with code := source,storage := storageFor slot size payload shortTag}
      let input := {entry with
        gas := 500000
        accounts := entry.accounts.set entry.environment.address account
        environment := {entry.environment with calldata := Hex.hexToBytes selector}}
      let successes ← IO.mkRef 0
      let _ ← Regression.ByteContent.inspect p plan input (inspectLift display.1 reading successes)
      if size > 31 then
        check ((← successes.get) ≥ 1) "long WETH getter never exercised its readable byte layout"
      let actual ← Regression.MemorySSA.execute p input 4096
      let expected := IR.be32 32 ++ IR.be32 (UInt256.ofNat size) ++
        MachineState.readPadded payload 0 (((size+31)/32)*32)
      check (actual.world.hReturn == expected)
        "WETH getter return differs from independently assembled offset/length/payload"

end Regression.ReadableReturns
