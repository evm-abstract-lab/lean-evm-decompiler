import Decompiler.High.Artifact

-- The simulation is generic. Check that the real producer selects the
-- optimized shape, including an intervening CALLER, and that changing the
-- selector/argument displacement prevents the call frame from matching.
namespace Regression.PackedFrames
open EvmSemantics EvmLang.High

private def msg? (hex : String) : Option Document := do
  let .ok text := Decompiler.High.command true (Hex.hexToBytes hex) | none
  parseWhole text

private def packet := "5f3560405260405160aa60f81b816020015261bbcc60f01b8160210152604051808203600301815281602301604052805190602001205f5260205ff3"

private def outgoing (offset : String) :=
  "5f3560405260245f60405163aabbccdd60e01b8152338160" ++ offset ++
    "0152602401604051809103906004611388fa5060245ff3"

private def output? (d : Document) (base : Nat) : Option ByteArray := do
  let env := {(default : ExecutionEnv) with
    address := 90, codeAddr := 90, caller := 77, permitStateMutation := true,
    calldata := Data.Bytes.natToBytesPadded base 32}
  let r := d.run ⟨env,.empty,.empty,1000000⟩ 600
  guard (r.status = .finished && r.state.evm.halt == .Returned)
  return r.state.evm.hReturn

#guard (msg? packet).any fun d =>
  d.reading.contains "abi.packed_store<bytes1, bytes2>" &&
  d.reading.contains "evm.keccak256(abi.packed_window<bytes1, bytes2>" &&
  -- At 64 the cursor overwrites the three-byte length with 99.
  [(128,3),(64,99)].all fun (base,n) =>
    let xs := [0xaa,0xbb,0xcc] ++ List.replicate (n-3) 0
    output? d base == some ⟨(be32 (keccak256 ⟨xs.toArray⟩)).toArray⟩

#guard (msg? (outgoing "04")).any fun d =>
  d.reading.contains "abi.packed_store<bytes4, uint256>" &&
  d.reading.contains "evm.caller()" &&
  output? d 128 == some (⟨#[0xaa,0xbb,0xcc,0xdd]⟩ ++ Data.Bytes.natToBytesPadded 77 32)

#guard (msg? (outgoing "05")).any fun d => !(d.reading.contains "abi.packed_store")

end Regression.PackedFrames

-- At the gas boundary, reject only an out-of-profile *entry*. Running
-- the core semantics is still defined, and gas exhaustion stays observable.
namespace Regression.HighEntry
open EvmLang.High

private def checked? (policy : EntryGas) (gas : Nat) : Option Status := do
  let d ← parseWhole (headerFor policy ++ "\n@gas(2, 0) stop")
  let report ← d.runChecked ⟨{(default : EvmSemantics.ExecutionEnv) with
    address := 90, codeAddr := 90},.empty,.empty,gas⟩ 100
  return report.status

#guard checked? .evm64 (2^64) == none
#guard checked? .evm64 (2^64-1) == some .finished
#guard checked? .unrestricted (2^64) == some .finished
#guard checked? .evm64 1 == some .finished

end Regression.HighEntry

-- Exercise the emitted executable AST and the unchanged physical gas plan.
-- AllInputs equivalence is supplied by the producer proofs.
namespace Regression.ScalarReuse
open EvmSemantics EvmLang.High

private def inspect (src : String) (condition : String → Bool) : Bool := Id.run do
  let .ok text := Decompiler.High.command true (Hex.hexToBytes src) | return false
  let some d := parseWhole text | return false
  return condition d.reading

-- DUP wires the shared base back into the subtraction.
#guard inspect "5f35806020018181035f5260205ff3" fun text =>
  text.contains "return pack_bytes<uint256>(32)" && !(text.contains " - ")

-- The same sum occurs twice with opposite argument order.
#guard inspect "5f358060070160078201015f5260205ff3" fun text =>
  text.contains "(x1 + x1)" && !(text.contains "(x0 + 7)")

-- Both zero addition and multiplication by one forward the actual word.
#guard inspect "5f355f016001025f5260205ff3" fun text =>
  text.contains "return pack_bytes<uint256>(evm.calldataload(0))" && !(text.contains " + ") && !(text.contains " * ")

-- The right operand comes from an independent calldata word.
#guard inspect "5f3560203560200190035f5260205ff3" fun text => text.contains " - "

-- The native address is already a 160-bit value. CALLER still executes.
#guard inspect "3373ffffffffffffffffffffffffffffffffffffffff165f5260205ff3" fun text =>
  text.contains "evm.caller()" && !(text.contains "cast<address>")

end Regression.ScalarReuse
