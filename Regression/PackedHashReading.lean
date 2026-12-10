import Decompiler
import Regression.MemorySSA

namespace Regression.PackedHashReading

open Decompiler EvmSemantics EVM MemoryBytes MemoryPresentation.PackedHash

private def check (ok : Bool) (why : String) : IO Unit := unless ok do throw (IO.userError why)

private def invocation (data : ByteArray) : Invocation :=
  let env : ExecutionEnv := {
    address := 0x1234, origin := 128, caller := 128, weiValue := 0, calldata := data,
    code := .empty, codeAddr := 0x1234, gasPrice := 0, header := default, depth := 0,
    permitStateMutation := true, blobVersionedHashes := #[], fork := .Osaka }
  ⟨env,default,Substate.empty,3000000⟩

structure Observation where
  site : Nat
  base : Nat
  header : Nat
  width : Nat
  next : Nat
  canonical : Bool
  bytes : ByteArray
  digest : UInt256
  tailBefore : ByteArray
  tailAfter : ByteArray
  deriving Inhabited

/-- At every accepted hash reached by the concrete invocation, compare the
    complete outgoing memory (including the end of the last 32-byte store),
    the two physical hash operands and the following digest. A separate
    reference EVM runs alongside the optimized source checkpoints. -/
private def inspect (p : Program) (plan : Plan) (input : Invocation) : IO (Array Observation) := do
  let words ← IO.mkRef ({} : Std.HashMap SSA.Ref UInt256)
  let previous ← IO.mkRef (none : Option SSA.Ref)
  let digest ← IO.mkRef (none : Option UInt256)
  let origins ← IO.mkRef ({} : Std.HashMap Nat ByteArray)
  let observed ← IO.mkRef (#[] : Array Observation)
  let rows := Std.HashMap.ofList (p.sourceSSA.toList.map (fun row => (row.pc,row)))
  let owners := Std.HashSet.ofList (plan.packets.toList.map (fun (_,f) => f.owner))
  let _ ← Regression.MemorySSA.execute p input 4096 fun a => do
    if !a.shell.running || !a.callers.isEmpty then return
    let st := a.observe
    let pc := st.pc.toNat
    if let some expected ← digest.get then
      check (st.stack.head? == some expected) s!"wrong packed hash before PC {pc}"
      digest.set none
    if let some r ← previous.get then
      if let some w := st.stack.head? then words.modify (·.insert r w)
    previous.set ((rows[pc]?).bind (·.output))
    if owners.contains pc then
      for (value,depth) in st.stack.zipIdx do words.modify (·.insert (.entry pc depth) value)
    let some (f,role) := plan.atSite pc | return
    let vars ← words.get
    let some anchor := vars[SSA.Ref.word f.anchor]? | throw (IO.userError "missing original cursor sample")
    let env := fun ref => vars.getD ref 0
    if role == .field then
      let some field := f.fields.find? (·.site == pc) | throw (IO.userError "missing store")
      check (field.operand.refs.all vars.contains && st.stack[0]? == some (UInt256.ofNat (fieldStart anchor field)) &&
        st.stack[1]? == some (field.operand.eval env)) s!"source field mismatch at {pc}"
      if f.fields.head?.any (·.site == pc) then origins.modify (·.insert f.hash st.memory)
    if role != .hash then return
    let some before := (← origins.get)[pc]? | throw (IO.userError "missing pre-allocation memory")
    check (MachineState.readWord before f.slot == f.head anchor) s!"incorrect cursor sample at {pc}"
    let actual := f.forward anchor env (.ofBytes before)
    let some offset := st.stack[0]? | throw (IO.userError "missing hash offset")
    let some width := st.stack[1]? | throw (IO.userError "missing hash length")
    let bytes := MachineState.readPadded st.memory offset.toNat width.toNat
    check (actual.after.size == st.memory.size && actual.after.toBytes == st.memory)
      s!"outgoing allocated memory or spill differs at {pc}"
    check (actual.length == width && (offsetWord actual.header 32) == offset && actual.data.size == bytes.size &&
      actual.data.toBytes == bytes && actual.next == MachineState.readWord st.memory f.slot)
      s!"hash window or outgoing cursor mismatch at {pc}"
    let normal := (f.normal? anchor).isSome && MachineState.readWord before f.slot == f.head anchor
    if normal then check ((f.encoded env).toBytes == bytes) s!"ABI bytes mismatch at {pc}"
    let expected := UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (Crypto.Keccak.hash bytes))
    digest.set (some expected)
    let tail := 32-(f.fields.getLast?.map (·.width)).getD 32
    observed.modify (·.push ⟨pc,anchor.toNat,actual.header.toNat,bytes.size,actual.next.toNat,normal,bytes,expected,
      MachineState.readPadded before actual.next.toNat tail,MachineState.readPadded st.memory actual.next.toNat tail⟩)
  check (← digest.get).isNone "last hash result not observed"
  return ← observed.get

def router (p : Program) (plan : Plan) : IO Unit := do
  let token : UInt256 := 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48
  let data := ([token,1,0,0,128,UInt256.ofNat (UInt256.size-1)] : List UInt256).foldl
    (fun b n => b ++ IR.be32 n) (Hex.hexToBytes "02751cec")
  let xs ← inspect p plan (invocation data)
  let [salt,pair] := xs.toList | throw (IO.userError s!"expected both Router hashes, got {xs.size}")
  let weth := Hex.hexToBytes "c02aaa39b223fe8d0a0e5c4f27ead9083c756cc2"
  check (salt.site == 16682 && salt.base == 128 && salt.canonical && salt.next == 200 &&
    salt.bytes == (IR.be32 token).extract 12 32 ++ weth) "wrong Router packed token order"
  let factory := Hex.hexToBytes "5c69bee701ef814a2b6a3edd4b1652cb9cc5aa6f"
  let initHash := Hex.hexToBytes "96e8ac4277198ff8b6f785478aa9a39f403cb768dd02cbee326c3e7da348845f"
  check (pair.site == 16808 && pair.canonical && pair.header == 200 && pair.next == 317 &&
    pair.bytes == Hex.hexToBytes "ff" ++ factory ++ IR.be32 salt.digest ++ initHash &&
    (IR.be32 pair.digest).extract 12 32 == Hex.hexToBytes "b4e16d0168e52d35cacd2c6185b44281ec28c9dc")
    "outer Router hash did not give the USDC/WETH pair"

def boundaries : IO Unit := do
  let code := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/packed-hash-cursor.hex").trimAscii.toString
  let p := decompile fullTrace code
  let plan := analyze (Graph.index code (p.sourceSSA.map (·.instruction)).toList)
  let [(_,f)] := plan.packets.toList | throw (IO.userError "fixture should contain one packed allocation")
  let a := UInt256.ofNat (2^200+1)
  let b : UInt256 := 2
  for base in [128,317,44] do
    let data := IR.be32 (UInt256.ofNat base) ++ IR.be32 a ++ IR.be32 b
    let xs ← inspect p plan (invocation data)
    let [sample] := xs.toList | throw (IO.userError "fixture did not hash once")
    let packed := (IR.be32 a).extract 12 32 ++ (IR.be32 b).extract 12 32
    if base == 128 then
      check (sample.tailBefore == ⟨Array.replicate 12 255⟩ && sample.tailAfter == ⟨Array.replicate 12 0⟩)
        "MSTORE did not overwrite the twelve old bytes beyond the published cursor"
    if base == 44 then
      check (!sample.canonical && sample.header == 1 && sample.width == 83 && sample.bytes != packed && sample.next == 116)
        "overwritten cursor or aliased preimage was treated as ordinary packed data"
    else
      check (sample.canonical && sample.bytes == packed && sample.width == 40 && sample.next == base+72)
        "incorrect address truncation or cursor advance"
  let some fld := f.fields.getLast? | throw (IO.userError "missing last field")
  let bad := code.set! fld.site 0x53
  check (analyze (Graph.index bad (decode bad.toList))).packets.isEmpty "accepted a partial MSTORE8 as a packed word store"
  let first ← f.fields.head?.getDM (throw (IO.userError "missing first field"))
  let pos := first.site+1
  let observed := code.extract 0 pos ++ Hex.hexToBytes "5950" ++ code.extract pos code.size
  check (analyze (Graph.index observed (decode observed.toList))).packets.isEmpty
    "folded stores across an intervening MSIZE observation"
  check (!(f.normal? (UInt256.ofNat (UInt256.size-40))).isSome) "wrapped field assumed contiguous"

end Regression.PackedHashReading
