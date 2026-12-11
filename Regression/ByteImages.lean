import Decompiler.Memory.ByteImageFacts
import Decompiler.Memory.ByteScatterFacts
import Decompiler.Memory.ByteImageResolveFacts
import Regression.ByteContent
import Regression.ByteLoops

namespace Regression.ByteImages

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- Independent small-ring execution, including unaligned words crossing the
    modulus. The modulus affects word starts only, not the following bytes. -/
private def scatterOracle (modulus start count address : Nat) : Option Nat :=
  ((List.range count).reverse.find? fun k =>
    let p := (start+32*k)%modulus
    p ≤ address && address < p+32).map fun k =>
      32*k+(address-(start+32*k)%modulus)

private def scatterCases : IO Unit := do
  for modulus in [32,64,96,256] do
    for start in [0,1,17,31,modulus-17,modulus-1] do
      for count in List.range (2*(modulus/32)+3) do
        for address in List.range (modulus+33) do
          check (wordScatterIndex modulus start (32*count) address ==
            scatterOracle modulus start count address)
            s!"word placement differs from sequential stores: modulus={modulus}, start={start}, count={count}, address={address}"

private def array (seed size : Nat) : ByteArray :=
  ⟨(List.range size).map (fun i => UInt8.ofNat (seed+17*i)) |>.toArray⟩

private def imageCases : IO Unit := do
  let bytes := array 3 64
  let env : Environment := {
    words := fun _ => 0, sources := fun _ _ => .empty,
    saved := fun _ => bytes, storage := fun _ _ => 0 }
  let value := Value.saved 7 (numeral bytes.size)
  -- Query only a few bytes near enormous addresses; no large array exists.
  let some image := ByteImage.writeWords ByteImage.empty (numeral (UInt256.size-16)) value
    | throw (IO.userError "finite modular image rejected")
  for (start,size) in [(0,16),(16,32),(UInt256.size-16,32),(UInt256.size-1,32)] do
    let some query := ByteImage.resolve image (numeral start) (numeral size)
      | throw (IO.userError "complete image query rejected")
    let some result := query.eval env | throw (IO.userError "image query did not evaluate")
    for offset in List.range size do
      let address := start+offset
      let expected := if UInt256.size-16 ≤ address && address < UInt256.size+16 then
          bytes[address-(UInt256.size-16)]?.getD 0
        else if 16 ≤ address && address < 48 then bytes[32+address-16]?.getD 0
        else 0
      check (result.at offset == expected) "word bytes were wrapped instead of word starts"
  -- Ordinary overlaps use last-write-wins content, including partial words.
  let some first := ByteImage.write ByteImage.empty (numeral 7) (numeral 64) value
    | throw (IO.userError "first image update rejected")
  let some second := ByteImage.write first (numeral 23) (numeral 32) (.word (numeral 42))
    | throw (IO.userError "overlapping image update rejected")
  let memory := MachineState.writeBytes
    (MachineState.writeBytes .empty bytes 7) (IR.be32 42) 23
  for (start,size) in [(0,100),(7,64),(20,42),(90,4)] do
    let some query := ByteImage.resolve second (numeral start) (numeral size)
      | throw (IO.userError "overlap query rejected")
    let some result := query.eval env | throw (IO.userError "overlap query did not evaluate")
    check (result.toBytes == MachineState.readPadded memory start size)
      "image disagrees with concrete overlapping writes"

/-- End-to-end precision is an explicit acceptance condition. Merely
    completing analysis or recognizing loop shapes is insufficient. -/
private def noExplicitMemory (text : String) : IO Unit := do
  for token in ["mload(","mstore(","mstore8(","mcopy(","memory[","cell[","word_at("] do
    check (!text.contains token) s!"WETH reading still contains explicit memory: {token}"

private def wethCases (entry : Invocation) : IO Unit := do
  let code := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let p := decompile fullTrace code
  let prepared := prepareReading p
  noExplicitMemory prepared.render
  noExplicitMemory prepared.renderSourceOrder
  let some display := prepared.display | throw (IO.userError "WETH reading plan missing")
  let display := display.1
  -- Every retained recurrence must visibly build the payload that downstream
  -- ABI copying/RETURN consumes. In particular storage extraction may not
  -- become a whole-buffer helper followed by a loop with no byte production.
  for (listing,sourceOrder) in [(prepared.render,false),(prepared.renderSourceOrder,true)] do
    for (header,summary) in display.content.loops.toList do
      Regression.ByteLoops.checkBuilder listing header (summary.sourceKind == .storage) sourceOrder
  -- Both getter sites must have actual byte-value operands; a printer-only
  -- substitution would pass token checks but fail this and the trace checks.
  let returns := p.sourceSSA.filter fun row => row.instruction.opcode == 0xf3
  check ((returns.filter fun row => display.content.consumers.contains row.pc).size ≥ 2)
    "WETH string RETURN values are absent from the content plan"
  for (slot,selector) in [(0,"06fdde03"),(1,"95d89b41")] do
    for length in [0,1,2,7,31,32,33,63,64,65,96,127,128,129] do
      for longFlag in [false,true] do
        if !longFlag && length > 127 then continue
        -- Exercise noncanonical encodings too: the branch is chosen by the
        -- decoded length, not by a source-language assumption about the flag.
        let encodedNat := if longFlag then 2*length+1 else
          (array (11+slot) 31).data.toList.foldl (fun n b => 256*n+b.toNat) 0 * 256 + 2*length
        let encoded := UInt256.ofNat encodedNat
        let raw := array (11+slot) (((length+31)/32)*32)
        let payload := if length ≤ 31 then
            (IR.be32 (UInt256.ofNat (encodedNat/256*256))).extract 0 length
          else raw.extract 0 length
        let root := keccak256 (IR.be32 (UInt256.ofNat slot))
        let mut storage := Account.empty.storage.set (UInt256.ofNat slot) encoded
        for k in List.range ((length+31)/32) do
          -- The last storage word deliberately has dirty trailing bytes.
          let word := UInt256.ofNat ((MachineState.readPadded raw (32*k) 32).data.toList.foldl
            (fun n b => 256*n+b.toNat) 0)
          storage := storage.set (root+UInt256.ofNat k) word
        let account := {Account.empty with code,storage}
        let input := {entry with
          gas := 10000000
          environment := {entry.environment with calldata := Hex.hexToBytes selector,weiValue := 0}
          accounts := entry.accounts.set entry.environment.address account}
        let (builderVisit,builderFinish) ← Regression.ByteLoops.monitorBuilders
          (display.content.loops.toList.map (·.2))
        let fin ← Regression.MemorySSA.execute p input 4096 builderVisit
        let expected := IR.be32 32 ++ IR.be32 (UInt256.ofNat length) ++
          MachineState.readPadded payload 0 (((length+31)/32)*32)
        check (fin.halt == .Returned && fin.observe.hReturn == expected)
          s!"WETH getter returned wrong bytes for slot={slot}, length={length}, flag={longFlag}"
        check ((← builderFinish) > 0)
          "WETH getter byte builders were not compared with actual per-iteration reads"
        check ((← Regression.ByteContent.inspect p display.content input) > 0)
          "WETH recovered byte values were not checked at actual source checkpoints"

def run (entry : Invocation) : IO Unit := do
  scatterCases
  imageCases
  wethCases entry

end Regression.ByteImages
