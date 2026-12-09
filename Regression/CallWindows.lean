import Regression.MemorySSA
import Regression.ByteContent

namespace Regression.CallWindows
open Decompiler EvmSemantics EVM IR Flow

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def word (a : Activation) := a.evidence.bind fun e => e.next.word.map (·.val)
private def dataAt (a : Activation) := a.evidence.bind fun e => e.next.words.map (·.val)
private def program (hex : String) := decompile fullTrace (Hex.hexToBytes hex)

private def singleLine (text : String) :=
  String.join <| (text.splitOn "\n").map (·.trimAsciiStart.toString)

private def withdraw (entry : Invocation) : IO Unit := do
  let p := program (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let arm := (((render p).splitOn "0x2e1a7d4d => {")[1]!.splitOn "stop").head!
  -- The empty caller-memory windows disappear from the reading view. The
  -- tuple still captures the complete child returndata: output capacity zero
  -- does not mean that the child returned no bytes. The executable operands
  -- and the real suspended caller checkpoints are checked independently below.
  check (arm.contains "v598 = evm.calldataload(4)" && arm.contains "log2(be32(v598)," &&
    !arm.contains "v2716 = mload(" &&
    (singleLine arm).contains "(v2724, returndata2724) = evm.call(gas=(iszero(v598) * 0x8fc),target=msg.sender,value=v598,input_data=empty)require(v2724 != 0, failure_data = empty)" &&
    !arm.contains "input_offset=" && !arm.contains "output_offset=" &&
    !arm.contains "word@" && !arm.contains "otherwise" && !arm.contains "cell[") "withdraw contains an unexplained memory temporary"
  let ir := renderIR p
  check (ir.contains "@2800 v2800 = 0x60" && ir.contains "@2813 v2813 = 0x60" &&
    ir.contains "@2816 v2816 = 0x20" && ir.contains "@2818 log2(be32(a2740_0)" &&
    [2573,2579,2651,2657,2804].all (fun pc => ir.contains s!"@{pc} word@{pc} = ")) "missing metered withdraw checkpoint"
  let rule := p.memoryMode.ruleAt
  check ((rule 2800).word == some (.literal 96) && (rule 2813).word == some (.literal 96) &&
    (rule 2816).word == some (.literal 32) && (rule 2818).bytes == some [.input 4]) "withdraw lacks certified executable operands"
  for amount in ([0,7,96] : List UInt256) do
    let sender := entry.environment.caller
    let slot := keccak256 (be32 sender.toUInt256 ++ be32 3)
    let account := {Account.empty with code := p.source,balance := 100,storage := Account.empty.storage.set slot 100}
    -- The child dirties its own pointer and returns 32 bytes to a zero-sized output.
    let child := {Account.empty with code := Hex.hexToBytes "60ff60405260206040f3"}
    let input := {entry with accounts := (entry.accounts.set entry.environment.address account).set sender child
                             environment := {entry.environment with calldata := Hex.hexToBytes "2e1a7d4d" ++ be32 amount}}
    let visits ← IO.mkRef #[]
    let fin ← Regression.MemorySSA.execute p input (visit := fun a => do
      if !a.shell.running || !a.callers.isEmpty then return
      if a.pc == 2800 || a.pc == 2813 then check (word a == some (.lit 96)) "caller pointer lost across CALL"
      else if a.pc == 2818 then check (dataAt a == some [.input 4 amount]) "withdraw log used residual memory"
      else return
      visits.modify (·.push a.pc.toNat))
    let logs := fin.world.substate.logSeries
    check ((← visits.get) == #[2800,2813,2818] && fin.halt == .Success && logs.size == 1 &&
      (logs[0]?.map (·.data)) == some (be32 amount) && (logs[0]?.bind (·.topics[1]?)) == some sender.toUInt256 &&
      (fin.world.accountMap input.environment.address).storage slot == 100-amount) "withdraw trace, amount or final storage"

private def family (entry : Invocation) : IO Unit := do
  let ret := "607f5f5360015f"
  for (opcode,name,hasValue) in [("f1","call",true),("f2","callcode",true),
      ("f4","delegatecall",false),("fa","staticcall",false)] do
    let invoke := (if hasValue then "5f" else "") ++ "61432161ffff" ++ opcode
    let make (outSize outOffset : String) :=
      program ("6060604052" ++ outSize ++ outOffset ++ "5f5f" ++ invoke ++ "5060405100")
    let named := program ("6001608060026040" ++ invoke ++ "00")
    let call (input : String) := "evm." ++ name ++ "(gas=0xffff, target=0x4321, " ++
      (if hasValue then "value=0, " else "") ++ input ++ ")"
    -- A fresh frame's unwritten input is exactly two zero bytes. Keep the
    -- named effect fields, while presenting this recovered byte value directly.
    -- The output write is dead in this fixture, but the executable call still
    -- contains its original nonzero capacity and offset.
    let known := (call "input_data=zero_bytes(2)").replace ", " ","
    check ((singleLine (render named)).contains known &&
      (singleLine (renderSourceOrder named)).contains known &&
      (renderIR named).contains ("evm." ++ name ++ "(gas=") &&
      (renderIR named).contains "output_offset=v2, output_size=v0") s!"named fields for {name}"
    let (ranges,_) := MemoryRangeFlow.analyze named.executable
    let knownPlan := MemoryBytes.analyze named.layout named.source named.sourceSSA ranges
    let echo := {Account.empty with code := Hex.hexToBytes "365f5f37365ff3"}
    let input := {entry with accounts := entry.accounts.set 0x4321 echo}
    check ((← Regression.ByteContent.inspect named knownPlan input) == 1 &&
      (← Regression.MemorySSA.execute named input).world.returnData == ⟨#[0,0]⟩)
      s!"fresh input bytes for {name} disagree with the real child calldata"
    -- An earlier child replaces at most two bytes. Its numeric result is
    -- unknown, but its immutable byte identity is available to the later call.
    -- The short-return case must preserve the unwritten fresh zero byte, and
    -- the long-return case must clip the actual caller-memory write to capacity.
    let unknown := program ("600260405f5f61432261fffffa50" ++
      "6001608060026040" ++ invoke ++ "00")
    let callPC := unknown.source.size-2
    let recovered := (call s!"input_data=bytePart{callPC}_0").replace ", " ","
    check ((singleLine (render unknown)).contains recovered &&
      (singleLine (renderSourceOrder unknown)).contains recovered &&
      (render unknown).contains "prefix(returndata12, 2)" &&
      !(render unknown).contains "memory[")
      s!"returned byte identity was not carried into the second {name}"
    let (ranges,_) := MemoryRangeFlow.analyze unknown.executable
    let unknownPlan := MemoryBytes.analyze unknown.layout unknown.source unknown.sourceSSA ranges
    check (unknownPlan.consumers.contains callPC)
      s!"returned byte input for {name} was only a textual rewrite"
    for (producerCode,expected) in [
        ("5f5ff3", #[0,0]),
        ("607f5f5360015ff3", #[127,0]),
        ("607f5f53609960015360025ff3", #[127,153]),
        ("607f5f53609960015360aa60025360035ff3", #[127,153])] do
      let producer := {Account.empty with code := Hex.hexToBytes producerCode}
      let input := {entry with accounts := (entry.accounts.set 0x4321 echo).set 0x4322 producer}
      check ((← Regression.ByteContent.inspect unknown unknownPlan input) == 2 &&
        (← Regression.MemorySSA.execute unknown input).world.returnData == ⟨expected⟩)
        s!"returned byte input changed the actual child calldata for {name}"
    for (n,off,dynamic,declaredWord,actualWord,value) in [
        ("5f","5f35",95,true,true,96),        -- empty, even with an unknown address
        ("6001","6060",0,true,true,96),       -- starts immediately after the slot
        ("6001","605f",0,false,false,127),    -- overlaps exactly the final byte
        ("6001","5f35",95,false,false,127),   -- unknown address actually overlaps
        ("6002","603f",0,false,true,96)] do  -- capacity overlaps, one returned byte does not
      let p := make n off
      let loadPC := p.source.size-2
      check ((p.memoryMode.ruleAt loadPC).word.isSome == declaredWord) s!"wrong static output window for {name}"
      for exit in ["f3","fd"] do
        let child := {Account.empty with code := Hex.hexToBytes (ret ++ exit)}
        let input := {entry with accounts := entry.accounts.set 0x4321 child
                                 environment := {entry.environment with calldata := be32 dynamic}}
        let seen ← IO.mkRef false
        let fin ← Regression.MemorySSA.execute p input (visit := fun a => do
          -- Child bytecode must not inherit a plan indexed by caller PCs;
          -- the saved caller plan becomes active again after RETURN/REVERT.
          if a.shell.running && !a.callers.isEmpty then
            check (!a.shell.flow.enabled) s!"caller value-flow plan leaked into {name} child code"
          if a.shell.running && a.callers.isEmpty && a.pc.toNat == loadPC then
            check (a.shell.flow.enabled == p.valueFlow.enabled)
              s!"caller value-flow plan was not restored after {name}"
            check ((word a).isSome == actualWord) s!"return prefix clobber for {name}"
            seen.set true)
        check ((← seen.get) && fin.values.observe == [value] && fin.world.returnData == Hex.hexToBytes "7f")
          s!"wrong returned bytes for {name}"
    -- Depth failure returns immediately without writing even the first output byte.
    let p := make "6001" "605f"
    let root := {entry with environment := {entry.environment with depth := 1024}}
    let seen ← IO.mkRef false
    let fin ← Regression.MemorySSA.execute p root (visit := fun a => do
      if a.shell.running && a.pc.toNat == p.source.size-2 then seen.set (word a == some (.lit 96)))
    check ((← seen.get) && fin.values.observe == [96]) s!"immediate {name} lost its caller memory"

private def readWindows : IO Unit := do
  -- Only the first four bytes are passed to STATICCALL. The shared byte
  -- resolver supplies an exact slice of the first immutable word directly;
  -- neither its unread capture alias nor the disjoint word is needed in the
  -- reading view. Both original stores are still metered.
  let p := program "60015f5260026020525f5f60045f61432161fffffa00"
  let text := render p
  check (!text.contains "bytes3" &&
    (singleLine text).contains "input_data=pad_slice(be32(1), 0, 4))" &&
    !text.contains "mstore(" && !text.contains "be32(2)" && !text.contains "memory[" &&
    (renderIR p).contains "@8 word@8 = ")
    "call input did not consume the captured four-byte prefix or retained a disjoint temporary"

private def joined (entry : Invocation) : IO Unit := do
  -- One predecessor supplies an empty output, the other supplies one byte at 0x5f.
  let p := program "606060405234600e575f601156005b60015b605f5f5f61432161fffffa5060405100"
  let readPC := p.source.size-2
  let some windows := (p.memoryMode.ruleAt (p.source.size-6)).call | throw (IO.userError "missing joined call window")
  check (windows.output.offset == some 95 && windows.output.size.isNone && (p.memoryMode.ruleAt readPC).word.isNone)
    "a zero-sized predecessor erased the other incoming output"
  for (value,expected) in [(0,96),(1,127)] do
    let child := {Account.empty with code := Hex.hexToBytes "607f5f5360015ff3"}
    let input := {entry with accounts := entry.accounts.set 0x4321 child
                             environment := {entry.environment with weiValue := value}}
    check ((← Regression.MemorySSA.execute p input).values.observe == [expected]) "joined output lost the selected capacity"
  -- Both predecessors carry the same calldata word under different SSA names.
  let aliases := program "34600b575f355f526010565b5f355f525b60205fa000"
  check ((render aliases).contains "log0(be32(calldata.word(0)))") "a branch-local SSA name escaped into a join"

def run (entry : Invocation) : IO Unit := do
  withdraw entry
  family entry
  joined entry
  readWindows

end Regression.CallWindows
