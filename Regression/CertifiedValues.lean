import Regression.MemorySSA

namespace Regression.CertifiedValues
open Decompiler EvmSemantics EVM IR Flow

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def program (hex : String) := decompile fullTrace (Hex.hexToBytes hex)

private def bound (a : Activation) := a.evidence.bind fun e => e.next.word.map (·.val)
private def payload (a : Activation) := a.evidence.bind fun e => e.next.words.map (·.val)

private def joins (entry : Invocation) : IO Unit := do
  let p := program "36600c5760606040526013565b5f5f356040525b60405100"
  check ((p.memoryMode.hintAt 22).values == [96] && (p.memoryMode.ruleAt 22).word == some (.argument 64))
    "a nonexhaustive singleton became a constant at the join"
  let text := render p
  check (text.contains "mem64 = 0x60" && text.contains "mem64 = evm.calldataload(0)" && text.contains "v22 = mem64" &&
    !(text.contains "v22 = 0x60") && (renderIR p).contains "...params19, mem64)")
    "the chosen path must supply the scalar block parameter"
  for (data,w) in [(ByteArray.empty,Word.lit 96),(be32 7,Word.input 0 7),(be32 96,Word.input 0 96)] do
    let input := {entry with environment := {entry.environment with calldata := data}}
    let seen ← IO.mkRef false
    let fin ← Regression.MemorySSA.execute p input (visit := fun a => do
      if a.pc == 22 && a.shell.running then
        check (bound a == some w) "the executable did not bind the actual reaching word"
        seen.set true)
    check ((← seen.get) && fin.values.observe.head? == some w.raw) "unexecuted or incorrect joined MLOAD"
  let same := program "34600b5760075f526010565b60075f525b5f5100"
  check ((same.memoryMode.ruleAt 18).word == some (.literal 7)) "two definitions of the same constant"
  let partial_ := program "602a5f5260aa601f535f5100"
  check ((partial_.memoryMode.ruleAt 10).word.isNone) "partial overwrite certified a stale definition"
  let bad ← Regression.MemorySSA.execute partial_ entry
  check (bad.values.observe == [170]) "overlap selected the stale word"
  let jump := program "5f355660075f525b5f5100"
  check ((jump.memoryMode.ruleAt 9).word.isNone) "unresolved predecessor skipping the write lost its edge"
  let b := p.executable
  check ((MemoryValue.compile b 1).val.isEmpty) "published a partial fixpoint"

private def aliasesAndLoops (entry : Invocation) : IO Unit := do
  let alias := program "36600c5760606040526015565b60075f35526015565b60405100"
  check ((alias.memoryMode.ruleAt 24).word.isNone) "an unknown write address cannot justify a merged word"
  for (data,w,fromSSA) in [(ByteArray.empty,96,true),(be32 64,7,false),(be32 128,0,false)] do
    let input := {entry with environment := {entry.environment with calldata := data}}
    let fin ← Regression.MemorySSA.execute alias input (visit := fun a => do
      if a.shell.running && a.pc == 24 then
        check ((bound a).isSome == fromSSA) "incorrect reaching definition after a may-alias store")
    check (fin.values.observe == [w]) "wrong value after a may-alias write"
  -- The shared MSTORE writes to 64 on one call site and 32 on the other.
  let shared := program "34600c5760153660406012565b601a3660205b52565b604051005b60205100"
  for pc in [24,29] do
    check ((shared.memoryMode.ruleAt pc).word.isNone) "a shared variable-offset store created an undefined named operand"
  for value in [0,1] do
    let input := {entry with environment := {entry.environment with weiValue := value, calldata := be32 7}}
    let fin ← Regression.MemorySSA.execute shared input
    check (fin.values.observe == [32]) "shared writer lost its actual scalar"
  let loop := program "606060405260015b604051508015601a5734604052505f6007565b00"
  check ((loop.memoryMode.ruleAt 10).word == some (.argument 64)) "loop entry ignored a back edge"
  let visits ← IO.mkRef #[]
  let _ ← Regression.MemorySSA.execute loop entry (visit := fun a => do
    if a.shell.running && a.pc == 10 then visits.modify (·.push (bound a)))
  check ((← visits.get) == #[some (.lit 96),some (.payment entry.environment.weiValue)])
    "the second iteration reused the entry value"

private def summaries (entry : Invocation) : IO Unit := do
  -- The shared helper uses the same return label and leaves a different caller word under it.
  let p := program "34600d57600760336017601e565b600960336017601e565b505f525f51005b60026003015056"
  let some r := p.memoryReport | throw (IO.userError "missing analysis outcome")
  check (r.status == .complete && r.processed == r.discovered && r.summaryHits > 0 &&
    (p.memoryMode.ruleAt 28).word == some (.argument 0)) "caller suffix was joined or the helper was not reused"
  for (value,expected) in [(0,7),(1,9)] do
    let input := {entry with environment := {entry.environment with weiValue := value}}
    check ((← Regression.MemorySSA.execute p input).values.observe == [expected]) "wrong caller suffix on a backward return"
  let limited := (Pass.propagateValues fullTrace (some 1)).run p.source p
  check ((limited.memoryReport.any fun info => info.status matches .contextLimit _) &&
    (limited.memoryMode.ruleAt 28).word.isNone) "a limited rerun retained a stale status or table"
  let cut := MemoryValue.analyze p.executable 0
  check (cut.report.status == .contextLimit 0 && cut.table.val.isEmpty) "zero-budget entry was marked complete"
  let empty := MemoryValue.analyze (Body.ofBytes .empty) 0
  check (empty.report.status == .complete && empty.report.processed == 0) "empty bytecode reported an exhausted budget"
  let deep := MemoryValue.analyze (Body.ofBytes ⟨Array.replicate 97 0x5f ++ #[0]⟩) 1000
  check (deep.report.status == .stackLimit 97 97 96 && deep.table.val.isEmpty) "stack limit reported as context limit"

private def deposit (entry : Invocation) : IO Unit := do
  let weth := program (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let mode := weth.memoryMode
  check ((mode.ruleAt 1225).word == some (.literal 96) && (mode.ruleAt 1238).word == some (.literal 96) &&
    (mode.ruleAt 1241).word == some (.literal 32) && (mode.ruleAt 1243).size == some 32 &&
    (mode.ruleAt 1243).bytes == some [.payment] && (mode.ruleAt 1152).bytes == some [.caller,.literal 3])
    "WETH9 deposit lost its pointer, length or SSA operands"
  let text := render weth
  let ir := renderIR weth
  -- The initial free-pointer store also reaches residual byte regions in
  -- other selectors. The reading view keeps that shared field explicit,
  -- while the complete log payload retains its independent value view.
  check (text.contains "v1152 = keccak256(be32(msg.sender) ++ be32(3))" &&
    text.contains "log2(be32(msg.value)," && text.contains "v1225 = mload(0x40)" && text.contains "v1238 = mload(0x40)" &&
    ir.contains "v1225 = 0x60" && ir.contains "v1238 = 0x60" && ir.contains "v1241 = 0x20")
    "the executable listing and reading view disagree about the deposit operands"
  for (hex,n) in ["","ff","abcd","123456","d0e30db0"].zipIdx do
    let sender := AccountAddress.ofUInt256 (UInt256.ofNat (0xab+n))
    let payment := UInt256.ofNat (7+100*n)
    let env := {entry.environment with caller := sender, weiValue := payment, calldata := Hex.hexToBytes hex}
    let input := {entry with environment := env}
    let seen ← IO.mkRef #[]
    let fin ← Regression.MemorySSA.execute weth input (visit := fun a => do
      if !a.shell.running then return
      let pc := a.pc.toNat
      if pc == 1152 then check (payload a == some [.caller sender,.lit 3]) "hash read raw memory"
      else if pc == 1225 || pc == 1238 then check (bound a == some (.lit 96)) "pointer was only a display hint"
      else if pc == 1243 then check (payload a == some [.payment payment]) "LOG did not receive CALLVALUE"
      else return
      seen.modify (·.push pc))
    let logs := fin.world.substate.logSeries
    check ((← seen.get) == #[1152,1225,1238,1243] && fin.halt == .Success &&
      logs.size == 1 && (logs[0]?.map (·.data)) == some (be32 payment) &&
      (logs[0]?.bind (fun l => l.topics[1]?)) == some sender.toUInt256) "wrong deposit trace, log data or sender"

private def metering (entry : Invocation) : IO Unit := do
  let p := program "602a5f525f5100"
  let fault ← Regression.MemorySSA.execute p {entry with gas := 13}
  check (fault.pc == 5 && fault.halt == .Exception .OutOfGas && bound fault == some (.lit 42))
    "bound MLOAD skipped its own gas or lost the pre-fault state"
  let extent := program "602a6040525900"
  check ((render extent).contains "mstore(0x40, 0x2a)" && (← Regression.MemorySSA.execute extent entry).values.observe == [96])
    "a later MSIZE observes the extent created by the store"
  let some first := p.executable.statements[0]? | throw (IO.userError "missing first instruction")
  let altered := {p with executable := {p.executable with
    statements := p.executable.statements.set! 0 {first with action := .constant 77}}}
  let some m := prepare altered | throw (IO.userError "edited body rejected")
  let start := m.start entry
  check ((start.mode.ruleAt 5).word.isNone && !(renderIR altered).contains "v5 = 0x2a" &&
    start.step.step.step.step.step.values.observe == [77]) "edited code reused a stale operand"

def run (entry : Invocation) : IO Unit := do
  joins entry
  aliasesAndLoops entry
  summaries entry
  deposit entry
  metering entry

end Regression.CertifiedValues
