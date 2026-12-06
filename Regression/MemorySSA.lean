import Decompiler

namespace Regression.MemorySSA
open Decompiler EvmSemantics EVM

private def check (ok : Bool) (what : String) : IO Unit := unless ok do throw (IO.userError what)

/-- Exercise the public interpreter at every source checkpoint, including the
    pre-instruction state retained on a fault. -/
def execute (p : Program) (input : Invocation) (fuel := 300) (visit : IR.Activation → IO Unit := fun _ => pure ()) : IO IR.Activation := do
  let some machine := prepare p | throw (IO.userError "memory program rejected")
  let mut a := machine.start input
  let mut ref := input.start p.source
  for _ in [:fuel] do
    let s := a.observe
    check (s.pc == ref.pc && s.stack == ref.stack && s.halt == ref.halt &&
      s.gasAvailable == ref.gasAvailable && s.activeWords == ref.activeWords &&
      s.memory == ref.memory && s.returnData == ref.returnData && s.hReturn == ref.hReturn &&
      s.callStack.length == ref.callStack.length && s.substate.refundBalance == ref.substate.refundBalance &&
      (s.substate.logSeries.map fun l => (l.address,l.topics,l.data)) ==
        (ref.substate.logSeries.map fun l => (l.address,l.topics,l.data))) s!"memory mismatch at {ref.pc}"
    visit a
    if a.done then return a
    a := a.step
    ref := Osaka.next ref
  throw (IO.userError "memory program exceeded fixture fuel")

def run (entry : Invocation) : IO Unit := do
  let program := fun hex => decompile fullTrace (Hex.hexToBytes hex)
  let phi := program "34600b5760075f526010565b60095f525b5f5100"
  check ((phi.memoryMode.useAt 18).first == [7,15]) "missing memory phi on diamond"
  for (cond,expected) in [(0,7),(1,9)] do
    let fin ← execute phi {entry with environment := {entry.environment with weiValue := cond}}
    check (fin.values.observe == [expected]) "wrong incoming word chosen at join"
  let local_ := program "602a5f525f5100"
  check ((local_.memoryMode.useAt 5).first == [3]) "missing store-to-load binding"
  let some machine := prepare local_ | throw (IO.userError "missing local code")
  let after := (machine.start entry).step.step.step
  check (after.shell.world.memory.isEmpty && after.memory.heap.writes.length == 1 &&
    after.observe.memory.size == 32) "word store did not remain virtual"
  -- A dynamic edge skips the store and can enter the same load with fresh memory.
  let jump := program "5f355660075f525b5f5100"
  let fin ← execute jump {entry with environment := {entry.environment with calldata := IR.be32 7}}
  check (fin.values.observe == [0]) "unknown predecessor reused a previous definition"
  let stale := {local_ with memoryMode := .words ((Array.replicate 7 ({} : IR.MemoryUse)).set! 5 ⟨[123],[],[],[]⟩)}
  check ((← execute stale entry).values.observe == [42]) "incorrect producer hint changed behavior"
  let ends := program "602051505900"
  check ((← execute ends entry).values.observe == [64]) "ignored load lost MSIZE"
  check ((← execute ends {entry with gas := 11}).halt == .Exception .OutOfGas) "ignored load lost gas fault"
  let partial_ := program "602a5f5260aa601f535f5100"
  check ((← execute partial_ entry).values.observe == [170]) "partial byte write failed to clobber a word"
  let fused := program "602a5f52600460205260405f2000"
  let fin ← execute fused entry
  check (fin.values.observe == [keccak256 (IR.be32 42 ++ IR.be32 4)]) "hash did not consume exact preimage"
  let weth := decompile fullTrace (Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString)
  check ((weth.memoryMode.useAt 1469).first == [1457] && (weth.memoryMode.useAt 1469).second == [1463]) "WETH9 two-word preimage at PC 1469"

end Regression.MemorySSA
