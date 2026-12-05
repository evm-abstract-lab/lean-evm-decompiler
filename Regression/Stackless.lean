import EvmSemantics.Data.Hex
import Decompiler.Osaka
import Decompiler.IR.Run
import Decompiler.Graph.Flow
import Decompiler.Pass
import Decompiler.Render

namespace Regression.Stackless

open Decompiler EvmSemantics EVM

private def check (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

def invocation (s : State) : Invocation := ⟨s.executionEnv,s.accountMap,s.substate,s.gasAvailable⟩

/-- Differential execution at every source checkpoint, including suspended
    frames and the state just before a child revert. -/
def compare (body : IR.Body) (input : Invocation) (fuel : Nat := 4096) : IO Unit := do
  let mut actual := IR.Runtime.start body input
  let mut ref := input.start body.image.source
  for _ in [:fuel+1] do
    let seen := actual.observe
    check (seen.pc == ref.pc && seen.stack == ref.stack && seen.gasAvailable == ref.gasAvailable &&
      seen.halt == ref.halt && seen.memory == ref.memory && seen.activeWords == ref.activeWords &&
      seen.hReturn == ref.hReturn && seen.returnData == ref.returnData && seen.callStack.length == ref.callStack.length &&
      seen.executionEnv.code == ref.executionEnv.code && seen.executionEnv.address == ref.executionEnv.address)
      s!"register trace diverged at @{ref.pc.toNat}, observed @{seen.pc.toNat}, {reprStr seen.halt}"
    for (f,g) in seen.callStack.zip ref.callStack do
      check (f.pc == g.pc && f.stack == g.stack && f.memory == g.memory && f.gasAvailable == g.gasAvailable)
        s!"suspended SSA continuation differs at @{ref.pc.toNat}"
    if ref.isDone then return
    actual := actual.step
    ref := Osaka.next ref
  throw (IO.userError s!"register trace exceeded {fuel} steps")

private def returnedBytes (program : Program) (entry : Invocation) : IO ByteArray := do
  let some m := prepare program | throw (IO.userError "program rejected")
  let mut r := m.start entry
  for _ in [:32] do
    if r.done then
      check (r.halt == .Returned) "expected RETURN"
      return r.world.hReturn
    r := r.step
  throw (IO.userError "returning program failed to terminate")

private def returnedWord (program : Program) (entry : Invocation) : IO UInt256 := do
  let bytes ← returnedBytes program entry
  check (bytes.size == 32) "expected a returned word"
  return UInt256.ofNat (Data.Bytes.bytesToBigEndianNat bytes)

/-- Mutating an IR binding while retaining the source image must change
    actual execution and its listing. This mutation is deliberately unverified. -/
private def editable (entry : Invocation) : IO Unit := do
  let p := decompile fullTrace (Hex.hexToBytes "60075f5260205ff3")
  let changed := {p with executable := {p.executable with
    statements := p.executable.statements.modify 0 (fun i => {i with action := .constant 9})}}
  check (p.source == changed.source && (← returnedWord p entry) == 7 && (← returnedWord changed entry) == 9)
    "execution bypassed the SSA constant"
  check ((render changed).contains "@0 v0 = 9" && render changed == renderIR changed)
    "a changed executable reused a stale source layout"
  let memory := fun prefixCode => decompile fullTrace (Hex.hexToBytes (prefixCode ++ "595f5260205ff3"))
  check ((← returnedWord (memory "60205150") entry) == 64 && (← returnedWord (memory "") entry) == 0)
    "discarding a loaded word lost the MLOAD memory expansion"
  let pool := Recovery.baseline (Hex.hexToBytes "6001600a5f3960015ff3ab")
  check (!pool.layoutRecovered && render pool == renderIR pool && (← returnedBytes pool entry) == ⟨#[0xab]⟩)
    "the unstructured IR lost the byte read by CODECOPY"
  let wrongFork := {p with executable := {p.executable with fork := .Cancun}}
  check (prepare wrongFork).isNone "Osaka admission accepted a different fork"

private def delegatedStorage (base : Invocation) : IO Unit := do
  let parent := decompile fullTrace (Hex.hexToBytes "5f5f5f5f61432161fffff400")
  let target : AccountAddress := 0x4321
  let child := {Account.empty with code := Hex.hexToBytes "60075f5500"}
  let input := {base with accounts := base.accounts.set target child}
  let some m := prepare parent | throw (IO.userError "delegatecall program rejected")
  let mut r := m.start input
  for _ in [:48] do
    if r.done then break
    r := r.step
  check (r.halt == .Success && r.values.observe == [1] &&
    (r.world.accountMap input.environment.address).storage 0 == 7 && (r.world.accountMap target).storage 0 == 0)
    "delegatecall mixed the code and storage contexts"

def regressions (base : Invocation) : IO Unit := do
  editable base
  delegatedStorage base
  let sample := Hex.hexToBytes "5f35565b005b5f5ffd"
  let analysis := Graph.analyze (Graph.index sample (decode sample.toList))
  let publicCFG := Graph.flow analysis
  let body := IR.Body.ofBytes sample
  let p := decompile fullTrace sample
  check ((render p).contains "match v1 in destinations" && (render p).contains "5 => enter @5" &&
    (render p).contains "_ => fault(BadJumpDestination)" && !(render p).contains "evm {")
    "listing omitted the complete indirect match"
  check ((IR.Targets.compile (Hex.hexToBytes "605b5b00")).pcs == [2]) "accepted a PUSH immediate as a target"
  let stopped := {p with executable := {p.executable with
    statements := p.executable.statements.modify 2 (fun i => {i with action := .stop})}}
  check ((p.successors 2).contains 5 && (stopped.successors 2).isEmpty)
    "the public CFG did not follow the edited control node"
  for dest in [3,5,4] do
    compare body {base with environment := {base.environment with calldata := Data.Bytes.natToBytesPadded dest 32}}
  for dest in [3,5] do
    let some index := analysis.image.blockIndex[dest]? | throw (IO.userError "missing target block")
    check ((publicCFG.successors[0]?.getD []).contains index && (body.successors 2).contains dest)
      s!"CFG omitted block {dest}"
  let height := IR.Body.ofBytes (Hex.hexToBytes "346009576007600e565b600760095b015f5260205ff3")
  for value in [0,1] do
    compare height {base with environment := {base.environment with weiValue := value}}
  for bytes in ["60205150595f5260205ff3","6001600a5f3960015ff3ab","617f","5f5ffd","", "5f01"] do
    compare (IR.Body.ofBytes (Hex.hexToBytes bytes)) base

end Regression.Stackless
