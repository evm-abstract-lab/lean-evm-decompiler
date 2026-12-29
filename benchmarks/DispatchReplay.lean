import Decompiler.High.Artifact

/-!
Execute the saved text under the fixed language and compare each terminal
event with the Osaka machine. The test covers an arbitrary-width PUSH
base, both JUMPI outcomes, and table words with copied suffixes.
-/
open Decompiler EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured

private def sourceRun (s : State) (seen : List Event) : Nat → Option (State × List Event)
  | 0 => none
  | n+1 =>
    if s.isDone then some (s,seen.reverse) else
      let next := Osaka.next s
      sourceRun next ((observe s next).reverse ++ seen) n

private def call (src data : ByteArray) (gas : Nat) : Invocation :=
  let account := {Account.empty with code := src, balance := 10000}
  let payer := {Account.empty with balance := 10000}
  let accounts := (AccountMap.empty.set 90 account).set 77 payer
  {environment := {(default : ExecutionEnv) with
      address := 90, codeAddr := 90, caller := 77, origin := 77, weiValue := 0,
      permitStateMutation := true, calldata := data},
    accounts, substate := {Substate.empty with originalAccountMap := accounts}, gas}

private def checkExit (s : State) : List Event → Bool
  | [.exit h gas data _] => h == s.halt && gas == s.gasAvailable && data == s.hReturn
  | _ => false

private def check (root file : String) : IO Unit := do
  let path := root ++ "/" ++ file
  let src := Hex.hexToBytes (← IO.FS.readFile (path ++ ".hex")).trimAscii.toString
  let text ← IO.FS.readFile (path ++ ".evm")
  let some doc := EvmLang.High.parseWhole text | throw (IO.userError s!"parse {file}")
  unless doc.code == src.data.toList do throw (IO.userError s!"source {file}")
  let controls := if file.startsWith "taken" then [0,1] else [1]
  let keys := if file.startsWith "copy" then List.range 256
    else if file.startsWith "slab" then List.range 64
    else (List.range 10) ++ [31,255,2^251-1,2^251,2^251+3,2^251+4,2^255+5,2^256-1]
  for arg in keys do
    for flag in controls do
      let word := if file.startsWith "copy" then arg * 2^248 else arg
      let data := Data.Bytes.natToBytesPadded word 32 ++ Data.Bytes.natToBytesPadded flag 32
      for gas in [:109] do
        let inv := call src data gas
        let some (raw,events) := sourceRun (inv.start src) [] 128 | throw (IO.userError "source fuel")
        let high := doc.run (input inv) 2000
        let out := high.state.evm
        unless decide (high.status = .finished) && raw.isDone && raw.halt == out.halt &&
            raw.gasAvailable == out.gasAvailable && raw.hReturn == out.hReturn &&
            checkExit raw events && checkExit raw high.events do
          throw (IO.userError s!"different results at {file} {arg} {gas}")
        let status ← match raw.halt with
          | .Exception .BadJumpDestination => pure "invalid_target"
          | .Success => pure "stop"
          | .Exception .OutOfGas => pure "oog"
          | .Reverted => pure "revert"
          | .Returned => pure "return"
          | _ => throw (IO.userError "unexpected outcome")
        IO.println s!"{file},{arg},{flag},{gas},{status},{raw.pc.toNat},{raw.gasAvailable},{Hex.bytesToHex raw.hReturn},{raw.activeWords},{out.activeWords}"

def main (args : List String) : IO Unit := do
  let root::files := args | throw (IO.userError "expected the example directory and case names")
  IO.println "file,value,flag,gas,outcome,pc,left,output,sourceWords,reportedWords"
  for kind in files do
    for profile in ["evm64","unrestricted"] do
      check root (kind ++ "_" ++ profile)
