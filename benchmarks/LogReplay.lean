import Decompiler.High.Artifact
import Batteries.Tactic.OpenPrivate

/-!
Replay the actual CLI documents with the pinned language interpreter.
This checks native parsing, event order, raw and effective logs, observed
exit fields, paid words and the retained balance on a source exception.
Use with benchmarks/compare_logs.py. The checker calls the executable
source semantics, Document.runChecked and a second walk using Document.step.
-/
open Decompiler EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured

private structure Captured where
  address : Nat
  topics : List Nat
  bytes : ByteArray
  deriving BEq

private def capture (e : LogEntry) : Captured :=
  ⟨e.address.val, e.topics.toList.map UInt256.toNat, e.data⟩

private def logs (w : World) : List Captured := w.substate.logSeries.toList.map capture

private def wordHex (n : Nat) (length : Nat) :=
  Hex.bytesToHex (Data.Bytes.natToBytesPadded n length)

private def renderLogs (entries : List Captured) : String :=
  String.intercalate ";" (entries.map fun e =>
    String.intercalate ":" [wordHex e.address 20,
      String.intercalate "," (e.topics.map fun v => wordHex v 32), Hex.bytesToHex e.bytes])

private def eventCheck (state : State) (expected : List Captured) : List Event → Bool
  | .log entry :: rest => match expected with
    | [] => false
    | e::es => capture entry == e && eventCheck state es rest
  | [.exit h remaining data w] =>
    expected.isEmpty && h == state.halt && remaining == state.gasAvailable && data == state.hReturn &&
      logs w == logs (snapshot state)
  | _ => false

private def effectiveLogs (before after : State) :=
  logs (effectiveWorld (snapshot before) after.halt (snapshot after))

/-- These synthetic messages have no account-mutating operations. Check
    only the selected accounts and the refund counter here. -/
private def sameAccounts (initial final : State) : Bool :=
  initial.substate.refundBalance == final.substate.refundBalance &&
    [initial.executionEnv.caller,initial.executionEnv.address,initial.executionEnv.codeAddr].all (fun address =>
      let old := initial.accountMap address
      let fresh := final.accountMap address
      old.balance == fresh.balance && old.nonce == fresh.nonce && old.code == fresh.code)

private def point (s : State) : String :=
  s!"{s.pc.toNat}:{s.gasAvailable}:{s.activeWords.toNat}:{s.substate.logSeries.size}"

private def logPoint (n : Nat) (s t : State) : List Nat :=
  [n, s.gasAvailable, t.gasAvailable, s.activeWords.toNat, t.activeWords.toNat,
    s.substate.logSeries.size, t.substate.logSeries.size]

open private EvmLang.High.operation from EvmLang.Native

/-- This second walk observes the actual primitive boundary independently
    of the final report. The fixed interpreter still executes every step. -/
private def highPoints (d : Document) (m : EvmLang.High.Machine) (seen : List (List Nat)) :
    Nat → Option (List (List Nat))
  | 0 => none
  | n+1 => do
    if m.done then return seen.reverse
    let (next,_) ← d.step m
    let more := match m.control with
      | .args (.prim name _) _ [] =>
        match EvmLang.High.operation name with
        | some (.Log k) => logPoint k.topics.val m.evm next.evm :: seen
        | _ => seen
      | _ => seen
    highPoints d next more n

private def rawRun (s : State) (seen : List Event) (starts : List String)
    (charges : List (List Nat)) :
    Nat → Option (State × List Event × List String × List (List Nat))
  | 0 => none
  | n+1 =>
    if s.isDone then some (s,seen.reverse,starts.reverse,charges.reverse) else
      let next := Osaka.next s
      let more := match s.decodedOp with
        | some (.Log k) => logPoint k.topics.val s next :: charges
        | _ => charges
      rawRun next ((observe s next).reverse ++ seen) (point s :: starts) more n

private structure Trial where
  name : String
  tag : String
  context : AccountAddress
  codeAddress : AccountAddress
  amount : UInt256
  readOnly : Bool
  data : ByteArray
  gas : List (Nat × Nat)

private def invocation (src : ByteArray) (t : Trial) (gas : Nat) : Invocation :=
  let funded := {Account.empty with balance := UInt256.ofNat (2^256-1)}
  let contract := {funded with code := src}
  let accounts := ((AccountMap.empty.set 77 funded).set t.context funded).set t.codeAddress contract
  {environment := {(default : ExecutionEnv) with
      address := t.context, codeAddr := t.codeAddress,
      caller := 77, origin := 77, calldata := t.data, weiValue := t.amount,
      permitStateMutation := !t.readOnly},
    accounts, substate := {Substate.empty with originalAccountMap := accounts}, gas}

private def parseTrial (line : String) : Option Trial := do
  let [name,tag,owner,location,amount,flag,data,gas] := line.splitOn "\t" | none
  let allowed (c : Char) := c.isAlphanum || c == '_'
  guard (!name.isEmpty && name.toList.all allowed && !tag.isEmpty && tag.toList.all allowed)
  let account ← owner.toNat?
  let address ← location.toNat?
  let value ← amount.toNat?
  guard (value < 2^256 && (flag == "0" || flag == "1"))
  let ranges ← (gas.splitOn ",").mapM fun span => do
    let [a,b] := span.splitOn "-" | none
    let low ← a.toNat?
    let high ← b.toNat?
    guard (low ≤ high && high < 2^64)
    return (low,high)
  if ok : account < AccountAddress.size ∧ address < AccountAddress.size then
    return ⟨name,tag,⟨account,ok.1⟩,⟨address,ok.2⟩,
      UInt256.ofNat value,flag == "1",Hex.hexToBytes data,ranges⟩
  none

private def status (s : State) : Option String :=
  match s.halt with
  | .Success => some "stop"
  | .Returned => some "return"
  | .Reverted => some "revert"
  | .Exception .OutOfGas => some "oog"
  | .Exception .StaticModeViolation => some "static"
  | _ => none

private def readDocument (path : String) (src : ByteArray) (profile : EntryGas) : IO Document := do
  let text ← IO.FS.readFile (path ++ "." ++ profile.name ++ ".evm")
  let some doc := EvmLang.High.parseWhole text | throw (IO.userError s!"parse {path}")
  unless doc.code == src.data.toList && doc.entryGas == profile && doc.pretty == text do
    throw (IO.userError s!"identity or canonical form {path} {profile.name}")
  return doc

private def runTrial (root : String) (t : Trial) : IO Unit := do
  let path := root ++ "/" ++ t.name
  let src := Hex.hexToBytes (← IO.FS.readFile (path ++ ".hex")).trimAscii.toString
  let docs ← [EntryGas.evm64,.unrestricted].mapM (readDocument path src)
  for (start,last) in t.gas do
    for gas in [start:last+1] do
      let inv := invocation src t gas
      let initial := inv.start src
      let context := s!"{t.name} {t.tag} {gas}"
      let some (raw,events,steps,charges) := rawRun initial [] [] [] 512 |
        throw (IO.userError s!"reference fuel {context}")
      let history := logs (snapshot raw)
      let effective := effectiveLogs initial raw
      let some outcome := status raw | throw (IO.userError s!"unexpected halt {context}")
      unless raw.isDone && sameAccounts initial raw && eventCheck raw history events do
        throw (IO.userError s!"physical event stream {context}")
      for doc in docs do
        let some high := doc.runChecked (input inv) 16384 |
          throw (IO.userError s!"entry admission {context} {doc.entryGas.name}")
        let observed := highPoints doc (doc.start (input inv)) [] 16384
        unless observed == some charges do
          throw (IO.userError s!"log checkpoints {context} {doc.entryGas.name}: {repr observed} / {repr charges}")
        let out := high.state.evm
        unless decide (high.status = .finished) && out.isDone && raw.halt == out.halt &&
            raw.gasAvailable == out.gasAvailable && raw.hReturn == out.hReturn &&
            raw.activeWords == out.activeWords && sameAccounts initial out &&
            logs (snapshot out) == history &&
            effectiveLogs initial out == effective && eventCheck out history high.events do
          throw (IO.userError (s!"different report {context} {doc.entryGas.name}" ++
            s!" raw {repr raw.halt} gas {raw.gasAvailable} words {raw.activeWords}" ++
            s!" logs {renderLogs history}, language {repr out.halt} gas {out.gasAvailable}" ++
            s!" words {out.activeWords} logs {renderLogs (logs (snapshot out))}"))
      IO.println (String.intercalate "\t" [t.name,t.tag,toString gas,outcome,toString raw.pc.toNat,
        toString raw.gasAvailable,toString raw.activeWords.toNat,Hex.bytesToHex raw.hReturn,
        renderLogs history,renderLogs effective,String.intercalate ";" steps,
        String.intercalate ";" (charges.map fun p => String.intercalate ":" (p.map toString))])

def main (args : List String) : IO Unit := do
  let [root,schedule] := args | throw (IO.userError "expected documents directory and TSV schedule")
  let rows := (← IO.FS.readFile schedule).splitOn "\n"
  IO.println "program\tinput\tgas\toutcome\tpc\tleft\twords\toutput\trawLogs\tcommittedLogs\tstarts\tlogPoints"
  for row in rows do
    if row.isEmpty then continue
    let some t := parseTrial row | throw (IO.userError s!"bad schedule {row}")
    runTrial root t
    (← IO.getStdout).flush
