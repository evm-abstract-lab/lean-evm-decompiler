import Decompiler
import Lean.Data.Json

/-! Native-pipe integration tests for `.lake/build/bin/decompile batch-worker`.
Run as part of `lake test`.
-/

open Lean

namespace Regression.Corpus

private def check (message : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError message)

private def header (length : Nat) : ByteArray :=
  ⟨#[length.toUInt8,(length/256).toUInt8,(length/65536).toUInt8,(length/16777216).toUInt8]⟩

private def framed (bytes : ByteArray) : ByteArray := header bytes.size ++ bytes

private def setup := "{\"protocol\":2,\"options\":{}}".toUTF8

private def exact (input : IO.FS.Handle) (length : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  while bytes.size < length do
    let chunk ← input.read (length-bytes.size).toUSize
    check "unexpected EOF in worker response" (!chunk.isEmpty)
    bytes := bytes ++ chunk
  return bytes

private def response (input : IO.FS.Handle) : IO Json := do
  let bytes ← exact input 4
  let length := bytes[0]!.toNat + 256*bytes[1]!.toNat +
    65536*bytes[2]!.toNat + 16777216*bytes[3]!.toNat
  check "unbounded response in test" (length ≤ 65536)
  let some text := String.fromUTF8? (← exact input length) |
    throw (IO.userError "response was not valid UTF-8")
  IO.ofExcept (Json.parse text)

private def metric (reply : Json) (name : String) : IO Nat :=
  IO.ofExcept do (← reply.getObjVal? "metrics").getObjValAs? Nat name

private def checkCompleted (reply : Json) (length : Nat) : IO Unit := do
  check "wrong completion status" ((← IO.ofExcept (reply.getObjValAs? String "status")) == "completed")
  check "wrong input byte count" ((← metric reply "input_bytes") == length)
  let graph ← metric reply "admitted_graph_contracts"
  let fallback ← metric reply "whole_program_fallback_contracts"
  check "graph acceptance and whole-program fallback must be exclusive" (graph+fallback == 1)
  let fields ← IO.ofExcept do (← reply.getObjVal? "metrics").getObj?
  check "unexpected metric count" (fields.toList.length == 26)
  for (_,value) in fields.toList do
    let number ← IO.ofExcept value.getNat?
    check "metric is not a u64" (number ≤ 18446744073709551615)

private def pipes : IO.Process.StdioConfig :=
  {stdin := .piped,stdout := .piped,stderr := .piped}

private abbrev Worker := IO.Process.Child {pipes with stdin := .null}

private def launch (executable : String) (limit : Option Nat := none) : IO (IO.FS.Handle × Worker) := do
  let (cmd,args) := match limit with
    | none => (executable,#["batch-worker"])
    | some bytes => ("prlimit",#[s!"--as={bytes}","--core=0","--",executable,"batch-worker"])
  let process ← IO.Process.spawn {
    cmd, args
    stdin := .piped
    stdout := .piped
    stderr := .piped
    env := #[("LEAN_NUM_THREADS",none),("LEAN_STACK_SIZE_KB",none),("LEAN_MAIN_USE_THREAD",none)] }
  process.takeStdin

private def sendClosed (executable : String) (bytes : ByteArray) : IO Worker := do
  let (input,process) ← launch executable
  input.write bytes
  input.flush
  return process

private def finish (process : Worker) (expected : UInt32) : IO String := do
  let extra ← process.stdout.readToEnd
  let errors ← process.stderr.readToEnd
  let code ← process.wait
  check s!"worker exited {code}, expected {expected}: {errors}" (code == expected)
  check s!"unexpected output after final response: {extra}" extra.isEmpty
  return errors

private def fragmented (output : IO.FS.Handle) (bytes : ByteArray) : IO Unit := do
  for byte in bytes.data do
    output.write ⟨#[byte]⟩
    output.flush
    IO.sleep 1

private def testMultipleRequests (executable : String) : IO Unit := do
  let process ← do
    let (input,process) ← launch executable
    fragmented input (framed setup)
    check "incorrect readiness bytes" ((← exact process.stdout 8) == "EVMBAT02".toUTF8)
    -- Every response is read while stdin is still open, also checking flush.
    for (code,residual,guards) in [
        ("",0,0),
        ("34156008575f5ffd5b00",0,1),
        ("5f35565b005b5f5ffd",1,0),
        ("61",0,0),
        ("ef",0,0)] do
      let bytes := EvmSemantics.Hex.hexToBytes code
      fragmented input (framed bytes)
      let reply ← response process.stdout
      checkCompleted reply bytes.size
      check "incorrect rendered residual-contract count"
        ((← metric reply "residual_jump_contracts") == residual)
      check "incorrect recovered region guard count" ((← metric reply "region_guards") == guards)
    pure process
  check "clean EOF produced diagnostics" (← finish process 0).isEmpty

private def testStrategy (executable : String) : IO Unit := do
  let code := EvmSemantics.Hex.hexToBytes "34600c575b36600c576011565b346004575b00"
  for strategy in ["dispatcher","code-duplication"] do
    let configured := (Json.mkObj [("options",Json.mkObj [("strategy",toJson strategy)]),
      ("protocol",toJson (2 : Nat))]).compress.toUTF8
    let process ← sendClosed executable (framed configured ++ framed code)
    check "strategy setup did not become ready" ((← exact process.stdout 8) == "EVMBAT02".toUTF8)
    let reply ← response process.stdout
    checkCompleted reply code.size
    check "explicit strategy was ignored"
      ((← metric reply "region_split_cycles") == (strategy == "code-duplication").toNat)
    check "dispatcher count does not reflect strategy"
      ((← metric reply "region_dispatchers") == (strategy == "dispatcher").toNat)
    check "strategy worker produced diagnostics" (← finish process 0).isEmpty

private def testChunkBoundary (executable : String) : IO Unit := do
  let configured := setup ++ ByteArray.mk (Array.replicate (1048576-setup.size) 32)
  -- A payload just above the internal read size must remain one request. PUSH32
  -- keeps this synthetic transport fixture to about two thousand instructions.
  let code := ByteArray.mk (Array.replicate 65537 0x7f)
  let process ← sendClosed executable (framed configured ++ framed code)
  check "maximum-size setup did not become ready" ((← exact process.stdout 8) == "EVMBAT02".toUTF8)
  checkCompleted (← response process.stdout) code.size
  check "multi-chunk input produced diagnostics" (← finish process 0).isEmpty

private def rejectedSetup (executable name : String) (wire : ByteArray) (message : String) : IO Unit := do
  let process ← sendClosed executable wire
  let errors ← finish process 2
  check s!"{name}: missing diagnostic: {errors}" (errors.contains message)

private def testBrokenSetup (executable : String) : IO Unit := do
  for (name,text) in [
      ("array","[]"),
      ("missing fields","{}"),
      ("wrong protocol","{\"protocol\":1,\"options\":{}}"),
      ("string protocol","{\"protocol\":\"2\",\"options\":{}}"),
      ("fractional protocol","{\"protocol\":2.0,\"options\":{}}"),
      ("missing options","{\"protocol\":2}"),
      ("null options","{\"protocol\":2,\"options\":null}"),
      ("unknown setup field","{\"protocol\":2,\"options\":{},\"timeout\":1}"),
      ("unknown option","{\"protocol\":2,\"options\":{\"simplify\":true}}"),
      ("unknown strategy","{\"protocol\":2,\"options\":{\"strategy\":\"other\"}}"),
      ("duplicate protocol","{\"protocol\":2,\"protocol\":2,\"options\":{}}"),
      ("duplicate options","{\"protocol\":2,\"options\":{},\"options\":{}}"),
      ("duplicate strategy","{\"protocol\":2,\"options\":{\"strategy\":\"dispatcher\",\"strategy\":\"code-duplication\"}}"),
      ("trailing comma","{\"protocol\":2,\"options\":{},}"),
      ("trailing input","{\"protocol\":2,\"options\":{}} false"),
      ("large exponent","{\"protocol\":2e9999999999,\"options\":{}}"),
      ("nested option","{\"protocol\":2,\"options\":{\"strategy\":[[[[[]]]]]}}") ] do
    rejectedSetup executable name (framed text.toUTF8) "invalid or unsupported setup"
  rejectedSetup executable "missing setup" .empty "missing setup frame"
  rejectedSetup executable "partial setup header" ⟨#[1,0]⟩ "truncated frame header"
  rejectedSetup executable "partial setup payload" (header 10 ++ "{}".toUTF8) "truncated frame payload"
  rejectedSetup executable "invalid UTF-8" (framed ⟨#[0xff]⟩) "valid UTF-8"
  rejectedSetup executable "oversize setup" (header 1048577) "exceeds 1048576"

private def testBrokenRequest (executable : String) : IO Unit := do
  for (name,wire,message) in [
      ("partial header",ByteArray.mk #[1,0],"frame header"),
      ("partial payload",header 4 ++ ByteArray.mk #[0],"frame payload"),
      ("full u32 range",header 4294967295,"4294967295") ] do
    let process ← sendClosed executable (framed setup ++ wire)
    check "request test did not become ready" ((← exact process.stdout 8) == "EVMBAT02".toUTF8)
    let reply ← response process.stdout
    check s!"{name}: missing failure status"
      ((← IO.ofExcept (reply.getObjValAs? String "status")) == "failed")
    let reason ← IO.ofExcept (reply.getObjVal? "reason")
    check s!"{name}: wrong failure kind"
      ((← IO.ofExcept (reason.getObjValAs? String "kind")) == "protocol_error")
    check s!"{name}: missing failure details"
      ((← IO.ofExcept (reason.getObjValAs? String "message")).contains message)
    check s!"{name}: missing stderr diagnostic" ((← finish process 2).contains "protocol error")

private def testExistingCli (executable : String) : IO Unit := do
  for args in [#["00"],#["--ssa","00"],#["--source-order","00"],#["--reading","--stats","00"],
      #["--reading","--strategy","code-duplication","00"],#["--help"]] do
    let result ← IO.Process.output {cmd := executable,args}
    check s!"existing CLI failed: {args}" (result.exitCode == 0 && !result.stdout.isEmpty && result.stderr.isEmpty)

private def testResourceCaps (executable : String) : IO Unit := do
  -- Linux CI supplies util-linux. Other platforms still run all native protocol
  -- and panic tests; no platform-specific resource API enters production code.
  unless System.Platform.target.contains "linux" do return
  let available ← try
    let result ← IO.Process.output {cmd := "prlimit",args := #["--version"]}
    pure (result.exitCode == 0)
  catch _ => pure false
  unless available do
    IO.eprintln "Skipping worker address-space checks: prlimit is unavailable."
    return
  for mib in [256,512] do
    let processes ← do
      let workers ← (List.replicate 2 ()).mapM fun _ => launch executable (some (mib*1024*1024))
      for (input,_) in workers do input.write (framed setup); input.flush
      for (_,process) in workers do
        check "capped worker did not become ready" ((← exact process.stdout 8) == "EVMBAT02".toUTF8)
      let code := EvmSemantics.Hex.hexToBytes "34156008575f5ffd5b00"
      for (input,_) in workers do input.write (framed code); input.flush
      for (_,process) in workers do checkCompleted (← response process.stdout) code.size
      pure (workers.map (·.2))
    for process in processes do check "capped worker produced diagnostics" (← finish process 0).isEmpty

private def testPanicPolicy (directory : System.FilePath) : IO Unit := do
  let result ← IO.Process.output {
    cmd := (directory / "corpus_panic_probe").toString
    args := #["batch-worker"]
    env := #[("LEAN_ABORT_ON_PANIC",none),("LEAN_BACKTRACE",some "0")] }
  check "worker panic returned a successful default value" (result.exitCode == 1)
  check "worker panic continued into its output" result.stdout.isEmpty
  check "worker panic message was suppressed" (result.stderr.contains "corpus worker panic probe")

def run : IO Unit := do
  let app ← IO.appPath
  let directory := app.parent.getD "."
  let executable := (directory / "decompile").toString
  testMultipleRequests executable
  testStrategy executable
  testChunkBoundary executable
  testBrokenSetup executable
  testBrokenRequest executable
  testExistingCli executable
  testResourceCaps executable
  testPanicPolicy directory

end Regression.Corpus
