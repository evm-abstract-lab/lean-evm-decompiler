import Decompiler
import Lean.Data.Json
import Std.Sync.Mutex

namespace Viewer

open Lean EvmSemantics Decompiler

private def hexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def hexDigits? (s : String) : Option String := do
  guard (s.startsWith "0x" || s.startsWith "0X")
  let digits := (s.drop 2).toString
  guard (digits.toList.all hexChar)
  return digits

def address? (s : String) : Option String := do
  let digits ← hexDigits? s.trimAscii.toString
  guard (digits.length == 40)
  return "0x" ++ digits.toLower

abbrev Rpc := String → List Json → IO Json

def httpRpc (url : String) : Rpc := fun method params => do
  let request := Json.mkObj [("jsonrpc","2.0"),("id",1),("method",toJson method),("params",toJson params)]
  let reply ← IO.Process.output {cmd := "curl", args := #["-q","--silent","--show-error","--fail",
    "--proto","=http,https","--connect-timeout","3","--max-time","12",
    "--header","Content-Type: application/json","--data-binary",request.compress,"--url",url]}
  unless reply.exitCode == 0 do throw (IO.userError s!"RPC transport returned {reply.exitCode}")
  let .ok envelope := Json.parse reply.stdout | throw (IO.userError "RPC returned invalid JSON")
  unless envelope.getObjValD "id" == toJson (1 : Nat) && envelope.getObjValD "jsonrpc" == "2.0" do
    throw (IO.userError "unexpected RPC envelope")
  if let .ok err := envelope.getObjVal? "error" then
    throw (IO.userError s!"{method} RPC error {err.getObjValD "code"}")
  let .ok result := envelope.getObjVal? "result" | throw (IO.userError "missing RPC result")
  return result

structure Snapshot where
  blockNumber : Nat
  blockHash : String
  runtime : ByteArray

def requireMainnet (rpc : Rpc) : IO Unit := do
  let chain ← rpc "eth_chainId" []
  unless chain == "0x1" do throw (IO.userError "RPC is not Ethereum mainnet")

def blockHash? (s : String) : Option String := do
  let digits ← hexDigits? s
  guard (digits.length == 64)
  return "0x" ++ digits.toLower

def codeAt (rpc : Rpc) (address hash : String) : IO ByteArray := do
  let pinned := Json.mkObj [("blockHash",toJson hash),("requireCanonical",toJson true)]
  let raw ← rpc "eth_getCode" [toJson address,pinned]
  let some code := raw.getStr?.toOption.bind hexDigits? | throw (IO.userError "invalid runtime bytes")
  unless code.length % 2 == 0 do throw (IO.userError "odd-length runtime bytes")
  return Hex.hexToBytes code

/-- Force completion of the JSON export before sampling the clock. -/
@[noinline] def measureArtifact (start : Nat) (body : String) : IO Nat := do
  if body.isEmpty then throw (IO.userError "empty artifact")
  return ((← IO.monoNanosNow)-start)/1000000

/-- Pin the code read to the canonical header we display, including across a chain reorg. -/
def snapshot (rpc : Rpc) (address : String) : IO Snapshot := do
  requireMainnet rpc
  let block ← rpc "eth_getBlockByNumber" ["latest",toJson false]
  let some number := ((block.getObjValD "number").getStr?.toOption).bind hexDigits? |
    throw (IO.userError "invalid block number")
  unless 0 < number.length && number.length ≤ 64 do throw (IO.userError "invalid block number")
  let .ok hash := (block.getObjValD "hash").getStr? | throw (IO.userError "missing block hash")
  unless (hexDigits? hash).any (·.length == 64) do throw (IO.userError "invalid block hash")
  let runtime ← codeAt rpc address hash
  return ⟨Hex.hexToNat number,hash,runtime⟩

/-- Report the outcome of the pass that produced the displayed program. -/
def memoryAnalysis (program : Program) : Json := Id.run do
  let some r := program.memoryReport | return Json.mkObj [("status","not_run")]
  let (status,detail) : String × List (String × Json) := match r.status with
    | .complete => ("complete",[])
    | .contextLimit pc => ("context_limit",[("pc",toJson pc)])
    | .stackLimit pc n limit => ("stack_limit",[("pc",toJson pc),("height",toJson n),("limit",toJson limit)])
    | .targetLimit pc n limit => ("target_limit",[("pc",toJson pc),("targets",toJson n),("limit",toJson limit)])
    | .argumentLimit remaining => ("argument_limit",[("remainingArguments",toJson remaining)])
    | .templateMismatch pc => ("template_mismatch",[("pc",toJson pc)])
    | .certificateRejected => ("certificate_rejected",[])
  let counts := memoryCounts program
  return Json.mkObj ([("status",toJson status),("processed",toJson r.processed),("discovered",toJson r.discovered),
    ("sites",toJson r.sites),("budget",toJson r.budget),("instructionVisits",toJson r.visits),
    ("summaryHits",toJson r.summaryHits),("loads",toJson counts.loads),
    ("directLoads",toJson counts.directLoadSites),("directByteSites",toJson counts.directByteSites)] ++ detail)

structure Listing where
  structured : String
  sourceOrder : String
  ssa : String
  codeHash : String
  memoryAnalysis : Json
  readingContext : String
  memoryDetail : String
  deriving ToJson

/-- SSA, code identity and the materialized analysis counters share the same
    program. They can be produced while the two reading views are rendering. -/
private def physicalListing (p : Program) : String × String × Json :=
  ⟨renderSSA p,"0x" ++ Hex.bytesToHex (Crypto.Keccak.hash p.source),memoryAnalysis p⟩

@[noinline] private def finishListing (sourceOrder : Task String) (physical : Task (String × String × Json))
    (reading : Reading.Prepared) : Listing :=
  let structured := reading.render
  let (ssa,digest,analysis) := physical.get
  ⟨structured,sourceOrder.get,ssa,digest,analysis,reading.profile.name,reading.detail.name⟩

private def listing (runtime : ByteArray) (profile : Reading.Profile) (detail : Reading.MemoryDetail) : Listing :=
  let reading := decompileForReading runtime profile (detail := detail)
  finishListing (Task.spawn fun _ => reading.renderSourceOrder)
    (Task.spawn fun _ => physicalListing reading.program) reading

/-- Scheduling the independent products preserves all three complete views
    and the report for the very same decompiled program. -/
private theorem listing_fields (runtime : ByteArray) (profile : Reading.Profile) (detail : Reading.MemoryDetail) :
    let r := decompileForReading runtime profile (detail := detail)
    listing runtime profile detail = ⟨r.render,r.renderSourceOrder,renderSSA r.program,
      "0x" ++ Hex.bytesToHex (Crypto.Keccak.hash r.program.source),memoryAnalysis r.program,
      profile.name,detail.name⟩ := by
  rfl

private structure Measured where
  output : Listing
  bytes : Nat
  analysisMs : Nat

/-- Accept all three materialized strings and their size before reading the
    monotonic clock. RPC acquisition, waiting for a slot, JSON encoding and
    the browser's syntax highlighting are outside the measurement. -/
@[noinline] private def finishMeasurement (start : Nat) (output : Listing) (bytes : Nat) : IO Measured := do
  let stop ← IO.monoNanosNow
  return ⟨output,bytes,(stop-start)/1000000⟩

private structure Entry where
  code : ByteArray
  profile : Reading.Profile
  detail : Reading.MemoryDetail
  measured : Measured

structure Service where
  rpc : Rpc
  private cache : Std.Mutex (List Entry)
  slots : Std.Semaphore

def Service.new (rpc : Rpc) : IO Service := do
  return ⟨rpc,← Std.Mutex.new [],← Std.Semaphore.new 2⟩

private def Service.readListing (service : Service) (code : ByteArray)
    (profile : Reading.Profile) (detail : Reading.MemoryDetail) : IO (Measured × Bool) := do
  let same := fun (entry : Entry) => entry.code == code && entry.profile == profile && entry.detail == detail
  let hit ← service.cache.atomically do return (← get).find? same
  if let some e := hit then return (e.measured,true)
  let start ← IO.monoNanosNow
  let output := listing code profile detail
  let size := code.size + output.structured.utf8ByteSize + output.sourceOrder.utf8ByteSize + output.ssa.utf8ByteSize
  let measured ← finishMeasurement start output size
  let budget := 32*1024*1024
  if size ≤ budget then
    service.cache.atomically do
      let mut kept := [Entry.mk code profile detail measured]
      let mut used := size
      for e in (← get).take 15 do
        if same e then continue
        if used+e.measured.bytes > budget then break
        used := used+e.measured.bytes
        kept := e :: kept
      set kept.reverse
  return (measured,false)

/-- All three views in a response share one physical image and one DSL program. -/
def Service.lookup (service : Service) (address : String)
    (profile : Reading.Profile := .evm64) (detail : Reading.MemoryDetail := .adaptive) : IO (Option Json) := do
  let s ← snapshot service.rpc address
  if s.runtime.isEmpty then return none
  let (result,hit) ← service.readListing s.runtime profile detail
  return some (Json.mkObj [("address",toJson address),("blockNumber",toJson (toString s.blockNumber)),
    ("blockHash",toJson s.blockHash),("runtimeBytes",toJson s.runtime.size),("model","Osaka"),
    ("analysisMs",toJson result.analysisMs),("cacheHit",toJson hit),("listing",toJson result.output)])

end Viewer
