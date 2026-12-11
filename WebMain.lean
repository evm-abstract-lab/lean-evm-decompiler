import Viewer
import Decompiler.Formal.Artifact
import Std.Http.Server

open Lean Std Std.Http Std.Async

private def respond (status : Status) (mime body : String) : ContextAsync (Response Body.Any) :=
  (Response.new.status status |>.header! "Content-Type" mime |>.header! "Cache-Control" "no-store"
    |>.header! "X-Content-Type-Options" "nosniff" |>.fromBytes body.toUTF8)

private def problem (status : Status) (code message : String) : ContextAsync (Response Body.Any) :=
  respond status "application/json; charset=utf-8"
    (Json.mkObj [("error",Json.mkObj [("code",toJson code),("message",toJson message)])]).compress

private def handle (service : Viewer.Service) (req : Request Body.Stream) : ContextAsync (Response Body.Any) := do
  unless req.line.method == .get do
    return ← (Response.new.status .methodNotAllowed |>.header! "Allow" "GET" |>.text "Method not allowed")
  match toString req.line.uri.path with
  | "/api/artifact" =>
    let query := req.line.uri.query
    let raw := query.get "source"
    let address := (query.get "address").bind Viewer.address?
    let blockHash := (query.get "blockHash").bind Viewer.blockHash?
    unless (raw.isSome && (query.get "address").isNone && (query.get "blockHash").isNone) ||
        (raw.isNone && address.isSome && blockHash.isSome) do
      return ← problem .badRequest "invalid_artifact_input" "请提供原始字节码，或地址与区块哈希。"
    if raw.any (·.length > 98306) then return ← problem .badRequest "input_size" "字节码过长。"
    let source := raw.map Decompiler.Formal.source?
    if let some (.error message) := source then return ← problem .badRequest "invalid_source" message
    unless ← service.slots.tryAcquire do return ← problem .serviceUnavailable "busy" "反编译任务正在运行，请稍后重试。"
    try
      let work ← IO.asTask (prio := .dedicated) (do
        let bytes ← match source,address,blockHash with
          | some (.ok bytes),_,_ => pure bytes
          | _,some a,some h => do Viewer.requireMainnet service.rpc; Viewer.codeAt service.rpc a h
          | _,_,_ => throw (IO.userError "invalid source")
        let start ← IO.monoNanosNow
        let data := (Decompiler.Formal.artifact bytes).compress
        let elapsed ← Viewer.measureArtifact start data
        return "{\"analysisMs\":" ++ toString elapsed ++ ",\"artifact\":" ++ data ++ "}")
      let body ← Async.ofAsyncTask work
      respond .ok "application/json; charset=utf-8" body
    catch e =>
      IO.eprintln s!"artifact request failed: {e}"
      problem .badGateway "artifact_failed" "无法读取指定区块的字节码或生成产物。"
    finally service.slots.release
  | "/api/decompile" =>
    let context := (req.line.uri.query.get "context").getD "evm64"
    let some profile := Decompiler.Reading.Profile.parse context |
      return ← problem .badRequest "invalid_context" "阅读上下文必须为 evm64 或 unrestricted。"
    let some detail := Decompiler.Reading.MemoryDetail.parse ((req.line.uri.query.get "detail").getD "adaptive") |
      return ← problem .badRequest "invalid_detail" "内存分析模式必须为 adaptive 或 contextual。"
    let some address := (req.line.uri.query.get "address").bind Viewer.address? |
      return ← problem .badRequest "invalid_address" "请输入以 0x 开头的 40 位十六进制地址。"
    unless ← service.slots.tryAcquire do
      return ← problem .serviceUnavailable "busy" "反编译任务正在运行，请稍后重试。"
    try
      -- RPC I/O and native decompilation must not occupy the HTTP event loop.
      let worker ← IO.asTask (prio := .dedicated) (service.lookup address profile detail)
      match ← Async.ofAsyncTask worker with
      | none => problem .notFound "no_code" "该地址在所查区块没有运行时字节码。"
      | some result => respond .ok "application/json; charset=utf-8" result.compress
    catch e =>
      IO.eprintln s!"decompile request failed: {e}"
      problem .badGateway "lookup_failed" "无法完成查询，请检查主网 RPC 连接后重试。"
    finally
      service.slots.release
  | _ => problem .notFound "not_found" "找不到此页面。"

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println "decompile-web [IPv4 PORT]\nETH_RPC_URL defaults to http://127.0.0.1:8545. The default listener is 127.0.0.1:8787."
    return 0
  let values := if args.isEmpty then ["127.0.0.1","8787"] else args
  let [host,port] := values | IO.eprintln "Usage: decompile-web [IPv4 PORT]"; return 2
  let some ip := Net.IPv4Addr.ofString host | IO.eprintln "Invalid IPv4 address"; return 2
  let some n := port.toNat? | IO.eprintln "Invalid port"; return 2
  unless n ≤ 65535 do IO.eprintln "Invalid port"; return 2
  let rpc := (← IO.getEnv "ETH_RPC_URL").getD "http://127.0.0.1:8545"
  let service ← Viewer.Service.new (Viewer.httpRpc rpc)
  Async.block do
    let server ← Server.serve (.v4 ⟨ip,n.toUInt16⟩) (Server.Handler.ofFn (handle service)) {maxConnections := 64}
    IO.println s!"Lean EVM HTTP listening on {server.localAddr.get!}"
    (← IO.getStdout).flush
    server.waitShutdown
  return 0
