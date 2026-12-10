import Viewer

namespace Regression

open Lean Decompiler

private def checkWeb (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- Exercise address acquisition and all browser views without a node or network in CI. -/
def viewer : IO Unit := do
  let addr := "0x" ++ String.ofList (List.replicate 40 'a')
  let hash := "0x" ++ String.ofList (List.replicate 64 'b')
  checkWeb (Viewer.address? (" " ++ addr.toUpper ++ " ") == some addr) "address normalization"
  for bad in ["","0x12",addr ++ "a",(addr.dropEnd 1).toString ++ "g"] do
    checkWeb (Viewer.address? bad).isNone "accepted an invalid address"
  let runtime ← IO.mkRef "0x00"
  let rpc : Viewer.Rpc := fun method ps => do
    match method with
    | "eth_chainId" => return "0x1"
    | "eth_getBlockByNumber" =>
      checkWeb (ps == [toJson "latest",toJson false]) "unexpected header request"
      return Json.mkObj [("number","0x10"),("hash",toJson hash)]
    | "eth_getCode" =>
      checkWeb (ps == [toJson addr, Json.mkObj [("blockHash",toJson hash),("requireCanonical",toJson true)]])
        "code read was not pinned to the displayed block"
      return toJson (← runtime.get)
    | _ => throw (IO.userError "unexpected method")
  let service ← Viewer.Service.new rpc
  let some first ← service.lookup addr | throw (IO.userError "missing STOP listing")
  checkWeb (first.getObjValD "blockNumber" == "16" && first.getObjValD "blockHash" == toJson hash)
    "response lost the block"
  let .ok elapsed := (first.getObjValD "analysisMs").getNat? | throw (IO.userError "missing server analysis time")
  checkWeb (first.getObjValD "cacheHit" == toJson false &&
    (first.getObjValD "listing").getObjValD "memoryDetail" == "adaptive") "fresh analysis cache metadata"
  let boundedStop := "// " ++ (Reading.Profile.evm64.assumptionsText.getD "") ++ "\nstop"
  checkWeb ((first.getObjValD "listing").getObjValD "structured" == toJson boundedStop) "incorrect STOP listing"
  -- This checks the actual service cache and transport boundary: identical
  -- bytecode under distinct assumptions must not reuse the other view.
  let some unrestricted ← service.lookup addr .unrestricted |
    throw (IO.userError "missing unrestricted STOP listing")
  checkWeb ((unrestricted.getObjValD "listing").getObjValD "structured" == "stop" &&
    (unrestricted.getObjValD "listing").getObjValD "readingContext" == "unrestricted")
    "reading profile leaked through the viewer cache"
  let some boundedAgain ← service.lookup addr .evm64 |
    throw (IO.userError "missing bounded STOP listing")
  checkWeb ((boundedAgain.getObjValD "listing").getObjValD "structured" == toJson boundedStop)
    "unrestricted lookup replaced the bounded cache entry"
  checkWeb (boundedAgain.getObjValD "cacheHit" == toJson true &&
    boundedAgain.getObjValD "analysisMs" == toJson elapsed) "cached result lost its original analysis duration"
  let some deep ← service.lookup addr .evm64 .contextual | throw (IO.userError "missing contextual listing")
  checkWeb (deep.getObjValD "cacheHit" == toJson false &&
    (deep.getObjValD "listing").getObjValD "memoryDetail" == "contextual") "memory analysis modes shared a cache entry"
  -- Same address can have different bytes at a later query.
  let weth ← IO.FS.readFile "Tests/Fixtures/weth9.hex"
  runtime.set ("0x" ++ weth.trimAscii.toString)
  let some current ← service.lookup addr | throw (IO.userError "missing WETH listing")
  let views := current.getObjValD "listing"
  let p := decompile fullTrace (EvmSemantics.Hex.hexToBytes weth.trimAscii.toString)
  checkWeb (current.getObjValD "runtimeBytes" == toJson (3124 : Nat) &&
    views.getObjValD "codeHash" == "0xd0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23" &&
    views.getObjValD "structured" == toJson (render p) && views.getObjValD "sourceOrder" == toJson (renderSourceOrder p) &&
    views.getObjValD "ssa" == toJson (renderSSA p)) "web output differs from the CLI renderers"
  let status := views.getObjValD "memoryAnalysis"
  checkWeb (status.getObjValD "status" == "complete" && status.getObjValD "processed" == status.getObjValD "discovered" &&
    status.getObjValD "directLoads" == toJson (26 : Nat)) "WETH memory closure or direct loads missing"
  runtime.set ("0x5f3556" ++ String.join (List.replicate 129 "5b"))
  let some stopped ← service.lookup addr | throw (IO.userError "missing residual listing")
  let partialReport := (stopped.getObjValD "listing").getObjValD "memoryAnalysis"
  checkWeb (partialReport.getObjValD "status" == "target_limit" && partialReport.getObjValD "pc" == toJson (2 : Nat) &&
    partialReport.getObjValD "targets" == toJson (129 : Nat) && partialReport.getObjValD "limit" == toJson (128 : Nat))
    "an incomplete analysis was marked complete or lost its stopping reason"
  runtime.set "0x"
  checkWeb (← service.lookup addr).isNone "a cached listing masked empty code"
  for bad in ["0x0","0xgg","00"] do
    runtime.set bad
    let result ← (Viewer.snapshot rpc addr).toBaseIO
    checkWeb (result matches .error _) "malformed RPC bytes became a contract"
  let result ← (Viewer.snapshot (fun _ _ => pure "0x38") addr).toBaseIO
  checkWeb (result matches .error _) "accepted a different chain"
end Regression
