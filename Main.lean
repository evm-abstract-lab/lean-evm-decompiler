import Decompiler
import BatchWorker
import Decompiler.Formal.Artifact
import Decompiler.Memory.Diagnostics

open Decompiler

-- Keep the native object's content hash sensitive to the preincluded header.
private def batchWorkerStartupSource := include_str "BatchWorkerStartup.h"

private def parseHex (text : String) : Except String ByteArray := do
  let trimmed := text.trimAscii.toString
  let clean := if trimmed.startsWith "0x" || trimmed.startsWith "0X" then
    (trimmed.drop 2).toString else trimmed
  let digits := clean.toList.filter (!·.isWhitespace)
  unless digits.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')) do
    throw "expected hexadecimal bytecode"
  unless digits.length % 2 == 0 do throw "hex bytecode must contain complete bytes"
  return EvmSemantics.Hex.hexToBytes (String.ofList digits)

private def usage := "decompile [--source-order|--ssa|--ir] [--reading-context evm64|unrestricted] [--stats] [--contextual-memory] [--memory-diagnostics PATH] [--memory-contexts N] [--strategy dispatcher|code-duplication] (HEX | --file PATH | --stdin)\ndecompile --artifact (HEX | --file PATH | --stdin)\ndecompile --formal|--expression (HEX | --file PATH | --stdin)\ndecompile verify-text DOCUMENT --source HEX\ndecompile verify ARTIFACT.json [--source HEX]\ndecompile batch-worker"

private structure Options where
  view : String := "structured"
  stats : Bool := false
  memoryContexts : Option Nat := none
  memoryDiagnostics : Option String := none
  strategy : Structure.Strategy := .dispatcher
  readingProfile : Reading.Profile := .evm64
  memoryDetail : Reading.MemoryDetail := .adaptive

private def options (o : Options) : List String → Except String (Options × List String)
  | "--ir" :: rest => options {o with view := "ir"} rest
  | "--ssa" :: rest => options {o with view := "ssa"} rest
  | "--source-order" :: rest => options {o with view := "source"} rest
  | "--contextual-memory" :: rest => options {o with memoryDetail := .contextual} rest
  | "--stats" :: rest => options {o with stats := true} rest
  | "--reading-context" :: value :: rest => do
    let some profile := Reading.Profile.parse value | throw usage
    options {o with readingProfile := profile} rest
  | "--reading-context" :: [] => .error usage
  | "--memory-diagnostics" :: path :: rest => options {o with memoryDiagnostics := some path} rest
  | "--memory-diagnostics" :: [] => .error usage
  | "--memory-contexts" :: value :: rest => do
    let some limit := value.toNat? | throw usage
    options {o with memoryContexts := some limit} rest
  | "--memory-contexts" :: [] => .error usage
  | "--strategy" :: "dispatcher" :: rest => options {o with strategy := .dispatcher} rest
  | "--strategy" :: "code-duplication" :: rest => options {o with strategy := .split} rest
  | "--strategy" :: _ => .error usage
  | rest => .ok (o,rest)

def main (args : List String) : IO UInt32 := do
  if args == ["batch-worker"] then return ← BatchWorker.run
  if let "verify-text"::rest := args then
    let [path,"--source",bytes] := rest | IO.eprintln usage; return 2
    let .ok source := parseHex bytes | IO.eprintln "invalid expected bytecode"; return 2
    try
      let document ← IO.FS.readFile path
      let valid := if document.startsWith EvmLang.Pure.header then
          DecompilerBase.Formal.checkExpression source document
        else Formal.verifyText source document
      unless valid do
        IO.eprintln "rejected: document differs from the certified output or the source is unsupported"
        return 1
      IO.println "verified: complete formal text matches the supplied source"
      return 0
    catch err => IO.eprintln (toString err); return 1
  if let "verify"::rest := args then
    let (path,source) ← match rest with
      | [path] => pure (path,none)
      | [path,"--source",bytes] =>
        let .ok raw := parseHex bytes | IO.eprintln "invalid expected bytecode"; return 2
        pure (path,some raw)
      | _ => IO.eprintln usage; return 2
    try
      let parsed := Lean.Json.parse (← IO.FS.readFile path)
      match parsed >>= fun json => Formal.verifyArtifact json source with
      | .ok (ok,report) => IO.println report.compress; return (if ok then 0 else 1)
      | .error err => IO.eprintln err; return 1
    catch err => IO.eprintln (toString err); return 1
  let textOnly := args.head? == some "--formal"
  let expressionOnly := args.head? == some "--expression"
  let formal := args.head? == some "--artifact" || textOnly || expressionOnly
  let .ok (o,input) := options {} (if formal then args.drop 1 else args) | IO.eprintln usage; return 2
  let text ← match input with
    | ["--help"] | ["-h"] => IO.println usage; return 0
    | ["--stdin"] => (← IO.getStdin).readToEnd
    | ["--file", path] => IO.FS.readFile path
    | [hex] => pure hex
    | _ => IO.eprintln usage; return 2
  match parseHex text with
  | .error reason => IO.eprintln reason; return 2
  | .ok runtime =>
    if formal then
      unless input == args.drop 1 do IO.eprintln "formal output uses fixed unrestricted settings"; return 2
      if expressionOnly then
        let some document := Formal.expressionText runtime | do
          IO.eprintln "No certified expression document. Use --artifact for the complete report."
          return 1
        (← IO.getStdout).putStr document
        return 0
      if textOnly then
        match Formal.formalText runtime with
        | .ok document =>
          -- The parser consumes the complete file; adding a newline changes it.
          (← IO.getStdout).putStr document
          return 0
        | .error err =>
          IO.eprintln s!"HIR only at PC {err.pc}: {err.reason}. Use --artifact for the complete report."
          return 1
      IO.println (Formal.artifact runtime).compress
      return 0
    let physical := fun _ : Unit => decompile fullTrace runtime (strategy := o.strategy) (memoryContexts := o.memoryContexts)
    let (p,text,display) := match o.view with
      | "ir" => let p := physical (); (p,renderIR p,none)
      | "ssa" => let p := physical (); (p,renderSSA p,none)
      | _ =>
        let reading := decompileForReading runtime o.readingProfile o.strategy o.memoryContexts (detail := o.memoryDetail) (structured := o.view == "structured")
        (reading.program,(if o.view == "source" then reading.renderSourceOrder else reading.render),
          reading.display.map Prod.fst)
    if let some path := o.memoryDiagnostics then
      let some plan := display | IO.eprintln "--memory-diagnostics requires a reading view"; return 2
      IO.FS.writeFile path ((MemoryPresentation.Diagnostics.report plan runtime.size
        (if o.readingProfile == .evm64 then "evm64" else "unrestricted")).pretty ++ "\n")
    if o.stats then
      IO.println (reprStr (counts p))
      IO.println (reprStr (listingCounts text))
      IO.println (reprStr (memoryCounts p))
      if let some report := p.memoryReport then IO.println (reprStr report)
      if let some report := p.memoryRangeReport then
        IO.println s!"Reading memory ranges: {reprStr report}"
      if let some display := display then
        if let some report := display.cooperation then
          IO.println s!"Reading cooperation: {reprStr report}"
        IO.println s!"Reading memory presentation (physical sites): complete={display.complete}, loop-tail loads={display.buffers.loads.size}, loop captures={display.buffers.captures.size}, hidden memory writes={display.hiddenStores.size}"
        IO.println s!"Generic byte content (physical sites): complete={display.content.complete}, consumers={display.content.consumers.size}, loads={display.content.loads.size}, captures={display.content.captures.size}, loops={display.content.loops.size}"
    else IO.println text
    return 0
