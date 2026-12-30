import Decompiler
import BatchWorker
import Decompiler.High.Artifact
import Decompiler.Memory.Diagnostics

open Decompiler

-- Keep the native object's content hash sensitive to the preincluded header.
private def batchWorkerStartupSource := include_str "BatchWorkerStartup.h"

private def usage := "decompile [--formal|--artifact] [--reading-context evm64|unrestricted] (HEX | --file PATH | --stdin)\ndecompile (--reading|--source-order|--ssa|--ir) [--reading-context evm64|unrestricted] [--stats] [--contextual-memory] [--memory-diagnostics PATH] [--memory-contexts N] [--strategy dispatcher|code-duplication] (HEX | --file PATH | --stdin)\ndecompile verify-text DOCUMENT --source HEX\ndecompile verify-exact ARTIFACT.json --source HEX [--reading-context evm64|unrestricted]\ndecompile verify ARTIFACT.json [--source HEX]\ndecompile batch-lang [--jobs N] [--reading-context evm64|unrestricted]\ndecompile batch-worker"

private structure Options where
  view : String := "high"
  stats : Bool := false
  memoryContexts : Option Nat := none
  memoryDiagnostics : Option String := none
  strategy : Structure.Strategy := .dispatcher
  readingProfile : Reading.Profile := .evm64
  memoryDetail : Reading.MemoryDetail := .adaptive

private def options (o : Options) : List String → Except String (Options × List String)
  | "--reading" :: rest => options {o with view := "structured"} rest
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

private def streamOptions (profile : Option Reading.Profile) (jobs : Option Nat) :
    List String → Option (Reading.Profile × Nat)
  | [] => some (profile.getD .evm64, jobs.getD 1)
  | "--reading-context" :: name :: more => do
    guard profile.isNone
    streamOptions (some (← Reading.Profile.parse name)) jobs more
  | "--jobs" :: amount :: more => do
    let n ← amount.toNat?
    guard (jobs.isNone && n > 0)
    streamOptions profile (some n) more
  | _ => none

/-- One physical line is one runtime, including the empty runtime.
    Only writes depend on the previous write. A slow first input applies
    backpressure after at most jobs outstanding lines, while even a lone
    ready record can be flushed before getLine sees another request. -/
private def languageStream (profile : Reading.Profile) (jobs : Nat) : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let write := fun line : String => do
    output.putStrLn line
    output.flush
  let mut index := 0
  let mut last : Task (Except IO.Error Unit) := Task.pure (.ok ())
  let mut pending : Std.Queue (Task (Except IO.Error Unit)) := ∅
  repeat
    if jobs > 1 && index ≥ jobs then
      let some (oldest, rest) := pending.dequeue? | throw (IO.userError "empty batch queue")
      if let .error err ← IO.wait oldest then throw err
      pending := rest
    let line ← input.getLine
    if line.isEmpty then break
    if jobs == 1 then
      write (High.streamLine profile index line)
    else
      let record := High.streamJob profile index line
      last ← IO.bindTask last fun previous => do
        if let .error err := previous then throw err
        IO.mapTask write record
      pending := pending.enqueue last
    index := index+1
  if let .error err ← IO.wait last then throw err
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["batch-worker"] then return ← BatchWorker.run
  if let "batch-lang"::rest := args then
    let some (profile, jobs) := streamOptions none none rest | IO.eprintln usage; return 2
    return ← languageStream profile jobs
  if let "verify-text"::rest := args then
    let [path,"--source",bytes] := rest | IO.eprintln usage; return 2
    let .ok source := High.RuntimeInput.parse bytes | IO.eprintln "invalid expected bytecode"; return 2
    try
      let document ← IO.FS.readFile path
      let valid := High.verifyText source document
      unless valid do
        IO.eprintln "rejected: document differs from the certified output or the source is unsupported"
        return 1
      IO.println "verified: complete formal text matches the supplied source"
      return 0
    catch err => IO.eprintln (toString err); return 1
  if let "verify-exact"::rest := args then
    let path::"--source"::bytes::flags := rest | IO.eprintln usage; return 2
    let profile? := match flags with
      | [] => some Reading.Profile.evm64
      | ["--reading-context", name] => Reading.Profile.parse name
      | _ => none
    let some profile := profile? | IO.eprintln usage; return 2
    let .ok source := High.RuntimeInput.parse bytes | IO.eprintln "invalid expected bytecode"; return 2
    try
      let file ← IO.FS.readBinFile path
      let some status := High.verifyArtifactBytes profile source file | do
        IO.eprintln "rejected: bytes differ from the exact --artifact output"
        return 1
      IO.println s!"verified: exact artifact ({profile.name}, {status})"
      return 0
    catch err => IO.eprintln (toString err); return 1
  if let "verify"::rest := args then
    let (path,source) ← match rest with
      | [path] => pure (path,none)
      | [path,"--source",bytes] =>
        let .ok raw := High.RuntimeInput.parse bytes | IO.eprintln "invalid expected bytecode"; return 2
        pure (path,some raw)
      | _ => IO.eprintln usage; return 2
    try
      let parsed := Lean.Json.parse (← IO.FS.readFile path)
      match parsed >>= fun json => High.verifyArtifact json source with
      | .ok (ok,report) => IO.println report.compress; return (if ok then 0 else 1)
      | .error err => IO.eprintln err; return 1
    catch err => IO.eprintln (toString err); return 1
  let full := args.head? == some "--formal"
  let artifact := args.head? == some "--artifact"
  let rest := if full || artifact then args.drop 1 else args
  let .ok (o,input) := options {} rest | IO.eprintln usage; return 2
  -- The entry policy is available on both producers. Other analysis
  -- settings have meaning only for explicit HIR projections.
  let onlyContext := rest == input || rest == ["--reading-context",o.readingProfile.name] ++ input
  if (full || artifact || o.view == "high") && !onlyContext then
    IO.eprintln usage
    return 2
  let text ← match input with
    | ["--help"] | ["-h"] => IO.println usage; return 0
    | ["--stdin"] => (← IO.getStdin).readToEnd
    | ["--file", path] => IO.FS.readFile path
    | [hex] => pure hex
    | _ => IO.eprintln usage; return 2
  match High.RuntimeInput.parse text with
  | .error reason => IO.eprintln reason; return 2
  | .ok runtime =>
    if artifact then
      (← IO.getStdout).write (High.artifactBytes o.readingProfile runtime)
      return 0
    if o.view == "high" then
      match High.commandWith o.readingProfile full runtime with
      | .ok document =>
        -- Canonical files are consumed as a whole, including any final LF.
        if full then (← IO.getStdout).putStr document else IO.println document
        return 0
      | .error err =>
        let pos := err.pc.map (fun pc => s!" at PC {pc}") |>.getD ""
        IO.eprintln s!"HIR only{pos}: {err.reason}. Use --artifact for the complete report."
        return 1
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
