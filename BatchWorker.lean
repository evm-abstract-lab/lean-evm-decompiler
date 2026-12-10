import Decompiler
import Lean.Data.Json

/-!
Native corpus-worker protocol. Corpus identity, deduplication, timeouts and hard
resource limits belong to the caller. A completed reply reports execution of
the normal decompiler and renderer, not a per-input semantic equivalence check.
-/

namespace BatchWorker

open Decompiler Lean

private structure Options where
  strategy : Structure.Strategy := .dispatcher

private def setupLimit : Nat := 1048576
private def readChunk : Nat := 65536

/- Parse just the supported setup schema, rather than accepting and ignoring
arbitrary options. This also rejects duplicate fields, unbounded JSON nesting
and numerical exponents before the general JSON parser could allocate them. -/
open Std.Internal.Parsec Std.Internal.Parsec.String in
private def jsonString : Parser String := do
  skipChar '"'
  let value ← Json.Parser.str
  ws
  return value

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def key : Parser String := do
  let name ← jsonString
  skipChar ':'
  ws
  return name

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def setupOptions : Parser Options := do
  skipChar '{'
  ws
  if (← peek!) == '}' then
    skip
    ws
    return {}
  let name ← key
  unless name == "strategy" do fail "unsupported option: only strategy is supported"
  let strategy ← jsonString
  let strategy ← match strategy with
    | "dispatcher" => pure Structure.Strategy.dispatcher
    | "code-duplication" => pure Structure.Strategy.split
    | _ => fail "strategy must be dispatcher or code-duplication"
  -- The only supported option is strategy, so a second field is never valid.
  skipChar '}'
  ws
  return ⟨strategy⟩

open Std.Internal.Parsec Std.Internal.Parsec.String in
private partial def setupFields (protocol : Bool) (options : Option Options) : Parser Options := do
  if (← peek!) == '}' then
    skip
    ws
    unless protocol do fail "missing protocol: expected integer 2"
    let some options := options | fail "missing options object"
    return options
  let name ← key
  let (protocol, options) ← match name with
    | "protocol" => do
      if protocol then fail "duplicate protocol field"
      skipChar '2'
      ws
      pure (true, options)
    | "options" => do
      if options.isSome then fail "duplicate options field"
      let options ← setupOptions
      pure (protocol, some options)
    | _ => fail "unsupported setup field: expected protocol or options"
  if (← peek!) == '}' then
    setupFields protocol options
  else
    skipChar ','
    ws
    -- Unlike an empty object, a trailing comma is not valid JSON.
    if (← peek!) == '}' then fail "unexpected trailing comma"
    setupFields protocol options

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def parseSetup (bytes : ByteArray) : Except String Options := do
  let some text := String.fromUTF8? bytes | throw "setup is not valid UTF-8"
  Parser.run (do
    ws
    skipChar '{'
    ws
    let options ← setupFields false none
    eof
    return options) text

private def readExact (input : IO.FS.Stream) (length : Nat) (stage : String) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  while bytes.size < length do
    -- Never reserve or request an allocation based on an untrusted u32 length.
    let chunk ← input.read (min readChunk (length-bytes.size)).toUSize
    if chunk.isEmpty then
      throw (IO.userError s!"truncated {stage}: expected {length} bytes, received {bytes.size}")
    bytes := bytes ++ chunk
  return bytes

private def readFrame (input : IO.FS.Stream) (limit : Option Nat := none) : IO (Option ByteArray) := do
  let first ← input.read 1
  if first.isEmpty then return none
  let header := first ++ (← readExact input 3 "frame header")
  let length := header[0]!.toNat + 256*header[1]!.toNat +
    65536*header[2]!.toNat + 16777216*header[3]!.toNat
  if let some limit := limit then
    if length > limit then throw (IO.userError s!"setup length {length} exceeds {limit} bytes")
  return some (← readExact input length "frame payload")

private def writeFrame (output : IO.FS.Stream) (value : Json) : IO Unit := do
  let bytes := value.compress.toUTF8
  let length := bytes.size
  unless length ≤ 4294967295 do throw (IO.userError "reply exceeds u32 framing limit")
  output.write (ByteArray.mk #[length.toUInt8, (length/256).toUInt8,
    (length/65536).toUInt8, (length/16777216).toUInt8])
  output.write bytes
  output.flush

private def failed (kind message : String) : Json :=
  Json.mkObj [("status",toJson "failed"),
    ("reason",Json.mkObj [("kind",toJson kind),("message",toJson message)])]

private def measurements (code : ByteArray) (options : Options) : Except String Json := do
  let program := decompile fullTrace code (strategy := options.strategy)
  -- Force the human-facing renderer too; successful graph recovery alone does
  -- not establish that its listing can be emitted.
  -- This process has zero Lean task workers. Its evm64 reading profile always
  -- takes the sequential cooperative solver (analyze_evm64_uses_sequential).
  let listing := render program (profile := .evm64)
  let region := counts program
  let text := listingCounts listing
  let residual := text.checkedOrResidualJumps != 0 || text.rawJumpOpcodes != 0
  let values : List (String × Nat) := [
    ("input_bytes",code.size),
    ("admitted_graph_contracts",region.admittedGraph.toNat),
    ("whole_program_fallback_contracts",(!region.admittedGraph).toNat),
    ("region_single",region.single),
    ("region_diamond",region.diamond),
    ("region_pre_loop",region.preLoop),
    ("region_post_loop",region.postLoop),
    ("region_guards",region.guards),
    ("region_conditional_gotos",region.conditionalGotos),
    ("region_indirect",region.indirect),
    ("region_switches",region.switches),
    ("region_switch_arms",region.switchArms),
    ("region_split_cycles",region.splitCycles),
    ("region_dispatchers",region.dispatchers),
    ("region_copies",region.copies),
    ("region_checked_producers",region.checkedProducers),
    ("region_payload_sites",region.payloadSites),
    ("listing_lines",text.lines),
    ("listing_printed_gotos",text.printedGotos),
    ("listing_checked_or_residual_jumps",text.checkedOrResidualJumps),
    ("listing_raw_jump_opcodes",text.rawJumpOpcodes),
    ("listing_outer_block_breaks",text.outerBlockBreaks),
    ("listing_loop_continues",text.loopContinues),
    ("listing_printed_phis",text.printedPhis),
    ("listing_metadata_ranges",text.metadataRanges),
    ("residual_jump_contracts",residual.toNat)]
  unless values.all (fun (_,value) => value ≤ 18446744073709551615) do
    throw "metric exceeds u64 range"
  return Json.mkObj [("status",toJson "completed"),
    ("metrics",Json.mkObj (values.map fun (name,value) => (name,toJson value)))]

private def serve (input output : IO.FS.Stream) (options : Options) : IO UInt32 := do
  output.write "EVMBAT02".toUTF8
  output.flush
  repeat
    let frame ← try
      readFrame input
    catch error =>
      IO.eprintln s!"batch worker protocol error: {error}"
      writeFrame output (failed "protocol_error" error.toString)
      return 2
    let some code := frame | return 0
    let reply ← try
      pure <| match measurements code options with
        | .ok metrics => metrics
        | .error error => failed "metric_overflow" error
    catch error => pure (failed "decompile_error" error.toString)
    writeFrame output reply
  return 0

/-- The setup must succeed before the raw eight-byte readiness marker is sent.
Only EOF at the start of a subsequent request header is a clean shutdown. -/
def run : IO UInt32 := do
  try
    let input ← IO.getStdin
    let output ← IO.getStdout
    let options ← try
      let some setup ← readFrame input (some setupLimit) |
        throw (IO.userError "missing setup frame")
      let options ← match parseSetup setup with
        | .ok options => pure options
        | .error error => throw (IO.userError s!"invalid or unsupported setup: {error}")
      pure options
    catch error =>
      IO.eprintln s!"batch worker setup failed: {error}"
      return 2
    serve input output options
  catch error =>
    IO.eprintln s!"batch worker I/O failed: {error}"
    return 2

end BatchWorker
