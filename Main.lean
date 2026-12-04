import Decompiler

open Decompiler

private def parseHex (text : String) : Except String ByteArray := do
  let trimmed := text.trimAscii.toString
  let clean := if trimmed.startsWith "0x" || trimmed.startsWith "0X" then
    (trimmed.drop 2).toString else trimmed
  let digits := clean.toList.filter (!·.isWhitespace)
  unless digits.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')) do
    throw "expected hexadecimal bytecode"
  unless digits.length % 2 == 0 do throw "hex bytecode must contain complete bytes"
  return EvmSemantics.Hex.hexToBytes (String.ofList digits)

private def usage := "decompile [--ssa|--stats] [--strategy dispatcher|code-duplication] (HEX | --file PATH | --stdin)"

private def options (view : String) (strategy : Structure.Strategy) :
    List String → Except String (String × Structure.Strategy × List String)
  | "--ssa" :: rest => options "ssa" strategy rest
  | "--stats" :: rest => options "stats" strategy rest
  | "--strategy" :: "dispatcher" :: rest => options view .dispatcher rest
  | "--strategy" :: "code-duplication" :: rest => options view .split rest
  | "--strategy" :: _ => .error usage
  | rest => .ok (view,strategy,rest)

def main (args : List String) : IO UInt32 := do
  let .ok (view,strategy,input) := options "structured" .dispatcher args |
    IO.eprintln usage; return 2
  let text ← match input with
    | ["--help"] | ["-h"] => IO.println usage; return 0
    | ["--stdin"] => (← IO.getStdin).readToEnd
    | ["--file", path] => IO.FS.readFile path
    | [hex] => pure hex
    | _ => IO.eprintln usage; return 2
  match parseHex text with
  | .error reason => IO.eprintln reason; return 2
  | .ok runtime =>
    let p := decompile fullTrace runtime (strategy := strategy)
    IO.println (if view == "ssa" then renderSSA p else if view == "stats" then reprStr (counts p) else render p)
    return 0
