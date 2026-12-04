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

private def usage := "decompile HEX | decompile --file PATH | decompile --stdin"

def main (args : List String) : IO UInt32 := do
  let text ← match args with
    | ["--help"] | ["-h"] => IO.println usage; return 0
    | ["--stdin"] => (← IO.getStdin).readToEnd
    | ["--file", path] => IO.FS.readFile path
    | [hex] => pure hex
    | _ => IO.eprintln usage; return 2
  match parseHex text with
  | .error reason => IO.eprintln reason; return 2
  | .ok runtime => IO.println (render (decompile fullTrace runtime)); return 0
