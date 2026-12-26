import EvmSemantics.Data.Hex

namespace Decompiler.High.RuntimeInput
open EvmSemantics

private def cliDigits (text : String) : String :=
  let trimmed := text.trimAscii.toString
  if trimmed.startsWith "0x" || trimmed.startsWith "0X" then
    (trimmed.drop 2).toString else trimmed

private def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- CLI grammar and diagnostic order. Only leading and trailing ASCII
    whitespace is removed before recognizing a prefix. Internal whitespace
    is removed afterward, never turning "0 x" into a prefix. -/
def reference (text : String) : Except String ByteArray := do
  let digits := (cliDigits text).toList.filter (!·.isWhitespace)
  unless digits.all isHexDigit do throw "expected hexadecimal bytecode"
  unless digits.length % 2 == 0 do throw "hex bytecode must contain complete bytes"
  return Hex.hexToBytes (String.ofList digits)

/-- Most inputs have no embedded whitespace. Avoid constructing,
    validating and re-encoding a list of characters on this path. -/
def parse (text : String) : Except String ByteArray := do
  let clean := cliDigits text
  if clean.all isHexDigit then
    unless clean.length % 2 == 0 do throw "hex bytecode must contain complete bytes"
    return Hex.hexToBytes clean
  else reference text

private theorem digit_not_space (c : Char) (ok : isHexDigit c = true) :
    (!c.isWhitespace) = true := by
  simp [Char.isWhitespace]
  repeat' first | constructor | (intro eq; subst c; revert ok; decide)

/-- Includes mixed case, either prefix, incomplete pairs, arbitrary
    whitespace and invalid characters, with the original error messages. -/
theorem parse_eq (text : String) : parse text = reference text := by
  unfold parse
  dsimp only
  split
  · rename_i good
    rw [String.all_bool_eq] at good
    have exactDigits : (cliDigits text).toList.filter (!·.isWhitespace) = (cliDigits text).toList :=
      List.filter_eq_self.mpr (fun c h => digit_not_space c (List.all_eq_true.mp good c h))
    simp [reference,exactDigits,good,String.length_toList]
  · rfl

end Decompiler.High.RuntimeInput
