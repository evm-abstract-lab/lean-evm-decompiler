namespace Decompiler.Reading.TextLayout

/-- Tokenize only layout boundaries. Quoted literals and line comments remain
    atomic, so wrapping cannot turn data into code or split an escape. Long
    literals are deliberately allowed to exceed the preferred line width. -/
private def tokens (input : String) : List String := Id.run do
  let mut result := []
  let mut current := ""
  let mut quoted := false
  let mut escaped := false
  let mut chars := input.toList
  while !chars.isEmpty do
    let c := chars.head!
    chars := chars.tail!
    if quoted then
      current := current.push c
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
    else if c == '"' then
      current := current.push c
      quoted := true
    else if c == '/' && chars.head? == some '/' then
      if !current.isEmpty then result := current :: result
      current := String.ofList (c :: chars)
      chars := []
    else if c.isWhitespace then
      if !current.isEmpty then result := current :: result
      current := ""
    else
      current := current.push c
      if c == ',' || ((c == '(' || c == '[') && current.length > 48) then
        result := current :: result
        current := ""
  if !current.isEmpty then result := current :: result
  return result.reverse

private def line (width : Nat) (input : String) : List String := Id.run do
  if input.length ≤ width then return [input]
  let content := input.trimAsciiStart.toString
  if content.startsWith "//" || content.startsWith "/*" ||
      content.startsWith "data [" || content.startsWith "metadata [" then return [input]
  let indent := input.length-content.length
  let leading := String.ofList (List.replicate indent ' ')
  let continuation := leading ++ "    "
  let mut result := []
  let mut current := leading
  let mut empty_ := true
  for token in tokens content do
    let space := if empty_ then "" else " "
    if !empty_ && current.length+space.length+token.length > width then
      result := current :: result
      current := continuation ++ token
    else current := current ++ space ++ token
    empty_ := false
  return (current :: result).reverse

/-- Apply layout only after argument/reference resolution, so wrapping does
    not alter the parser used to discover unresolved block parameters. -/
def render (text : String) (width : Nat := 160) : String :=
  String.intercalate "\n" ((text.splitOn "\n").flatMap (line width))

end Decompiler.Reading.TextLayout
