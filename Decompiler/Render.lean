import Decompiler.Reading.Render

namespace Decompiler

open EvmSemantics

/-- Actual executable SSA templates, including the complete destination table. -/
def renderIR (program : Program) := Reading.executableText program.executable (program.memoryMode.forBody program.executable)

def renderSourceOrder (program : Program) : String :=
  if !program.layoutRecovered || !Reading.sourceLayoutApplies program then renderIR program
  else Reading.withDestinations (renderSourceRegion program.layout program.sourceSSA false
    (program.memoryMode.forBody program.executable) program.valueFlow
    (program.memoryRanges.filter (·.matchesBody program.executable))) program.code.targets

def render (program : Program) : String :=
  if !program.layoutRecovered || !Reading.sourceLayoutApplies program then renderIR program
  else
    let text := renderRegion program.layout program.sourceSSA (program.memoryMode.forBody program.executable) program.valueFlow
      (program.memoryRanges.filter (·.matchesBody program.executable))
    if !program.code.targets.accepts 0 && (text.splitOn "\n").any (fun line => line.trimAscii.toString.startsWith "receive @0(") then renderIR program
    else Reading.withDestinations text program.code.targets

structure ListingCounts where
  lines : Nat := 0
  printedGotos : Nat := 0
  checkedOrResidualJumps : Nat := 0
  rawJumpOpcodes : Nat := 0
  outerBlockBreaks : Nat := 0
  loopContinues : Nat := 0
  printedPhis : Nat := 0
  metadataRanges : Nat := 0
  deriving Repr

/-- Count emitted control syntax, excluding ABI comments and source annotations.
    Region counts describe the DSL; these counts describe the selected view. -/
def listingCounts (output : String) : ListingCounts := Id.run do
  let mut n : ListingCounts := {}
  for line in output.splitOn "\n" do
    let text := line.trimAscii.toString
    let code := (text.splitOn "/*").head!
    let code := (code.splitOn "//").head!
    let named := code.startsWith "goto L" || code.contains "=> goto L" || code.contains "{ goto L"
    let dynamic := code.contains " in destinations"
    let raw := code.startsWith "@" && (code.contains " JUMP " || code.contains " JUMPI ")
    n := ⟨n.lines+1,n.printedGotos+named.toNat,n.checkedOrResidualJumps+dynamic.toNat,n.rawJumpOpcodes+raw.toNat,
      n.outerBlockBreaks+(code.startsWith "break join_").toNat, n.loopContinues+(code.startsWith "continue loop_").toNat,
      n.printedPhis+(code.contains " = phi(").toNat,n.metadataRanges+(code.startsWith "metadata [").toNat⟩
  return n

/-- Expand every checked physical instruction and its original SSA operands. -/
def renderSSA (program : Program) : String :=
  String.intercalate "\n" (program.sourceSSA.toList.map (·.sourceText))

end Decompiler
