import Decompiler.Reading.Render
import Decompiler.Reading.TextLayout
import Decompiler.Reading.Cooperative

namespace Decompiler

open EvmSemantics

/-- Actual executable SSA templates, including the complete destination table. -/
def renderIR (program : Program) := Reading.executableText program.executable (program.memoryMode.forBody program.executable)

private def readingDisplay (program : Program) (profile : Reading.Profile) : Option (MemoryPresentation.Plan × IR.DefUse) :=
  if !program.layoutRecovered || !Reading.sourceLayoutApplies program then none
  else
    let source : ByteArray := ⟨(program.sourceSSA.toList.flatMap (·.instruction.encode)).toArray⟩
    let mode := program.memoryMode.forBody program.executable
    let ranges := program.memoryRanges.filter (·.matchesBody program.executable)
    let buffers := MemoryBuffer.analyze program.layout source program.sourceSSA ranges
    let analysis := Reading.Cooperative.analyze {tree := program.layout,source,lines := program.sourceSSA,ranges,profile}
    let display := MemoryPresentation.build source program.sourceSSA mode ranges buffers analysis.content
    let display := {display with
      layoutInputs := analysis.layouts.inputs
      layouts := analysis.layouts.plans
      cooperation := some analysis.report}
    let display := display.materializeLayoutStores source program.sourceSSA
    some (display,display.flow source program.sourceSSA mode program.valueFlow)

/-- A preparation belongs to one exact implementation program. Both reading
    orders reuse its memory representation and display-only def-use plan.
    The equality prevents changing the stored program while retaining a stale
    cache; it has no runtime cost. This is not another executable IR. -/
structure Reading.Prepared where
  program : Program
  profile : Reading.Profile
  display : Option (MemoryPresentation.Plan × IR.DefUse)
  checked : display = readingDisplay program profile

/-- Run reading-only range discovery when a reading view is requested.
    `decompile`, physical SSA/IR views and execution do not pay for this pass.
    A successful source-bound plan may be reused; a failed report alone is
    not a cache key for another body. Keep this value to emit several views
    without repeating either analysis or display preparation. -/
def prepareReading (program : Program) (rangeBudget : Nat := 200000)
    (profile : Reading.Profile := .evm64) : Reading.Prepared :=
  let applicable := program.layoutRecovered && Reading.sourceLayoutApplies program
  let existing := program.memoryRanges.filter (·.matchesBody program.executable)
  let (ranges,report) :=
    if applicable then
      match existing with
      | some plan => (some plan,program.memoryRangeReport)
      | none =>
        let (plan,report) := MemoryRangeFlow.analyze program.executable rangeBudget
        (plan,some report)
    else (none,none)
  let program := {program with memoryRanges := ranges,memoryRangeReport := report}
  ⟨program,profile,readingDisplay program profile,rfl⟩

@[simp] theorem prepareReading_hir (program : Program) (rangeBudget : Nat)
    (profile : Reading.Profile := .evm64) :
    (prepareReading program rangeBudget profile).program.toHIR = program.toHIR := rfl

/-- The declared assumption is view metadata, not an executable guard. It is
    attached after dependency collection and is never interpreted as a read. -/
private def Reading.Prepared.annotate (prepared : Reading.Prepared) (text : String) : String :=
  match prepared.profile.assumptionsText with
  | none => text
  | some assumptions => "// " ++ assumptions ++ "\n" ++ text

def Reading.Prepared.renderSourceOrder (prepared : Reading.Prepared) : String :=
  let program := prepared.program
  if prepared.display.isNone then Reading.TextLayout.render (renderIR program)
  else prepared.annotate <| Reading.TextLayout.render <|
    Reading.withDestinations (renderSourceRegion program.layout program.sourceSSA false
      (program.memoryMode.forBody program.executable) program.valueFlow
      (program.memoryRanges.filter (·.matchesBody program.executable)) prepared.display prepared.profile) program.code.targets

def Reading.Prepared.render (prepared : Reading.Prepared) : String :=
  let program := prepared.program
  if prepared.display.isNone then Reading.TextLayout.render (renderIR program)
  else
    let text := renderRegion program.layout program.sourceSSA (program.memoryMode.forBody program.executable) program.valueFlow
      (program.memoryRanges.filter (·.matchesBody program.executable)) prepared.display prepared.profile
    if !program.code.targets.accepts 0 && (text.splitOn "\n").any (fun line => line.trimAscii.toString.startsWith "receive @0(") then
      Reading.TextLayout.render (renderIR program)
    else prepared.annotate <| Reading.TextLayout.render <| Reading.withDestinations text program.code.targets

/-- A rejected source layout keeps the physical listing's unrestricted
    interpretation. Reading-context metadata belongs only to reading output. -/
theorem Reading.Prepared.render_without_display (prepared : Reading.Prepared)
    (absent : prepared.display = none) :
    prepared.render = Reading.TextLayout.render (renderIR prepared.program) := by
  simp [Reading.Prepared.render,absent]

theorem Reading.Prepared.source_without_display (prepared : Reading.Prepared)
    (absent : prepared.display = none) :
    prepared.renderSourceOrder = Reading.TextLayout.render (renderIR prepared.program) := by
  simp [Reading.Prepared.renderSourceOrder,absent]

def renderSourceOrder (program : Program) (profile : Reading.Profile := .evm64) : String :=
  (prepareReading program (profile := profile)).renderSourceOrder

def render (program : Program) (profile : Reading.Profile := .evm64) : String :=
  (prepareReading program (profile := profile)).render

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
