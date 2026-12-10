import Decompiler.Contract
import Decompiler.Reading.Render
import Decompiler.Reading.TextLayout
import Decompiler.Reading.Cooperative

namespace Decompiler

open EvmSemantics

/-- Actual executable SSA templates, including the complete destination table. -/
def renderIR (program : Program) := Reading.executableText program.executable (program.memoryMode.forBody program.executable)

inductive Reading.MemoryDetail where
  | adaptive | contextual
  deriving DecidableEq, Repr, Inhabited

def Reading.MemoryDetail.name : Reading.MemoryDetail → String
  | .adaptive => "adaptive"
  | .contextual => "contextual"

def Reading.MemoryDetail.parse : String → Option Reading.MemoryDetail
  | "adaptive" => some .adaptive
  | "contextual" => some .contextual
  | _ => none

private def readingDisplay (program : Program) (profile : Reading.Profile) (detail : Reading.MemoryDetail) : Option (MemoryPresentation.Plan × IR.DefUse) :=
  if !program.layoutRecovered || !Reading.sourceLayoutApplies program then none
  else
    let source : ByteArray := ⟨(program.sourceSSA.toList.flatMap (·.instruction.encode)).toArray⟩
    let mode := program.memoryMode.forBody program.executable
    let ranges := program.memoryRanges.filter (·.matchesBody program.executable)
    let contextual := detail == .contextual || ranges.all (fun p => p.states.size ≤ 4096)
    let control := MemoryPresentation.prepareDemandGraph ranges (!contextual)
    let buffers := MemoryBuffer.analyze program.layout source program.sourceSSA ranges
    let input : Reading.Cooperative.Input := {tree := program.layout,source,lines := program.sourceSSA,ranges,profile}
    let analysis := if contextual then
      Reading.Cooperative.analyze input
    else Reading.Cooperative.analyzePhysical input
    let display := MemoryPresentation.build source program.sourceSSA mode ranges buffers analysis.content (prepared := some control)
    -- A new literal publication supersedes the older layout at this same
    -- source site. Leaving the old tree in the finalizer can revive capture
    -- dependencies which the actual constant value no longer has.
    let keep := fun pc => !display.packedHashes.replacesValue pc && !display.forwarding.values.contains pc && !display.returnWords.contains pc &&
      !(display.wordFrames.roles[pc]?).any (fun (_,role) => role == .reload) && (contextual || (!display.constantWindows.contains pc &&
      !(display.content.scalarAliases[pc]?.any (fun e => e matches .lit _))))
    let display := {display with
      layoutInputs := analysis.layouts.inputs.filter (fun pc _ => keep pc)
      layouts := analysis.layouts.plans.filter (fun pc _ => keep pc)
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
  detail : Reading.MemoryDetail
  structureJob : Option (Reading.StructureJob program.layout program.sourceSSA)
  display : Option (MemoryPresentation.Plan × IR.DefUse)
  checked : display = readingDisplay program profile detail

/-- Run reading-only range discovery when a reading view is requested.
    `decompile`, physical SSA/IR views and execution do not pay for this pass.
    A successful source-bound plan may be reused; a failed report alone is
    not a cache key for another body. Keep this value to emit several views
    without repeating either analysis or display preparation. -/
private def prepareReadingWith (program : Program) (profile : Reading.Profile) (detail : Reading.MemoryDetail) (structured : Bool)
    (fresh : Unit → Option MemoryRangeFlow.Plan × MemoryRangeFlow.Report) : Reading.Prepared :=
  let job := if structured && program.layoutRecovered then some (Reading.prepareStructure program.layout program.sourceSSA) else none
  let applicable := program.layoutRecovered && Reading.sourceLayoutApplies program
  let existing := program.memoryRanges.filter (·.matchesBody program.executable)
  let (ranges,report) :=
    if applicable then
      match existing with
      | some plan => (some plan,program.memoryRangeReport)
      | none =>
        let (plan,report) := fresh ()
        (plan,some report)
    else (none,none)
  let program := {program with memoryRanges := ranges,memoryRangeReport := report}
  ⟨program,profile,detail,job,readingDisplay program profile detail,rfl⟩

def prepareReading (program : Program) (rangeBudget : Nat := 200000)
    (profile : Reading.Profile := .evm64) (detail : Reading.MemoryDetail := .adaptive)
    (structured : Bool := true) : Reading.Prepared :=
  prepareReadingWith program profile detail structured (fun _ => MemoryRangeFlow.analyze program.executable rangeBudget)


private theorem recover_body (runtime : ByteArray) (strategy : Structure.Strategy) :
    (recoverProgram runtime strategy).executable = IR.Body.ofBytes runtime := by
  dsimp only [recoverProgram]
  split <;> rfl

private theorem simplify_body (p : Program) (runtime : ByteArray) :
    ((Pass.simplifyValues fullTrace).run runtime p).executable = p.executable := by
  dsimp only [Pass.simplifyValues]
  split <;> rfl

private theorem default_body (runtime : ByteArray) (strategy : Structure.Strategy)
    (contexts : Option Nat) :
    (decompile fullTrace runtime (strategy := strategy) (memoryContexts := contexts)).executable =
      IR.Body.ofBytes runtime := by
  simp only [decompile,Pass.pipeline,List.foldl_cons,List.foldl_nil,simplify_body]
  exact recover_body runtime strategy

/-- The range job is independent of recovery, value propagation and SSA
    cleanup. The consumer always uses the actual decompiled program. -/
@[noinline] private def finish (rangeJob : Task (Option MemoryRangeFlow.Plan × MemoryRangeFlow.Report))
    (runtime : ByteArray) (profile : Reading.Profile) (strategy : Structure.Strategy)
    (contexts : Option Nat) (detail : Reading.MemoryDetail) (structured : Bool) : Reading.Prepared :=
  let p := decompile fullTrace runtime (strategy := strategy) (memoryContexts := contexts)
  prepareReadingWith p profile detail structured (fun _ => rangeJob.get)

def decompileForReading (runtime : ByteArray) (profile : Reading.Profile := .evm64)
    (strategy : Structure.Strategy := .dispatcher) (contexts : Option Nat := none)
    (rangeBudget : Nat := 200000) (detail : Reading.MemoryDetail := .adaptive) (structured : Bool := true) : Reading.Prepared :=
  let job := Task.spawn fun _ => MemoryRangeFlow.analyze (IR.Body.ofBytes runtime) rangeBudget
  finish job runtime profile strategy contexts detail structured

theorem decompileForReading_eq (runtime : ByteArray) (profile : Reading.Profile)
    (strategy : Structure.Strategy) (contexts : Option Nat) (rangeBudget : Nat) (detail : Reading.MemoryDetail) (structured : Bool) :
    decompileForReading runtime profile strategy contexts rangeBudget detail structured =
      prepareReading (decompile fullTrace runtime (strategy := strategy) (memoryContexts := contexts))
        rangeBudget profile detail structured := by
  simp only [decompileForReading,finish,prepareReading,default_body]
  rfl

@[simp] theorem prepareReading_hir (program : Program) (rangeBudget : Nat)
    (profile : Reading.Profile := .evm64) (detail : Reading.MemoryDetail := .adaptive) (structured : Bool := true) :
    (prepareReading program rangeBudget profile detail structured).program.toHIR = program.toHIR := rfl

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
      (program.memoryRanges.filter (·.matchesBody program.executable)) prepared.display prepared.profile prepared.structureJob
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
  (prepareReading program (profile := profile) (structured := false)).renderSourceOrder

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
