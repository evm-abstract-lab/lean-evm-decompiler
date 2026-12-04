import Decompiler.Reading.Render

namespace Decompiler

open EvmSemantics

private def wordName (formals : Bool) (ref : SSA.Ref) : String :=
  match ref with
  | .entry pc d => if formals then (BlockArguments.Parameter.mk (.block pc) d).mark else ref.sourceName
  | .word _ => ref.sourceName

private def operand (formals : Bool) (line : SSA.Line) (idx : Nat) : String :=
  (line.inputs[idx]?).map (wordName formals) |>.getD "?"

private def label (n : Nat) := s!"L{n}:"

private def renderBody (formals : Bool) (rows : Array SSA.Line) : List String :=
  if rows.isEmpty then [] else
    ["    evm {"] ++ rows.toList.map (fun line => "        " ++ line.sourceTextWith (wordName formals)) ++ ["    }"]

private def renderNode (formals : Bool) (s : Stmt) : List String := Id.run do
  let rows := s.bindings
  let some first := rows[0]? | return []
  let some last := rows.back? | return []
  match s.form with
  | .verbatim _ => return ["evm {"] ++ rows.toList.map (fun l => "    " ++ l.sourceTextWith (wordName formals)) ++ ["}"]
  | .control r =>
    let view := {Projection.build r rows with formalInputs := formals}
    return (sourceRegionText r rows view).splitOn "\n"
  | .evm _ => return ["    " ++ first.sourceTextWith (wordName formals)]
  | .transfer _ targets =>
    let note := if targets.isEmpty then "" else
      "  // discovered labels: " ++ String.intercalate ", " (targets.map (fun n => s!"L{n}"))
    return ["    " ++ first.sourceTextWith (wordName formals) ++ note]
  | .stop => return ["stop"]
  | .return_ => return [s!"return_bytes(memory[{operand formals first 0}, length={operand formals first 1}])"]
  | .revert_ => return [s!"revert_bytes(memory[{operand formals first 0}, length={operand formals first 1}])"]
  | .require_ sense _ data =>
    let cond := match sense with
      | .nonzero => operand formals (rows[1]?.getD first) 1 ++ " != 0"
      | .zero => operand formals first 0 ++ " == 0"
    let bytes := match data with
      | .byte b => hex [b]
      | _ => "empty"
    return [s!"require({cond}, failure_data = {bytes})", label last.pc]
  | .ifElse _ _ yes no =>
    let branch := rows[1]?.getD first
    let thenStart := 5 + no.length
    let thenLabel := rows[thenStart-1]?.getD first
    let yesRows := rows.extract thenStart (thenStart + yes.length)
    let noRows := rows.extract 2 (2+no.length)
    return ["if " ++ operand formals branch 1 ++ " != 0 {", "    " ++ label thenLabel.pc] ++
      renderBody formals yesRows ++ ["} else {"] ++ renderBody formals noRows ++ ["}", label last.pc]
  | .forWhile test _ _ body =>
    let cond := match test with
      | .top => wordName formals (.entry first.pc 0)
      | .calldataSize => "evm.calldatasize"
      | .callvalue => "evm.callvalue"
    return [label first.pc, "for (; " ++ cond ++ " != 0; ) {"] ++
      renderBody formals (rows.extract 5 (5+body.length)) ++ ["}", label last.pc]

/-- Source-PC value names are stable across presentation order. Only consecutive
    residual instructions share braces; braces impose no fallthrough after JUMP. -/
private def orderedText (program : Program) (formals : Bool) : String := Id.run do
  let mut rows := #[]
  let mut inEvm := false
  for s in program do
    let residual := match s.form with | .evm _ | .transfer .. => true | _ => false
    if inEvm && !residual then rows := rows.push "}"
    if !inEvm && residual then rows := rows.push "evm {"
    inEvm := residual
    for row in renderNode formals s do rows := rows.push row
  if inEvm then rows := rows.push "}"
  if rows.isEmpty then return "stop  // implicit end of code"
  return String.intercalate "\n" rows.toList

def renderSourceOrder (program : Program) : String := orderedText program false

/-- Only a whole standalone region may schedule through the end of the image.
    A region embedded in another program still falls into the next statement. -/
def render (program : Program) : String :=
  match program with
  | [⟨.control tree,lines⟩] => renderRegion tree lines
  | _ => BlockArguments.finish (BlockArguments.fragments (orderedText program true))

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
    let dynamic := code.contains "evm { jump(" || code.contains "evm.jump(" || code.contains "evm { jumpi("
    let raw := code.startsWith "@" && (code.contains " JUMP " || code.contains " JUMPI ")
    n := ⟨n.lines+1,n.printedGotos+named.toNat,n.checkedOrResidualJumps+dynamic.toNat,n.rawJumpOpcodes+raw.toNat,
      n.outerBlockBreaks+(code.startsWith "break join_").toNat, n.loopContinues+(code.startsWith "continue loop_").toNat,
      n.printedPhis+(code.contains " = phi(").toNat,n.metadataRanges+(code.startsWith "metadata [").toNat⟩
  return n

/-- Expand every checked physical instruction and its original SSA operands. -/
def renderSSA (program : Program) : String :=
  String.intercalate "\n" (program.flatMap fun st => st.bindings.toList.map (·.sourceText))

end Decompiler
