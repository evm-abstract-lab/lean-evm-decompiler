import Decompiler.RegionRender

namespace Decompiler

open EvmSemantics

private def refName : SSA.Ref → String
  | .word pc => s!"v{pc}"
  | .entry block depth => s!"in@{block}[{depth}]"

private def operand (line : SSA.Line) (idx : Nat) : String :=
  (line.inputs[idx]?).map refName |>.getD "?"

private def primitiveText (line : SSA.Line) : String :=
  let lhs := line.output.map (fun r => refName r ++ " = ") |>.getD ""
  let rhs := String.intercalate ", " (line.inputs.map refName)
  s!"@{line.pc} {lhs}{instrName line.instruction}" ++ (if rhs.isEmpty then "" else " " ++ rhs)

private def label (n : Nat) := s!"L{n}:"

private def renderBody (rows : Array SSA.Line) : List String :=
  if rows.isEmpty then [] else
    ["    evm {"] ++ rows.toList.map (fun line => "        " ++ primitiveText line) ++ ["    }"]

private def renderNode (s : Stmt) : List String := Id.run do
  let rows := s.bindings
  let some first := rows[0]? | return []
  let some last := rows.back? | return []
  match s.form with
  | .verbatim _ => return ["evm {"] ++ rows.toList.map (fun l => "    " ++ primitiveText l) ++ ["}"]
  | .control r => return (renderRegion r rows).splitOn "\n"
  | .evm _ => return ["    " ++ primitiveText first]
  | .transfer _ targets =>
    let note := if targets.isEmpty then "" else
      "  // discovered labels: " ++ String.intercalate ", " (targets.map (fun n => s!"L{n}"))
    return ["    " ++ primitiveText first ++ note]
  | .stop => return ["stop"]
  | .return_ => return [s!"return_bytes(memory[{operand first 0}, length={operand first 1}])"]
  | .revert_ => return [s!"revert_bytes(memory[{operand first 0}, length={operand first 1}])"]
  | .require_ sense _ data =>
    let cond := match sense with
      | .nonzero => operand (rows[1]?.getD first) 1 ++ " != 0"
      | .zero => operand first 0 ++ " == 0"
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
    return ["if " ++ operand branch 1 ++ " != 0 {", "    " ++ label thenLabel.pc] ++
      renderBody yesRows ++ ["} else {"] ++ renderBody noRows ++ ["}", label last.pc]
  | .forWhile test _ _ body =>
    let cond := match test with
      | .top => refName (.entry first.pc 0)
      | .calldataSize => "evm.calldatasize"
      | .callvalue => "evm.callvalue"
    return [label first.pc, "for (; " ++ cond ++ " != 0; ) {"] ++
      renderBody (rows.extract 5 (5+body.length)) ++ ["}", label last.pc]

/-- Source-PC value names are stable across presentation order. Only consecutive
    residual instructions share braces; braces impose no fallthrough after JUMP. -/
def render (program : Program) : String := Id.run do
  let mut rows := #[]
  let mut inEvm := false
  for s in program do
    let residual := match s.form with | .evm _ | .transfer .. => true | _ => false
    if inEvm && !residual then rows := rows.push "}"
    if !inEvm && residual then rows := rows.push "evm {"
    inEvm := residual
    for row in renderNode s do rows := rows.push row
  if inEvm then rows := rows.push "}"
  if rows.isEmpty then return "stop  // implicit end of code"
  return String.intercalate "\n" rows.toList

/-- Expand every checked physical instruction and its original SSA operands. -/
def renderSSA (program : Program) : String :=
  String.intercalate "\n" (program.flatMap fun st => st.bindings.toList.map primitiveText)

end Decompiler
