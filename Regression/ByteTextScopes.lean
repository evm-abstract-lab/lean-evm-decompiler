import Decompiler.Reading.ByteText

namespace Regression.ByteTextScopes

open Decompiler MemoryBytes Reading

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def yesName := "only_defined_on_the_selected_yes_branch"
private def noName := "only_defined_on_the_selected_no_branch"

private def scalarText : Expr → String
  | .ref (.word 1) => "select_yes"
  | .ref (.word 2) => yesName
  | .ref (.word 3) => noName
  | .ref (.word pc) => s!"v{pc}"
  | .ref (.entry pc depth) => s!"entry{pc}_{depth}"
  | .lit n => toString n.toNat
  | e => reprStr e

private def context : ByteText.Context := {
  prepare := id
  scalarText
  sourceText := fun _ site offset size => s!"source{site}({offset}, {size})"
  legacyText := Value.text scalarText }

private def arm (pc : Nat) : Value :=
  .word (.binary 1 (.ref (.word pc)) (.ref (.word pc)))

private def selection : Value :=
  .select (.ref (.word 1)) (arm 2) (arm 3)

/-- The long names force the public formatter to emit scalar assignments.
    These assignments may be shared within their selected arm, but cannot be
    prepared eagerly by traversing every scalar in the entire byte value.
    `total` proves successful evaluation in a complete semantic environment;
    it does not establish lexical availability of both branch-local names. -/
private def branchScopes (text : String) : IO Unit := do
  let lines := (text.splitOn "\n").toArray
  let openings := (List.range lines.size).filter fun i =>
    (lines[i]?.getD "").trimAscii.toString == "if select_yes != 0 {"
  check (openings.length == 1) "byte selection was duplicated or lost its explicit lazy scope"
  let first := openings.head!
  let opening := lines[first]?.getD ""
  let indent := opening.length - opening.trimAscii.toString.length
  let padding := String.ofList (List.replicate indent ' ')
  let otherwise := lines.findIdx (· == padding ++ "} else {")
  let finish := lines.findIdx (· == padding ++ "}")
  check (first < otherwise && otherwise < finish && finish < lines.size)
    "byte selection's two arm boundaries were not preserved"
  let yesUses := (List.range lines.size).filter fun i => (lines[i]?.getD "").contains yesName
  let noUses := (List.range lines.size).filter fun i => (lines[i]?.getD "").contains noName
  check (!yesUses.isEmpty && !noUses.isEmpty &&
    yesUses.all (fun i => first < i && i < otherwise) &&
    noUses.all (fun i => otherwise < i && i < finish))
    "preparing a layout guard hoisted a branch-local scalar out of its selected arm"

/-- An immutable overlay is one expression over already prepared operands.
    Nested decisions and scalar assignments must precede that expression,
    rather than appearing as statements inside its argument list. -/
private def expressionArguments (text : String) : IO Unit := do
  let mut inside := false
  let mut calls := 0
  for line in text.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.contains " = overlay_slice(" then
      check (!inside) "a nested overlay call was emitted inside another call's arguments"
      inside := true
      calls := calls+1
    else if inside then
      if line == ")" then inside := false
      else
        check (!line.contains " = " && !line.startsWith "if " && !line.contains "} else {")
          "a byte decision or binding was emitted inside overlay_slice's argument list"
  check (calls > 0 && !inside) "the uncertain byte placement lost its finite fallback call"

private def checkCase (site : Nat) (background data : Value) : IO Unit := do
  -- Distinct symbolic positions prevent static coverage from deleting the
  -- fallback. The generic candidate still has a real pointer-match guard.
  let input := Value.imageSlice
    (.imageWrite background (.ref (.word 4)) false data)
    (.ref (.word 5)) (numeral 32)
  let text := (ByteText.render context site input).assign "result"
  branchScopes text
  expressionArguments text

/-- A short expression is not automatically safe to defer. This first
    producer can fail even though its length is zero. A later byte selection
    must not be evaluated before that failure merely because its own emitted
    statements are longer than the earlier source expression. -/
private def strictSourceOrder : IO Unit := do
  let source := Value.source .returndata 7 (numeral 17) (numeral 0)
  let earlier := Value.imageWrite .empty (numeral 0) false source
  let images := [
    Value.imageWrite earlier (.ref (.word 4)) false selection,
    -- The same obligation applies inside a single producer, not just at
    -- the boundary between two placements in the finite overlay.
    Value.imageWrite .empty (.ref (.word 4)) false (.concat source selection)]
  for (image,k) in images.zipIdx do
    let input := Value.imageSlice image (.ref (.word 5)) (numeral 32)
    let text := (ByteText.render context (992+k) input).assign "result"
    let lines := (text.splitOn "\n").toArray
    let source := lines.findIdx (·.contains "source7(17, 0)")
    let decision := lines.findIdx (·.trimAscii.toString == "if select_yes != 0 {")
    check (source < decision && decision < lines.size)
      "a short possibly failing earlier source was deferred until after a later byte selection"
    branchScopes text
    expressionArguments text

private def frames : IO Unit := do
  let offset := Value.saved 9 (numeral 32)
  let length := Value.saved 10 (numeral 32)
  let payload := Value.saved 11 (numeral 64)
  let expected := "abi_dynamic_frame(offset_word=bytes9, length_word=bytes10, payload=bytes11)"
  let frameContext := {context with abiOffset := (· == offset)}
  for form in [Value.concat offset (.concat length payload), .concat (.concat offset length) payload] do
    let text := ByteText.renderAssignment frameContext 1000 form "result"
    check (text == "result = " ++ expected) "return frame lost an original captured operand"
    check (!(ByteText.renderAssignment context 1000 form "result").contains "abi_dynamic_frame(")
      "framing was applied without an identified offset"
  let nearMiss := Value.concat offset (.concat (.saved 10 (numeral 31)) payload)
  check (!(ByteText.renderAssignment frameContext 1000 nearMiss "result").contains "abi_dynamic_frame(")
    "a partial length word was misidentified as an ABI frame"

/-- These assertions cover native formatter names and their real slice
    consumers. Region denotation, dependency namespaces and rebinding laws
    are proved independently in ByteRegionFacts/ByteFrameFacts. -/
private def regionNames : IO Unit := do
  for reference in [({header := 9,context := 3,slot := 4} : RegionRef),
      {header := 9,context := 4,slot := 4},{header := 9,context := 3,slot := 5}] do
    let value := Value.region reference (numeral 32)
    let name := s!"region{reference.header}_{reference.context}_{reference.slot}"
    check (ByteText.renderAssignment context 1001 value "result" == "result = " ++ name)
      "a region parameter lost its header/context/slot identity or became a source capture"
    let selected := Value.slice value (numeral 1) (numeral 7)
    check (ByteText.renderAssignment context 1001 selected "result" ==
      "result = pad_slice(" ++ name ++ ", 1, 7)")
      "the byte slice did not consume its separately named region binding"

/-- Scope entry/exit is checked by the formatter's `inScope_run` theorem.
    This public rendering boundary additionally checks the occurrence policy:
    one short predicate in each exclusive arm needs no local, a formula used
    twice inside one arm still shares a local, and a sampled value already
    bound before the split must retain that single ancestor binding. Exercise
    both recovered Plan choices and raw Value choices retained by a plan. -/
private def branchUseCounts : IO Unit := do
  let sampled := Expr.sampledUnary 90 0x31 (.ref (.word 8))
  let predicate := Expr.binary 0x10 (numeral 31) (.ref (.word 4))
  let repeated := Expr.binary 1 (.ref (.word 6)) (numeral 1)
  let payload := Value.concat (.word sampled) (.concat (.word repeated) (.word repeated))
  let selected := Value.select predicate payload .empty
  for (nested,k) in [LayoutFacts.Plan.raw selected,.value selected].zipIdx do
    let plan := LayoutFacts.Plan.concat (.value (.word sampled))
      (.guarded [.atMost (.word (.ref (.word 7))) (.literal 64)] nested nested)
    let output := ByteText.renderAssignment
      {context with layout := fun _ => some plan} (1020+k) .empty "result"
    check ((output.splitOn "if (31 < v4) != 0 {").length == 3 &&
      !output.contains " = (31 < v4)")
      "exclusive one-use predicates inherited whole-plan counts and acquired unnecessary locals"
    let lines := output.splitOn "\n"
    let repeatedBindings := lines.filter (·.contains " = (v6 + 1)")
    check (repeatedBindings.length == 2)
      "actual repeated formulas lost their branch-local shared bindings"
    for line in repeatedBindings do
      let name := (line.trimAscii.toString.splitOn " = ").head!
      check ((output.splitOn name).length == 4)
        "a formula used twice in one arm no longer reused its single local"
    check ((output.splitOn "evm.balance(").length == 2)
      "recounting a branch discarded an already bound ancestor sample"
    let sampleBindings := lines.filter (·.contains " = evm.balance(")
    check (sampleBindings.length == 1 && !sampleBindings.head!.startsWith " ")
      "an ancestor sample was rebound or moved into a selected arm"

def run : IO Unit := do
  frames
  regionNames
  branchUseCounts
  -- Only the fallback needs this lazy background. Its unselected arm must
  -- remain unevaluated even while the renderer prepares the fast-path guard.
  checkCase 990 selection (.saved 9 (numeral 32))
  -- A selected producer may supply both guard lengths and the fast result.
  -- Rendering that producer must retain the same lazy scope discipline.
  checkCase 991 .empty selection
  strictSourceOrder

end Regression.ByteTextScopes
