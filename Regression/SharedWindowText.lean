import Decompiler.Reading.ByteText
import Decompiler.Reading.LayoutSharing

namespace Regression.SharedWindowText

/-! `SharedWindow.extract_resolve` and `extract_eval` prove the projection's
semantic contract for all inputs. The checks here cover the remaining public
formatter boundary: lazy text scope, producer emission order and statement
placement inside an actual rendered call. -/

open Decompiler MemoryBytes Reading ByteLift LayoutFacts

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def yesName := "only_defined_on_the_selected_yes_branch"
private def noName := "only_defined_on_the_selected_no_branch"

private def scalarText : Expr → String
  | .ref (.word 1) => "choose_yes"
  | .ref (.word 2) => yesName
  | .ref (.word 3) => noName
  | .ref (.word pc) => s!"v{pc}"
  | .ref (.entry pc depth) => s!"entry{pc}_{depth}"
  | .lit n => toString n.toNat
  | .binary _ a b => "(" ++ scalarText a ++ " + " ++ scalarText b ++ ")"
  | e => reprStr e

private def context : ByteText.Context := {
  prepare := id
  scalarText
  sampledRef := fun _ => false
  sourceText := fun _ site offset size => s!"source{site}({offset}, {size})"
  legacyText := Value.text scalarText }

private def branchData (pc : Nat) : Value :=
  .word (.binary 1 (.ref (.word pc)) (.ref (.word pc)))

private def choices : Plan :=
  let first : Block := ⟨numeral 0,false,.source .returndata 7 (numeral 17) (numeral 0)⟩
  let common : Block := ⟨.binary 1 (.ref (.word 4)) (numeral 5),true,.saved 8 (numeral 64)⟩
  let yes : Window := ⟨.empty,[first,common,⟨numeral 96,false,branchData 2⟩],numeral 0,numeral 128⟩
  let no : Window := ⟨.empty,[first,common,⟨numeral 96,false,branchData 3⟩],numeral 0,numeral 96⟩
  .select (.ref (.word 1)) (.fallback yes) (.fallback no)

/-- A shared prefix may contain a failing source, while the two captured tail
    expressions have private scalar names. Rendering must preserve one source
    evaluation and leave both tails inside the lazy list choice. -/
private def lazySuffix : IO Unit := do
  let output := ByteText.renderAssignment {context with layout := fun _ => some choices} 1010 .empty "result"
  check ((output.splitOn "overlay_slice(").length == 2) "the shared fallback still duplicated its full window"
  check ((output.splitOn "source7(17, 0)").length == 2) "a shared partial producer was repeated or discarded"
  check (output.contains "] ++ (choose_yes != 0 ? [") "the selected write suffix lost its explicit lazy choice"
  check (output.contains "word_starts_wrap(at=(v4 + 5)," && !output.contains " = (v4 + 5)")
    "a prefix printed once was still counted twice and created a single-use scalar temporary"
  let beforeChoice := (output.splitOn "? [").head!
  check (!beforeChoice.contains yesName && !beforeChoice.contains noName)
    "a branch-private tail expression was evaluated before the lazy suffix choice"
  let yesArm := ((output.splitOn "? [")[1]!).splitOn "] : [" |>.head!
  let noArm := ((output.splitOn "] : [")[1]!).splitOn "])" |>.head!
  check (yesArm.contains yesName && !yesArm.contains noName && noArm.contains noName && !noArm.contains yesName)
    "the two private tail expressions escaped their selected suffixes"
  let lines := output.splitOn "\n"
  let source := lines.findIdx (·.contains "source7(17, 0)")
  let overlay := lines.findIdx (·.contains " = overlay_slice(")
  check (source < overlay) "a partial common producer was deferred behind the fallback call"
  let arguments := (lines.drop (overlay+1)).takeWhile (·.trimAscii.toString != ")")
  check (arguments.all fun line => !line.contains " = " && !line.trimAscii.toString.startsWith "if ")
    "the shared overlay inserted imperative statements into its argument list"

/-- Empty payload arms share the actual captured headers. This exercises the
    composed semantic prefix rule and public frame formatter, not a hand-built
    frame-shaped input. -/
private def emptyPayloadFrame : IO Unit := do
  let offset : Value := .saved 9 (numeral 32)
  let length : Value := .saved 10 (numeral 32)
  let payload : Value := .saved 11 (numeral 64)
  let original : Plan := .concat (.value offset)
    (.select (.ref (.word 1)) (.concat (.value length) (.value payload)) (.value length))
  let shared := LayoutSharing.shareWith {values := fun _ => true} original
  let output := ByteText.renderAssignment
    {context with layout := fun _ => some shared,abiOffset := (· == offset)} 1011 .empty "result"
  check ((output.splitOn "abi_dynamic_frame(").length == 2 && output.contains "payload=" &&
    output.contains "bytes11" && output.contains "empty") "a conditional empty payload hid the common ABI frame"

/-- The view has one semantic condition but prints a query-size choice and
    a suffix choice. An inline sampled expression must therefore acquire one
    shared binding, rather than spelling the source operation in each choice. -/
private def sampledChoice : IO Unit := do
  let original := match choices with
    | .select _ yes no => Plan.select (.sampledUnary 90 0x31 (.ref (.word 6))) yes no
    | other => other
  let output := ByteText.renderAssignment {context with layout := fun _ => some original} 1012 .empty "result"
  check ((output.splitOn "evm.balance(").length == 2)
    "one shared condition printed its sampled BALANCE operation more than once"
  let bindings := (output.splitOn "\n").filter (·.contains " = evm.balance(")
  check (bindings.length == 1) "the sampled shared condition did not acquire exactly one binding"
  let name := ((bindings.head!.trimAscii.toString).splitOn " = ").head!
  check (output.contains ("length=(" ++ name ++ " != 0 ? ") &&
    output.contains ("] ++ (" ++ name ++ " != 0 ? ["))
    "query-size and write-suffix choices did not reuse the same sampled binding"
  check ((output.splitOn (name ++ " != 0 ? ")).length == 3)
    "the sampled condition's two rendered choices lost their shared identity"

/-- A suffix-only choice needs no extra predicate local when its expression
    is short and used once. This catches over-binding introduced solely to
    protect the separate multiple-choice case above. -/
private def singleChoice : IO Unit := do
  let original := match choices with
    | .select _ (.fallback yes) (.fallback no) =>
      Plan.select (.binary 1 (.ref (.word 6)) (numeral 1))
        (.fallback {yes with size := no.size}) (.fallback no)
    | other => other
  let output := ByteText.renderAssignment {context with layout := fun _ => some original} 1013 .empty "result"
  check (output.contains "] ++ ((v6 + 1) != 0 ? [" && !output.contains " = (v6 + 1)")
    "a single lazy choice created an unnecessary predicate temporary"

/-- The semantic environment already stores sampled words, so `extract_eval`
    alone cannot detect a printed source operation moving behind a failing
    common producer. Exercise that remaining formatter boundary with exactly
    one lazy choice; the pure single-choice case above must remain inline. -/
private def singleSampledChoice : IO Unit := do
  let original := match choices with
    | .select _ (.fallback yes) (.fallback no) =>
      Plan.select (.sampledUnary 90 0x31 (.ref (.word 6)))
        (.fallback {yes with size := no.size}) (.fallback no)
    | other => other
  let output := ByteText.renderAssignment {context with layout := fun _ => some original} 1014 .empty "result"
  let lines := output.splitOn "\n"
  let bindings := lines.filter (·.contains " = evm.balance(")
  check (bindings.length == 1 && (output.splitOn "evm.balance(").length == 2)
    "a single shared choice did not retain exactly one sampled condition binding"
  let binding := lines.findIdx (·.contains " = evm.balance(")
  let partialSource := lines.findIdx (·.contains "source7(17, 0)")
  check (binding < partialSource)
    "the sampled condition moved after a possibly failing common byte producer"
  let name := ((bindings.head!.trimAscii.toString).splitOn " = ").head!
  check (output.contains ("] ++ (" ++ name ++ " != 0 ? ["))
    "the single lazy suffix did not reuse its earlier sampled condition"

/-- Production can print a reference as an inline RETURNDATASIZE/GAS sample.
    The structural Ref case is therefore not sufficient evidence of an atomic
    name. Exercise the callback policy with a repeated choice and a partial
    common producer: the reference must be captured once before that producer. -/
private def sampledReferenceChoice : IO Unit := do
  let original := match choices with
    | .select _ yes no => Plan.select (.ref (.word 6)) yes no
    | other => other
  let sourceContext : ByteText.Context := {context with
    sampledRef := fun ref => ref == .word 6
    scalarText := fun expression =>
      if expression == .ref (.word 6) then "evm.returndatasize()" else scalarText expression}
  let output := ByteText.renderAssignment {sourceContext with layout := fun _ => some original} 1015 .empty "result"
  let lines := output.splitOn "\n"
  let bindings := lines.filter (·.contains " = evm.returndatasize()")
  check (bindings.length == 1 && (output.splitOn "evm.returndatasize()").length == 2)
    "a callback-rendered sample reference was duplicated or left inline"
  check (lines.findIdx (·.contains " = evm.returndatasize()") <
    lines.findIdx (·.contains "source7(17, 0)"))
    "a callback-rendered sample reference moved after a partial common producer"
  let name := ((bindings.head!.trimAscii.toString).splitOn " = ").head!
  check (output.contains ("length=(" ++ name ++ " != 0 ? ") &&
    output.contains ("] ++ (" ++ name ++ " != 0 ? ["))
    "the repeated reference choice did not reuse its original sample binding"

def run : IO Unit := do
  lazySuffix
  emptyPayloadFrame
  sampledChoice
  singleChoice
  singleSampledChoice
  sampledReferenceChoice

end Regression.SharedWindowText
