import Decompiler.Formal.Recovery
import DecompilerBase.Formal.Expression
import Decompiler.Opcode
import Lean.Data.Json

namespace Decompiler.Formal

open Lean EvmSemantics
abbrev Row := DecompilerBase.Formal.Row
abbrev Output := DecompilerBase.Formal.Output

def rawHex (bytes : ByteArray) : String := "0x" ++ Hex.bytesToHex bytes

def source? (s : String) : Except String ByteArray := do
  unless s.startsWith "0x" do throw "source requires a 0x prefix"
  let digits := (s.drop 2).toString
  unless digits.length%2 == 0 && digits.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "source requires lowercase hex and complete bytes"
  return Hex.hexToBytes digits

private def version := Json.mkObj [
  ("schema","evm-decompiler-artifact/1"),("producer","lean-evm-decompiler/formal-v1"),
  ("language","b0d93de23a171abc01b84c7cdd09622e49b6a72f"),("base","027ef0b3fffee966433277b32da07878f82b5f37"),
  ("ir","4a7d17c10486915f75962387745d190f0db76bca"),("model","2f8714d6ba960a3de67720019b54513f5bc1a2e3"),
  ("fork","Osaka"),("profile","unrestricted-message"),("generation","fullTrace/dispatcher/default")]

private def rowJson (r : Row) := Json.mkObj [
  ("pc",toJson r.pc),("width",toJson r.width),("opcode",toJson r.opcode),("gas",toJson r.cost)]

private def formalJson (out : Output) (p : EvmLang.Program) := Id.run do
  let c := out.certificate
  return Json.mkObj [("status","certified"),("text",toJson out.text),("ast",toJson p.rows),
    ("certificate",Json.mkObj [("source",toJson (rawHex c.source)),("language",toJson c.language),
      ("profile",toJson c.profile),("fork",toJson c.fork),("model",toJson c.model),("rows",toJson (c.rows.map rowJson))])]

private def instruction (i : IR.Instruction) := Json.mkObj [
  ("action",toJson (reprStr i.action)),("baseGas",toJson i.fee),("required",toJson i.required),
  ("produced",toJson i.produced),("span",toJson i.span)]

/-- Store each field of the actual public HIR in a versioned replay image.
    Executable templates are byte-indexed (even inside a PUSH); physical
    disassembly is a separate section. Proof fields erase at runtime. -/
private def hirImage (h : HIR.Program) := Json.mkObj [
  ("source",toJson (rawHex h.source)),("fork",toJson (reprStr h.executable.fork)),
  ("destinations",toJson h.code.targets.pcs),("padding",toJson h.code.padding),
  ("statements",toJson (h.executable.statements.map instruction)),
  ("layout",toJson (reprStr h.layout)),("layoutRecovered",toJson h.layoutRecovered),
  ("sourceSSA",toJson (h.sourceSSA.map fun line => Json.mkObj [("pc",toJson line.pc),("value",toJson (reprStr line))]))]

private def disassembly (source : ByteArray) : Array Json := Id.run do
  let mut pc := 0
  let mut rows := #[]
  for op in decode source.data.toList do
    rows := rows.push (Json.mkObj [("pc",toJson pc),("end",toJson (pc+op.size)),("name",toJson (instrName op)),
      ("bytes",toJson (hex op.encode)),("immediate",toJson (hex op.immediate))])
    pc := pc+op.size
  return rows

open Provenance

private def mapping (src : ByteArray) (rows : List Row) (p : EvmLang.Program) : Json := Id.run do
  let sites := rows.toArray
  let values := resultOrigins src rows
  let mut result := #[]
  for loc in (EvmLang.printLocated p).occurrences do
    let some r := sites[loc.step]? | continue
    let direct := siteOrigin r (if loc.role == .resource then "gas-checkpoint" else "operation")
    let origins := if loc.role == .value then direct::values.getD [] else [direct]
    let precision := if loc.role != .value then "direct"
                     else if values.isSome then "conservative" else "unavailable"
    result := result.push (Json.mkObj [("id",toJson s!"{loc.step}.{loc.role.name}"),("step",toJson loc.step),
      ("role",toJson loc.role.name),("precision",toJson precision),("start",toJson loc.first),("end",toJson loc.past),
      ("origins",toJson (origins.map fun o => Json.mkObj [("hirIndex",toJson o.pc),("pc",toJson o.pc),
        ("start",toJson o.first),("end",toJson o.past),("kind",toJson o.kind)]))])
  return toJson result

/-- Recovery is deliberately untrusted. Reparse and validate the candidate
    before exposing the exact document over either public interface. -/
def expressionText (src : ByteArray) : Option String := do
  let out ← (generate src).high.toOption
  let text ← recoverExpression src out
  if DecompilerBase.Formal.checkExpression src text then some text else none

theorem expression_accepted {src text} (ok : expressionText src = some text) :
    DecompilerBase.Formal.checkExpression src text = true := by
  unfold expressionText at ok
  cases h : (generate src).high.toOption with
  | none => simp [h] at ok
  | some out =>
    cases r : recoverExpression src out with
    | none => simp [h,r] at ok
    | some candidate =>
      by_cases valid : DecompilerBase.Formal.checkExpression src candidate = true
      · simp [h,r,valid] at ok
        subst text
        exact valid
      · simp [h,r,valid] at ok

theorem expressionText_sound {src text} (ok : expressionText src = some text) :
    DecompilerBase.Formal.ExpressionTextCorrect src text :=
  DecompilerBase.Formal.checkExpression_sound (expression_accepted ok)

/-- All public wire views project the same typed delivery. Timing lives in
    the transport envelope so an exported artifact is deterministic offline. -/
def artifact (source : ByteArray) : Json := Id.run do
  let result := generate source
  let (high,locations) := match result.high with
    | .error err => (Json.mkObj [("status","hir-only"),("pc",toJson err.pc),("reason",toJson err.reason)],Json.arr #[])
    | .ok out => match EvmLang.parseWhole out.text with
      | some p => (formalJson out p,mapping source out.certificate.rows p)
      | none => (Json.mkObj [("status","invalid-canonical-text")],Json.arr #[])
  return Json.mkObj [("versions",version),("source",toJson (rawHex source)),
    ("sourceKeccak256",toJson (rawHex (Crypto.Keccak.hash source))),("formal",high),
    ("expressionText", toJson (expressionText source)),
    ("hir",hirImage result.hir),("disassembly",toJson (disassembly result.hir.source)),("mapping",locations)]

theorem expression_wire_correct :
    DecompilerBase.Formal.ExpressionWireCorrect expressionText artifact := by
  intro src
  exact ⟨rfl,fun _ ok => ⟨expression_accepted ok,expressionText_sound ok⟩⟩

theorem artifact_correct : DecompilerBase.Formal.WireCorrect generate artifact := by
  intro src
  dsimp only
  cases h : (generate src).high with
  | error err =>
    simp only [artifact,Id.run,h]
    exact ⟨rfl,rfl,rfl,rfl⟩
  | ok out =>
    have sound := ((generate_correct src).2.2.2 out h).2
    obtain ⟨p,parsed,_⟩ := sound
    simp only [artifact,Id.run,h,parsed]
    exact ⟨rfl,rfl,rfl,((generate_correct src).2.2.2 out h).2⟩

/-- Bind the production JSON field to the fixed semantic theorem. Native
    JSON serialization, transport and display are separate integration boundaries. -/
theorem artifact_text {src out} (accepted : (generate src).high = .ok out) :
    ((artifact src).getObjValD "formal").getObjValD "text" = .str out.text ∧
    DecompilerBase.Formal.FinalTextCorrect src out.text := by
  have sound := ((generate_correct src).2.2.2 out accepted).2
  refine ⟨?_,sound⟩
  obtain ⟨p,parsed,_⟩ := sound
  simp only [artifact,Id.run,accepted,parsed]
  rfl

private def field {α : Type} [FromJson α] (j : Json) (name : String) : Except String α := do
  fromJson? (← j.getObjVal? name)

private def wireOutput (j : Json) : Except String Output := do
  let c ← j.getObjVal? "certificate"
  let raw ← source? (← field c "source")
  let rows : List Json ← field c "rows"
  let decoded ← rows.mapM fun r => do
    return (⟨← field r "pc",← field r "width",← field r "opcode",← field r "gas"⟩ : Row)
  return ⟨← field j "text",⟨raw,← field c "language",← field c "profile",← field c "fork",← field c "model",decoded⟩⟩

def verifyArtifact (input : Json) (expectedSource : Option ByteArray := none) : Except String (Bool × Json) := do
  let raw ← source? (← field input "source")
  let original := artifact raw
  let same := fun key => input.getObjValD key == original.getObjValD key
  let identity := same "versions" && same "source" && same "sourceKeccak256" && expectedSource.all (· == raw)
  let hir := identity && same "hir"
  let high := input.getObjValD "formal"
  let certified := (original.getObjValD "formal").getObjValD "status" == "certified"
  let decoded := if certified then (wireOutput high).toOption else none
  let parsed := decoded.any (fun out => (EvmLang.parseWhole out.text).isSome)
  let checked := decoded.any (DecompilerBase.Formal.check raw)
  let expression := input.getObjValD "expressionText"
  let checkedExpression := match expression with
    | .str text => DecompilerBase.Formal.checkExpression raw text
    | .null => true
    | _ => false
  let behavior := identity && (!certified || (parsed && checked)) && same "formal" &&
    same "expressionText" && checkedExpression
  let origins := hir && behavior && same "disassembly" && same "mapping"
  let ok := origins && input == original
  let mismatches := (["versions","source","sourceKeccak256","hir","formal","expressionText","disassembly","mapping"] : List String).filter (fun k => !same k)
  let detail := if ok then mismatches else if !identity && mismatches.isEmpty then ["expected source"]
                else if mismatches.isEmpty then ["envelope"] else mismatches
  return (ok,Json.mkObj [("ok",toJson ok),("identity",toJson identity),("hir",toJson hir),
    ("wholeTextParsed",if certified then toJson parsed else Json.null),
    ("behavior",toJson (if !behavior then "rejected" else if certified then "certified" else "hir-only")),
    ("mapping",toJson (if !origins then "rejected" else if certified then "replayed" else "unavailable")),
    ("mismatches",toJson detail)])

end Decompiler.Formal
