import Decompiler.Formal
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
  ("language","f36ef8b68d069d7ca01c98efa38f3c37ed0b9464"),("base","404b549d41e681eca6306a7222c1c8d7394ce7ca"),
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

private structure Origin where
  pc : Nat
  first : Nat
  past : Nat
  kind : String
  deriving BEq

private def siteOrigin (row : Row) (kind : String) : Origin := ⟨row.pc,row.pc,row.pc+1,kind⟩

private structure Operand where
  value : Nat
  origin : Origin

/-- Replay constant stack producers and last writers only on the fixed
    checker's accepted fragment. Unwritten bytes have no source instruction. -/
private def resultOrigins (src : ByteArray) (rows : List Row) : List Origin := Id.run do
  let mut stack : List Operand := []
  let mut written : Std.HashMap Nat (List Origin) := {}
  for r in rows do
    if 0x5f ≤ r.opcode && r.opcode ≤ 0x7f then
      let first := if r.width > 1 then r.pc+1 else r.pc
      let origins : Origin := ⟨r.pc,first,r.pc+r.width,if r.width > 1 then "immediate" else "zero"⟩
      stack := ⟨readBE (src.extract (r.pc+1) (r.pc+r.width)).data.toList,origins⟩ :: stack
    else if r.opcode == 0x50 then stack := stack.drop 1
    else if r.opcode == 0x52 || r.opcode == 0x53 then
      let p::v::xs := stack | return []
      for i in [: (if r.opcode == 0x52 then 32 else 1)] do
        written := written.insert (p.value+i) [siteOrigin r "memory-writer",p.origin,v.origin]
      stack := xs
    else if r.opcode == 0xf3 || r.opcode == 0xfd then
      let p::n::_ := stack | return []
      let mut origins := [p.origin,n.origin]
      for i in [:n.value] do
        for o in (written[p.value+i]?.getD []) do
          unless origins.contains o do origins := o::origins
      return origins.reverse.eraseDups
  return []

private def mapping (src : ByteArray) (rows : List Row) (p : EvmLang.Program) : Json := Id.run do
  let sites := rows.toArray
  let values := resultOrigins src rows
  let mut result := #[]
  for loc in (EvmLang.printLocated p).occurrences do
    let some r := sites[loc.step]? | continue
    let direct := siteOrigin r (if loc.role == .resource then "gas-checkpoint" else "operation")
    let origins := if loc.role == .value then direct::values else [direct]
    result := result.push (Json.mkObj [("id",toJson s!"{loc.step}.{loc.role.name}"),("step",toJson loc.step),
      ("role",toJson loc.role.name),("start",toJson loc.first),("end",toJson loc.past),
      ("origins",toJson (origins.map fun o => Json.mkObj [("hirIndex",toJson o.pc),("pc",toJson o.pc),
        ("start",toJson o.first),("end",toJson o.past),("kind",toJson o.kind)]))])
  return toJson result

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
    ("hir",hirImage result.hir),("disassembly",toJson (disassembly result.hir.source)),("mapping",locations)]

/-- Bind the actual bytes exported to CLI and HTTP to the fixed semantic
    theorem, including their exact JSON field path. -/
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
  let behavior := identity && (!certified || (parsed && checked)) && same "formal"
  let origins := hir && behavior && same "disassembly" && same "mapping"
  let ok := origins && input == original
  let mismatches := (["versions","source","sourceKeccak256","hir","formal","disassembly","mapping"] : List String).filter (fun k => !same k)
  let detail := if ok then mismatches else if !identity && mismatches.isEmpty then ["expected source"]
                else if mismatches.isEmpty then ["envelope"] else mismatches
  return (ok,Json.mkObj [("ok",toJson ok),("identity",toJson identity),("hir",toJson hir),
    ("wholeTextParsed",if certified then toJson parsed else Json.null),
    ("behavior",toJson (if !behavior then "rejected" else if certified then "certified" else "hir-only")),
    ("mapping",toJson (if !origins then "rejected" else if certified then "replayed" else "unavailable")),
    ("mismatches",toJson detail)])

end Decompiler.Formal
