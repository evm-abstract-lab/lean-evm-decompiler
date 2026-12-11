import Decompiler.High
import Decompiler.High.Provenance
import Decompiler.High.Selector
import Decompiler.Opcode
import Lean.Data.Json

namespace Decompiler.High

open Lean EvmSemantics
abbrev Row := DecompilerBase.Formal.Row
abbrev Output := DecompilerBase.Structured.Output

def rawHex (bytes : ByteArray) : String := "0x" ++ Hex.bytesToHex bytes

def source? (s : String) : Except String ByteArray := do
  unless s.startsWith "0x" do throw "source requires a 0x prefix"
  let digits := (s.drop 2).toString
  unless digits.length%2 == 0 && digits.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "source requires lowercase hex and complete bytes"
  return Hex.hexToBytes digits

private def version := Json.mkObj [
  ("schema","evm-decompiler-artifact"),("producer","lean-evm-decompiler"),
  ("language","ad1dd43b254c9755c50a92fa3affc2311d4f3455"),("base","f315d5a22cc3f2ffa6ee0d882ceb4df426f73176"),
  ("ir","4a7d17c10486915f75962387745d190f0db76bca"),("model","2f8714d6ba960a3de67720019b54513f5bc1a2e3"),
  ("fork","Osaka"),("profile","unrestricted-message"),("generation","fullTrace/dispatcher/default")]

private def rowJson (r : Row) := Json.mkObj [
  ("pc",toJson r.pc),("width",toJson r.width),("opcode",toJson r.opcode),("gas",toJson r.cost)]

private def instruction (i : IR.Instruction) := Json.mkObj [
  ("action",toJson (reprStr i.action)),("baseGas",toJson i.fee),("required",toJson i.required),
  ("produced",toJson i.produced),("span",toJson i.span)]

/-- Store each field of the actual public HIR in a replay image.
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

private def location (step : Nat) (role precision : String)
    (first past readingFirst readingPast : Nat) (origins : List Origin) : Json :=
  Json.mkObj [("id",toJson s!"{step}.{role}"),("step",toJson step),
    ("role",toJson role),("precision",toJson precision),("start",toJson first),("end",toJson past),
    ("readingStart",toJson readingFirst),("readingEnd",toJson readingPast),
    ("origins",toJson (origins.map fun o => Json.mkObj [("hirIndex",toJson o.pc),("pc",toJson o.pc),
      ("start",toJson o.first),("end",toJson o.past),("kind",toJson o.kind)]))]

/-- Resolve a node twice by its AST path. Removing a meter can change both
    offsets, and repeated subexpressions can have identical spelling. -/
private def node (out : Output) (path : List Nat) (step : Nat) (role precision : String)
    (origins : List Origin) : Option Json := do
  let a ← out.formalSpans.find? (·.path == path)
  let b ← out.readingSpans.find? (·.path == path)
  return location step role precision a.first a.past b.first b.past origins

private def mapping (src : ByteArray) (rows : List Row) (out : Output) : Array Json := Id.run do
  let mut result := #[]
  let mut pos := (EvmLang.High.header ++ "\n@gas(").utf8ByteSize
  for r in rows, step in [:rows.length] do
    -- The grammar separates adjacent fixed charges by a comma and a space.
    let past := pos + r.cost.repr.utf8ByteSize
    result := result.push (location step "resource" "direct" pos past 0 out.reading.utf8ByteSize
      [siteOrigin r "gas-checkpoint"])
    pos := past + 2
  let some last := rows.getLast? | return result
  let exit := siteOrigin last "operation"
  let step := rows.length - 1
  if let some loc := node out [0,0] step "statement" "direct" [exit] then
    result := result.push loc
  let values := resultOrigins src rows
  if let some loc := node out [0,0,0] step "value"
      (if values.isSome then "conservative" else "unavailable") (exit :: values.getD []) then
    result := result.push loc
  return result

/-- Record the comparison and the destination independently. A match
    conveys no Solidity signature and no claim about the function body. -/
private def selectorJson (c : Selector.Case) : Json := Json.mkObj [
  ("pc",toJson c.pc),("selector",toJson (rawHex (EvmSemantics.Data.Bytes.natToBytesPadded c.selector 4))),
  ("target",toJson c.target)]

private def guardInfo (src : ByteArray) (q : Dispatcher.Guard) := Json.mkObj [
  ("limit",toJson q.limit.toNat),("free",toJson (rawHex (EvmSemantics.Data.Bytes.natToBytesPadded q.free.value.toNat q.free.width))),
  ("short",toJson q.dest.value.toNat),("long",toJson q.fallthrough.toNat),
  ("selectors",toJson ((Selector.table? src).map (·.map selectorJson)))]

/-- Prefix evidence is independent of whole-document certification.
    Do not invent arm bodies when successors remain unresolved. -/
private def diagnostic (src : ByteArray) (err : DecompilerBase.Structured.Diagnostic) :=
  Json.mkObj [("status","hir-only"),("pc",toJson err.pc),("reason",toJson err.reason),
    ("guard",toJson ((Dispatcher.recognize src).map (guardInfo src)))]

/-- Guard sites have variable PUSH widths. The first eight precede both
    arms. The two suffixes are alternatives, never a single execution path. -/
private def branching (src : ByteArray) (out : Output) (q : Dispatcher.Guard)
    (yes no : List Row) : String × List Row × Array Json := Id.run do
  let mut pc := 0
  let mut sites : Array Row := #[]
  for w in [q.free.width+1,2,1,2,1,1,q.dest.width+1,1], cost in Dispatcher.schedule do
    sites := sites.push ⟨pc,w,(src[pc]?.getD 0).toNat,cost⟩
    pc := pc+w
  let rows := sites.toList
  let mut links := #[]
  for (path,step,parts) in [([0,0,0],2,rows.take 3),([0,1,0,0],7,rows.drop 3),
      ([0,1,0,1,0],7 + yes.length,yes),([0,1,0,2,0],7 + yes.length + no.length,no)] do
    let origins := parts.map (fun r => siteOrigin r "operation")
    if let some loc := node out path step "statement" "conservative" origins then
      links := links.push loc
  return ("guard",rows ++ yes ++ no,links)

/-- Visit the producer's actual syntax tree. A branch lists both sets of
    static occurrences, including separate copies of a shared suffix. -/
private def flowSites (out : Output) (path : List Nat) (rows : Array Row) (links : Array Json) :
    Flow.Sites → Array Row × Array Json
  | .terminal r =>
    let direct := node out path rows.size "statement" "direct" [siteOrigin r "operation"]
    (rows.push r,direct.elim links links.push)
  | .wire r tail =>
    let link : Option Json := do
      let f ← out.formalSpans.find? (·.path == path)
      let v ← out.readingSpans.find? (·.path == path)
      let first := f.first+5
      return location rows.size "resource" "direct" first (first+r.cost.repr.utf8ByteSize) v.first v.past
        [siteOrigin r "gas-checkpoint"]
    flowSites out (path++[0]) (rows.push r) (link.elim links links.push) tail
  | .bind r tail =>
    let direct := node out (path++[0]) rows.size "value" "direct" [siteOrigin r "operation"]
    flowSites out (path++[1]) (rows.push r) (direct.elim links links.push) tail
  | .calculate r tail =>
    let direct := node out (path++[0,0]) rows.size "value" "direct" [siteOrigin r "operation"]
    flowSites out (path++[0,1]) (rows.push r) (direct.elim links links.push) tail
  | .message r tail =>
    let direct := node out (path++[0]) rows.size "statement" "direct" [siteOrigin r "operation"]
    flowSites out (path++[1,1]) (rows.push r) (direct.elim links links.push) tail
  | .branch r yes no =>
    let condition := node out (path++[0,0]) rows.size "statement" "direct" [siteOrigin r "operation"]
    let (rows,links) := flowSites out (path++[0,1]) (rows.push r) (condition.elim links links.push) yes
    flowSites out (path++[0,2]) rows links no

private def traceData (src : ByteArray) (out : Output) : String × List Row × Array Json :=
  match DecompilerBase.Formal.analyze src with
  | .ok a => ("linear",a.rows,mapping src a.rows out)
  | .error _ =>
    match Dispatcher.recognize src, Dispatcher.rows? src with
    | some q, some (yes,no) => branching src out q yes no
    | _, _ =>
      match Dispatcher.entryRows? src with
      | some rows => ("linear",rows,mapping src rows out)
      | none =>
        match Flow.compile src with
        | some plan =>
          let (rows,links) := flowSites out [0] #[] #[] plan.sites
          ("structured",rows.toList,links)
        | none => ("unavailable",[],#[])

private def formalJson (src : ByteArray) (out : Output) : Json × Json :=
  let (kind,rows,links) := traceData src out
  (Json.mkObj [("status","certified"),("text",toJson out.text),("reading",toJson out.reading),
    ("certificate",Json.mkObj [("source",toJson (rawHex src)),("kind",toJson kind),
      ("profile",version.getObjValD "profile"),("fork",version.getObjValD "fork"),
      ("model",version.getObjValD "model"),("rows",toJson (rows.map rowJson))])],Json.arr links)

/-- Export the exact checked projections. Navigation can be independently
    replayed, and has no role in authorizing a successful result. -/
def artifact (source : ByteArray) : Json := Id.run do
  let result := generate source
  let (high,locations) := match result.high with
    | .error err => (diagnostic source err,Json.arr #[])
    | .ok out => formalJson source out
  return Json.mkObj [("versions",version),("source",toJson (rawHex source)),
    ("sourceKeccak256",toJson (rawHex (Crypto.Keccak.hash source))),("formal",high),
    ("hir",hirImage result.hir),("disassembly",toJson (disassembly result.hir.source)),("mapping",locations)]

theorem artifact_correct : DecompilerBase.Structured.WireCorrect generate artifact := by
  intro src
  dsimp only
  cases h : (generate src).high with
  | error err =>
    simp only [artifact,Id.run,h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | ok out =>
    simp only [artifact,Id.run,h]
    exact ⟨rfl,rfl,rfl,rfl,generated h⟩

private def field {α : Type} [FromJson α] (j : Json) (name : String) : Except String α := do
  fromJson? (← j.getObjVal? name)

def verifyArtifact (input : Json) (expectedSource : Option ByteArray := none) : Except String (Bool × Json) := do
  let raw ← source? (← field input "source")
  let original := artifact raw
  let same := fun key => input.getObjValD key == original.getObjValD key
  let identity := same "versions" && same "source" && same "sourceKeccak256" && expectedSource.all (· == raw)
  let hir := identity && same "hir"
  let high := input.getObjValD "formal"
  let certified := (original.getObjValD "formal").getObjValD "status" == "certified"
  -- Replay the original producer once. Equality also binds every row,
  -- diagnostic, hidden checkpoint and byte of the folded reading.
  let parsed := (high.getObjValAs? String "text").toOption.any
    (fun text => (EvmLang.High.parseWhole text).isSome)
  let behavior := identity && (!certified || parsed) && same "formal"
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

end Decompiler.High
