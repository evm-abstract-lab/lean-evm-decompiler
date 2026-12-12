import Decompiler.High
import Decompiler.High.Provenance
import Decompiler.High.Selector
import Decompiler.High.Layouts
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

private def version (p : Reading.Profile) := Json.mkObj [
  ("schema","evm-decompiler-artifact"),("producer","lean-evm-decompiler"),
  ("language","a2d5b7b6a9ae8a824dc66bc31f1dab4834099c1c"),("base","ce2d4d9e219373569a8ac1e7ca5e4c9ef2b7cfbd"),
  ("ir","4a7d17c10486915f75962387745d190f0db76bca"),("model","2f8714d6ba960a3de67720019b54513f5bc1a2e3"),
  ("fork","Osaka"),("profile",toJson p.name),
  ("entryGasLimitExclusive",toJson (p.gasLimit.map Nat.repr)),
  ("memoryEndLimitExclusive",toJson ((Entry.memoryEndLimit p).map Nat.repr)),
  ("generation","fullTrace/dispatcher/default")]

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

private def fixedPrefix (p : Reading.Profile) (rows : List Row) (out : Output) : Array Json := Id.run do
  let mut result := #[]
  let mut pos := (EvmLang.High.headerFor (Entry.policy p) ++ "\n@gas(").utf8ByteSize
  for r in rows, step in [:rows.length] do
    -- The grammar separates adjacent fixed charges by a comma and a space.
    let past := pos + r.cost.repr.utf8ByteSize
    result := result.push (location step "resource" "direct" pos past 0 out.reading.utf8ByteSize
      [siteOrigin r "gas-checkpoint"])
    pos := past + 2
  return result

private def mapping (p : Reading.Profile) (src : ByteArray) (rows : List Row) (out : Output) : Array Json := Id.run do
  let mut result := fixedPrefix p rows out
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
private def branching (p : Reading.Profile) (src : ByteArray) (out : Output) (q : Dispatcher.Guard)
    (yes no : List Row) : String × List Row × Array Json := Id.run do
  let mut pc := 0
  let mut sites : Array Row := #[]
  for w in [q.free.width+1,2,1,2,1,1,q.dest.width+1,1], cost in Dispatcher.schedule do
    sites := sites.push ⟨pc,w,(src[pc]?.getD 0).toNat,cost⟩
    pc := pc+w
  let rows := sites.toList
  let mut links := fixedPrefix p (rows.take 4) out
  for (path,step,parts) in [([0,0,0],7,rows.drop 3),
      ([0,0,1,0],7 + yes.length,yes),([0,0,2,0],7 + yes.length + no.length,no)] do
    let origins := parts.map (fun r => siteOrigin r "operation")
    if let some loc := node out path step "statement" "conservative" origins then
      links := links.push loc
  return ("guard",rows ++ yes ++ no,links)

/-- Both projections enumerate spans in postorder. Keep one subtree for
    each completed child, so a move to the next expression visits just its
    immediate children, without hashing or copying every ancestor. -/
private inductive SpanIndex where
  | missing
  | node (formal reading : EvmLang.High.Span) (children : List SpanIndex)

/-- Enumerate node arities in exactly the same postorder as the two
    projections. Traversing a shared reverse path for its length at every
    occurrence would be quadratic on a long chain of bindings. The shape
    comes from the checked syntax, independent of equal or empty spans. -/
private def arities (tail : List Nat) : EvmLang.High.Expr → List Nat
  | .literal _ | .var _ | .buffer | .nextIter => 0::tail
  | .assign _ v | .setBuffer v | .loop _ v | .meter _ v | .exitLoop v => arities (1::tail) v
  | .bind _ _ a b | .seq a b | .andThen a b | .orElse a b | .whileDo a b
  | .forIn _ a b | .builder _ a b => arities (arities (2::tail) b) a
  | .branch c a b => arities (arities (arities (3::tail) b) a) c
  | .tuple xs | .invoke _ xs | .apply _ _ xs => arguments (xs.length::tail) xs
where
  arguments (acc : List Nat) : List EvmLang.High.Expr → List Nat
    | [] => acc
    | e::es => arities (arguments acc es) e

private def collectChildren (acc : List SpanIndex) :
    Nat → List SpanIndex → List SpanIndex × List SpanIndex
  | n+1, tree::rest => collectChildren (tree::acc) n rest
  | _, rest => (acc,rest)

private def spanIndex (doc : EvmLang.High.Document) (out : Output) : SpanIndex := Id.run do
  let mut stack := []
  let kinds := doc.functions.foldr (fun f acc => arities acc f.body) (arities [] doc.body)
  for a in out.formalSpans, b in out.readingSpans, n in kinds do
    let (children,rest) := collectChildren [] n stack
    stack := SpanIndex.node a b children::rest
  return stack.headD .missing

private def SpanIndex.child : SpanIndex → Nat → SpanIndex
  | .node _ _ children, i => children[i]?.getD .missing
  | .missing, _ => .missing

private def SpanIndex.down (index : SpanIndex) (steps : List Nat) : SpanIndex :=
  steps.foldl SpanIndex.child index

private def mappedNode (index : SpanIndex) (step : Nat) (role precision : String)
    (origins : List Origin) : Option Json := do
  let .node a b _ := index | none
  return location step role precision a.first a.past b.first b.past origins

private def fixedCharge (index : SpanIndex) (step : Nat) (r : Row) : Option Json := do
  let .node formal reading _ := index | none
  let first := formal.first+5
  return location step "resource" "direct" first (first+r.cost.repr.utf8ByteSize) reading.first reading.past
    [siteOrigin r "gas-checkpoint"]

private def immutableCharge (index : SpanIndex) (step : Nat) (r : Row) : Option Json := do
  let .node formal reading _ := index | none
  let .node inner _ _ := index.child 0 | none
  return location step "resource" "direct" (formal.first+5) (inner.first-2) reading.first reading.past
    [siteOrigin r "gas-checkpoint"]

/-- A deferred write keeps its checkpoint. Its visible value is the
    corresponding component of the next image or the merged exit bytes.
    Rows remain in source order, even when writes are overwritten. -/
private def immutableSites (path operand : SpanIndex) (rows : Array Row) (links : Array Json)
    (pending : List (Nat × Row)) (sites : List Flow.Immutable.Site) : Array Row × Array Json :=
  match sites with
  | [] => (rows,links)
  | .charge atOperand delayed r::tail =>
    let meter := if atOperand then operand else path
    let link := if delayed then none else immutableCharge meter rows.size r
    let writes := if delayed then (rows.size,r)::pending else pending
    let links := link.elim links links.push
    if atOperand then immutableSites path (operand.child 0) (rows.push r) links writes tail
    else
      let next := path.child 0
      immutableSites next (next.child 0) (rows.push r) links writes tail
  | .image::tail =>
    let (_,links) := pending.foldl (fun (index,ls) (step,r) =>
      let part := mappedNode (index.child 2) step "value" "direct" [siteOrigin r "byte-writer"]
      (index.child 0,part.elim ls ls.push)) (operand,links)
    let next := path.child 1
    immutableSites next (next.child 0) rows links [] tail
  | .value r::tail =>
    let direct := mappedNode (operand.child 0) rows.size "value" "direct" [siteOrigin r "operation"]
    let next := path.child 1
    immutableSites next (next.child 0) (rows.push r) (direct.elim links links.push) pending tail
  | .terminal r::_ =>
    let action := path.child 0
    let links := pending.foldl (fun ls (step,w) =>
      let merged := mappedNode (action.child 0) step "value" "conservative" [siteOrigin w "byte-writer"]
      merged.elim ls ls.push) links
    let direct := mappedNode action rows.size "statement" "direct" [siteOrigin r "operation"]
    (rows.push r,direct.elim links links.push)

/-- Each staged store has its own source checkpoint and its own word
    argument in the single commit. The intervening scalars remain separate
    bindings. Meters always wrap an operand of a binding or the commit. -/
private def packedSites (path operand : SpanIndex) (rows : Array Row) (links : Array Json)
    (pending : List (Nat × Row)) (sites : List Flow.Packed.Site) :
    SpanIndex × Array Row × Array Json :=
  match sites with
  | [] =>
    let write := operand.child 0
    let (_,links) := pending.reverse.foldl (fun (i,ls) (step,r) =>
      let part := mappedNode (write.child (2*i+2)) step "value" "direct" [siteOrigin r "byte-writer"]
      (i+1,part.elim ls ls.push)) (0,links)
    (path.child 1,rows,links)
  | .charge writer r::tail =>
    let fee := immutableCharge operand rows.size r
    let writes := if writer then (rows.size,r)::pending else pending
    packedSites path (operand.child 0) (rows.push r) (fee.elim links links.push) writes tail
  | .sample r::tail =>
    let part := mappedNode operand rows.size "value" "direct" [siteOrigin r "operation"]
    let next := path.child 1
    packedSites next (next.child 0) (rows.push r) (part.elim links links.push) pending tail
  | .value r::tail =>
    let part := mappedNode (operand.child 0) rows.size "value" "direct" [siteOrigin r "operation"]
    let next := path.child 1
    packedSites next (next.child 0) (rows.push r) (part.elim links links.push) pending tail

/-- Wiring can put several nested meters around a statement's first operand.
    Advance through those meters once while retaining the statement node. -/
private def flowSites (path : SpanIndex) (rows : Array Row) (links : Array Json) (sites : Flow.SiteTree)
    (operand : SpanIndex := path.child 0) : Array Row × Array Json :=
  match sites with
  | .returnedWords | .leftLoop | .implicitStop => (rows,links)
  | .badIf r tail =>
    let condition := mappedNode (path.child 0) rows.size "statement" "direct" [siteOrigin r "operation"]
    flowSites (path.down [2,0]) (rows.push r) (condition.elim links links.push) tail
  | .outerExit t => flowSites (path.child 0) rows links t
  | .shared first tail =>
    let (rows,links) := flowSites operand rows links first
    flowSites (path.child 1) rows links tail
  | .loop noArgs r tail =>
    let headerPath := if noArgs then path else path.child 1
    let header := mappedNode headerPath rows.size "statement" "conservative" [siteOrigin r "loop-entry"]
    flowSites (headerPath.down [0,0,0]) (rows.push r) (header.elim links links.push) tail
  | .immutable history => immutableSites path operand rows links [] history
  | .packed history tail =>
    let (next,rows,links) := packedSites path operand rows links [] history
    flowSites next rows links tail
  | .wordResult store length addr exit =>
    let all := [store,length,addr,exit]
    let action := path.down [0,0,0]
    let origin := mappedNode action (rows.size+3) "statement" "conservative"
      ((exit :: [store,length,addr]).map (siteOrigin · "return-window"))
    let word := mappedNode (action.child 0) rows.size "value" "conservative" [siteOrigin store "word-writer"]
    let links := origin.elim links links.push
    let links := word.elim links links.push
    let sizeFee := fixedCharge (path.child 0) (rows.size+1) length
    let addrFee := fixedCharge (path.down [0,0]) (rows.size+2) addr
    let links := sizeFee.elim links links.push
    (rows++all.toArray,addrFee.elim links links.push)
  | .terminal r =>
    let direct := mappedNode path rows.size "statement" "direct" [siteOrigin r "operation"]
    (rows.push r,direct.elim links links.push)
  | .wire atOperand r tail =>
    let meter := if atOperand then operand else path
    let link := fixedCharge meter rows.size r
    let rows := rows.push r
    let links := link.elim links links.push
    if atOperand then flowSites path rows links tail (operand.child 0)
    else flowSites (path.child 0) rows links tail
  | .bind r tail =>
    let direct := mappedNode operand rows.size "value" "direct" [siteOrigin r "operation"]
    flowSites (path.child 1) (rows.push r) (direct.elim links links.push) tail
  | .buffer r tail =>
    let assignment := mappedNode (operand.child 0) rows.size "statement" "direct" [siteOrigin r "operation"]
    flowSites (path.child 1) (rows.push r) (assignment.elim links links.push) tail
  | .calculate r tail =>
    let direct := mappedNode (operand.child 0) rows.size "value" "direct" [siteOrigin r "operation"]
    flowSites (path.child 1) (rows.push r) (direct.elim links links.push) tail
  | .decoded leading r tail =>
    let (node,rows,links) := leading.foldl (fun (node,rows,links) op =>
      let cost := fixedCharge node rows.size op
      (node.child 0,rows.push op,cost.elim links links.push)) (operand,rows,links)
    let origins := siteOrigin r "operation" :: leading.map (siteOrigin · "operation")
    let value := mappedNode (node.child 0) rows.size "value" "direct" origins
    flowSites (path.child 1) (rows.push r) (value.elim links links.push) tail
  | .message r tail =>
    let direct := mappedNode operand rows.size "statement" "direct" [siteOrigin r "operation"]
    flowSites (path.down [1,1]) (rows.push r) (direct.elim links links.push) tail
  | .choice yes no =>
    let (rows,links) := flowSites (path.child 1) rows links yes
    flowSites (path.child 2) rows links no
  | .branch leading r yes no =>
    let (node,rows,links) := leading.foldl (fun (node,rows,links) op =>
      let cost := fixedCharge node rows.size op
      (node.child 0,rows.push op,cost.elim links links.push)) (path,rows,links)
    -- The comparison and any inversions produce the visible predicate.
    -- The last leading row only pushes the destination.
    let origins := siteOrigin r "operation" :: leading.dropLast.map (siteOrigin · "operation")
    let condition := mappedNode (node.down [0,0]) rows.size "statement" "direct" origins
    let (rows,links) := flowSites (node.down [0,1]) (rows.push r) (condition.elim links links.push) yes
    flowSites (node.down [0,2]) rows links no

/-- A lower bound on cost can rule out a successful continuation. This is
    an occurrence in the document, with no assertion it is ever reached.
    Dynamic offsets and lengths receive no static diagnosis. -/
private def checkRange (p : Reading.Profile) (pos : SpanIndex) (i : Nat)
    (off len : EvmLang.High.Operand) (out : Array Json) : Array Json := Id.run do
  let .const x := off | return out
  let .const n := len | return out
  if !Entry.excluded p x n then return out
  let .node formal reading _ := pos | return out
  return out.push <| Json.mkObj [
    ("offset",toJson x.repr),("size",toJson n.repr),("charge",toJson i),
    ("start",toJson formal.first),("readingStart",toJson reading.first)]

private def checkFee (p : Reading.Profile) (pos : SpanIndex) (out : Array Json) :
    EvmLang.High.Fee × Nat → Array Json
  | (.memory _ a n _,i) | (.returnRange _ a _ n _,i) | (.accountRange _ _ a n _,i) =>
    checkRange p pos i a n out
  | (.ranges _ a b n _,i) => checkRange p pos i b n (checkRange p pos i a n out)
  | _ => out

private def excludedAccesses (p : Reading.Profile) (pos : SpanIndex) (out : Array Json) :
    EvmLang.High.Expr → Array Json
  | .meter fees e => excludedAccesses p (pos.child 0) (fees.zipIdx.foldl (checkFee p pos) out) e
  | .setBuffer e | .assign _ e | .loop _ e | .exitLoop e => excludedAccesses p (pos.child 0) out e
  | .bind _ _ a b | .seq a b | .andThen a b | .orElse a b | .whileDo a b
  | .forIn _ a b | .builder _ a b =>
    excludedAccesses p (pos.child 1) (excludedAccesses p (pos.child 0) out a) b
  | .branch c a b =>
    excludedAccesses p (pos.child 2) (excludedAccesses p (pos.child 1)
      (excludedAccesses p (pos.child 0) out c) a) b
  | .tuple xs | .apply _ _ xs | .invoke _ xs => visitArgs xs 0 out
  | .literal _ | .var _ | .buffer | .nextIter => out
where
  visitArgs : List EvmLang.High.Expr → Nat → Array Json → Array Json
    | [], _, acc => acc
    | x::xs, i, acc => visitArgs xs (i+1) (excludedAccesses p (pos.child i) acc x)

private def traceData (p : Reading.Profile) (src : ByteArray) (out : Output)
    (plan : Option Plan) : String × List Row × Array Json × Json × Array Json :=
  match DecompilerBase.Formal.analyze src with
  | .ok a => ("linear",a.rows,mapping p src a.rows out,Json.arr #[],#[])
  | .error _ =>
    match Dispatcher.recognize src, Dispatcher.rows? src with
    | some q, some (yes,no) =>
      let (kind,rows,links) := branching p src out q yes no
      (kind,rows,links,Json.arr #[],#[])
    | _, _ =>
      match Dispatcher.entryRows? src with
      | some rows => ("linear",rows,mapping p src rows out,Json.arr #[],#[])
      | none =>
        match plan with
        | some ⟨e, some sites⟩ =>
          let index := spanIndex e.document out
          let (rows,links) := flowSites index #[] #[] sites
          let layouts := Layouts.analyzeWithSpans e.document out.formalSpans out.readingSpans
          let issues := if p == .evm64 then excludedAccesses p index #[] e.document.body else #[]
          ("structured",rows.toList,links,layouts,issues)
        | _ => ("unavailable",[],#[],Json.arr #[],#[])

private def formalJson (p : Reading.Profile) (src : ByteArray) (out : Output) (plan : Option Plan) :
    Json × Json × Json :=
  let (kind,rows,links,layouts,issues) := traceData p src out plan
  let version := version p
  (Json.mkObj [("status","certified"),("text",toJson out.text),("reading",toJson out.reading),
    ("certificate",Json.mkObj [("source",toJson (rawHex src)),("kind",toJson kind),
      ("profile",version.getObjValD "profile"),("fork",version.getObjValD "fork"),
      ("excludedAccesses",Json.arr issues),("model",version.getObjValD "model"),("rows",toJson (rows.map rowJson))])],Json.arr links,layouts)

/-- Export the exact checked projections. Navigation can be independently
    replayed, and has no role in authorizing a successful result. -/
def artifactWith (p : Reading.Profile) (source : ByteArray) : Json := Id.run do
  -- The HIR image and disassembly depend only on source bytes. Their
  -- construction overlaps the structured proof search, without sharing
  -- mutable caches or changing either result.
  let image := Task.spawn fun _ =>
    let hir := (recoverProgram source).toHIR
    (hirImage hir,toJson (disassembly hir.source))
  let plan := prepare p source
  let program := Publication.output (fun _ => plan.map Plan.evidence) source
  let (high,locations,layouts) := match program with
    | .error err => (diagnostic source err,Json.arr #[],Json.arr #[])
    | .ok out => formalJson p source out plan.toOption
  return Json.mkObj [("versions",version p),("source",toJson (rawHex source)),
    ("sourceKeccak256",toJson (rawHex (Crypto.Keccak.hash source))),("formal",high),
    ("hir",image.get.1),("disassembly",image.get.2),("mapping",locations),
    ("layouts",layouts)]

def artifact := artifactWith .evm64

theorem artifactWith_correct (p : Reading.Profile) :
    DecompilerBase.Structured.WireCorrect (generateWith p) (artifactWith p) := by
  intro src
  dsimp only
  have actual : Publication.output (fun _ => (prepare p src).map Plan.evidence) src =
      (generateWith p src).high := rfl
  cases h : (generateWith p src).high with
  | error err =>
    simp only [artifactWith,Id.run,actual,h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | ok out =>
    simp only [artifactWith,Id.run,actual,h]
    exact ⟨rfl,rfl,rfl,rfl,generatedWith h⟩

theorem artifact_correct : DecompilerBase.Structured.WireCorrect generate artifact :=
  artifactWith_correct .evm64

private def field {α : Type} [FromJson α] (j : Json) (name : String) : Except String α := do
  fromJson? (← j.getObjVal? name)

def verifyArtifact (input : Json) (expectedSource : Option ByteArray := none) : Except String (Bool × Json) := do
  let raw ← source? (← field input "source")
  let name := ((input.getObjValD "versions").getObjValAs? String "profile").toOption
  let p := (name.bind Reading.Profile.parse).getD .evm64
  let original := artifactWith p raw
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
  -- Layouts are independently reproducible evidence. A type candidate
  -- cannot authorize the text, but editing it must invalidate the packet.
  let layouts := identity && behavior && same "layouts"
  let ok := origins && layouts && input == original
  let mismatches := (["versions","source","sourceKeccak256","hir","formal","disassembly","mapping","layouts"] : List String).filter (fun k => !same k)
  let detail := if ok then mismatches else if !identity && mismatches.isEmpty then ["expected source"]
                else if mismatches.isEmpty then ["envelope"] else mismatches
  return (ok,Json.mkObj [("ok",toJson ok),("identity",toJson identity),("hir",toJson hir),
    ("wholeTextParsed",if certified then toJson parsed else Json.null),
    ("behavior",toJson (if !behavior then "rejected" else if certified then "certified" else "hir-only")),
    ("mapping",toJson (if !origins then "rejected" else if certified then "replayed" else "unavailable")),
    ("layouts",toJson (if !layouts then "rejected" else if certified then "replayed" else "unavailable")),
    ("mismatches",toJson detail)])

end Decompiler.High
