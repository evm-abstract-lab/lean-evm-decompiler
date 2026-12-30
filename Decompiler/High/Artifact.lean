import Decompiler.High.Records
import Decompiler.High.CallPositions
import Decompiler.High.InstructionImages
import Decompiler.High
import Decompiler.High.Provenance
import Decompiler.High.Selector
import Decompiler.High.Layouts
import Decompiler.High.RuntimeInput
import Decompiler.Opcode
import Lean.Data.Json

namespace Decompiler.High

open Lean EvmSemantics
abbrev Row := DecompilerBase.Formal.Row
abbrev Output := DecompilerBase.Structured.Output

def rawHex (bytes : ByteArray) : String := "0x" ++ Hex.bytesToHex bytes

private def hexDigit (n : Nat) :=
  if n < 10 then Char.ofNat (n + '0'.toNat) else Char.ofNat (n - 10 + 'a'.toNat)

/-- One step of the reference encoder. Its final array and character
    list are needed only in the proof of the string fold below. -/
private def collectHex (acc : Array Char) (b : UInt8) :=
  (acc.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))

@[inline] private def appendHex (s : String) (b : UInt8) :=
  (s.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))

private theorem appendHex_eq (xs : List UInt8) (acc : Array Char) :
    xs.foldl appendHex ("0x" ++ String.ofList acc.toList) =
      "0x" ++ String.ofList (xs.foldl collectHex acc).toList := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,← ih]
    simp [appendHex,collectHex,String.push_eq_append,-String.append_singleton,String.append_assoc]

private def listHex (xs : List UInt8) := xs.foldl appendHex "0x"

private theorem listHex_exact (xs : List UInt8) :
    listHex xs = "0x" ++ String.ofList (xs.foldl collectHex #[]).toList := by
  simpa [listHex] using appendHex_eq xs #[]

private theorem listHex_eq (xs : List UInt8) : listHex xs = hex xs := by
  rw [listHex_exact,hex,Hex.bytesToHex,Proof.Memory.list_eq]
  rfl

private def encodedHex (bytes : ByteArray) := listHex bytes.toList

@[csimp] private theorem rawHex_eq : rawHex = encodedHex := by
  funext bytes
  rw [encodedHex,listHex_exact]
  rfl

private def opcodeFields (i : Instr) :=
  (toJson (instrName i), toJson (hex i.encode), toJson (hex i.immediate))

/-- Share name, encoding and immediate only when the entire instruction
    is determined by its byte. A truncated PUSH with no data is included.
    PC and end offset are still computed separately at every occurrence. -/
private def singleByteFields := Array.ofFn fun b : Fin 256 =>
  Thunk.mk fun _ => opcodeFields ⟨UInt8.ofNat b.val,[]⟩

@[inline] private def cachedFields : Instr → Json × Json × Json
  | ⟨b,[]⟩ => (singleByteFields[b.toNat]'(by simpa [singleByteFields] using b.toNat_lt)).get
  | i => (toJson (instrName i), toJson (listHex i.encode), toJson (listHex i.immediate))

@[csimp] private theorem opcodeFields_eq : opcodeFields = cachedFields := by
  funext i
  rcases i with ⟨b, _ | ⟨x,xs⟩⟩
  · simp [cachedFields,singleByteFields,Thunk.get]
  · simp only [cachedFields,listHex_eq,opcodeFields]

def source? (s : String) : Except String ByteArray := do
  unless s.startsWith "0x" do throw "source requires a 0x prefix"
  let digits := (s.drop 2).toString
  unless digits.length%2 == 0 && digits.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "source requires lowercase hex and complete bytes"
  return Hex.hexToBytes digits

private def version (p : Reading.Profile) := Json.mkObj [
  ("schema","evm-decompiler-artifact"),("producer","lean-evm-decompiler"),
  ("language","050fb3ef0174407a33b3856eabb0d8e1a8663f04"),("base","8746fcbd7f7506ef710d729a4108df5e3eca828e"),
  ("ir","b01661c96ce6e6e40f2b9e16305f0d4a98c8ac69"),("model","65cdf23fd6287db4f0b8d6bcac3b6d6e0994d90c"),
  ("fork","Osaka"),("profile",toJson p.name),
  ("entryGasLimitExclusive",toJson (p.gasLimit.map Nat.repr)),
  ("memoryEndLimitExclusive",toJson ((Entry.memoryEndLimit p).map Nat.repr)),
  ("generation","fullTrace/dispatcher/default")]

private def rowJson (r : Row) :=
  Records.checkpoint (toJson r.pc) (toJson r.width) (toJson r.opcode) (toJson r.cost)

/-- Store each field of the actual public HIR in a replay image.
    Executable templates are byte-indexed (even inside a PUSH); physical
    disassembly is a separate section. Proof fields erase at runtime. -/
private def hirImage (h : HIR.Program) := Json.mkObj [
  ("source",toJson (rawHex h.source)),("fork",toJson (reprStr h.executable.fork)),
  ("destinations",toJson h.code.targets.pcs),("padding",toJson h.code.padding),
  ("statements",toJson (InstructionImages.renderAll h.source h.executable.statements)),
  ("layout",toJson (reprStr h.layout)),("layoutRecovered",toJson h.layoutRecovered),
  ("sourceSSA",toJson (h.sourceSSA.map fun line => Records.item (toJson line.pc) (toJson (reprStr line))))]

private def disassembly (source : ByteArray) : Array Json := Id.run do
  let mut pc := 0
  let mut rows := #[]
  for op in decode source.data.toList do
    let (name,code,data) := opcodeFields op
    let past := pc+op.size
    rows := rows.push (Records.opcode (toJson pc) (toJson past) name code data)
    pc := past
  return rows

open Provenance

private def location (step : Nat) (role precision : String)
    (first past readingFirst readingPast : Nat) (origins : List Origin) : Json :=
  let image := origins.map fun o =>
    let pc := toJson o.pc
    Records.origin pc pc (toJson o.first) (toJson o.past) (toJson o.kind)
  Records.site (toJson s!"{step}.{role}") (toJson step) (toJson role) (toJson precision)
    (toJson first) (toJson past) (toJson readingFirst) (toJson readingPast) (toJson image)

/-- Resolve a node twice by its AST path. Removing a meter can change both
    offsets, and repeated subexpressions can have identical spelling. -/
private def node (out : Output) (path : List Nat) (step : Nat) (role precision : String)
    (origins : List Origin) : Option Json := do
  let a ← out.formalSpans.find? (·.path == path)
  let b ← out.readingSpans.find? (·.path == path)
  return location step role precision a.first a.past b.first b.past origins

private def pricePrefix (p : Reading.Profile) (rows : List Row) (out : Output) : Array Json := Id.run do
  let mut result := #[]
  let bytes := out.text.toUTF8
  let mut pos := (EvmLang.High.headerFor (Entry.policy p) ++ "\n@gas(").utf8ByteSize
  for r in rows, step in [:rows.length] do
    -- A closed range charge occupies one whole token, even if the
    -- row also gives the concrete price paid at this step.
    let past := if bytes[pos]?.any (fun c => 0x30 ≤ c && c ≤ 0x39) then
        pos + r.cost.repr.utf8ByteSize
      else Positions.dynamicEnd bytes pos bytes.size
    result := result.push (location step "resource" "direct" pos past 0 out.reading.utf8ByteSize
      [siteOrigin r "gas-checkpoint"])
    pos := past + 2
  return result

private def mapping (p : Reading.Profile) (src : ByteArray) (rows : List Row) (out : Output) : Array Json := Id.run do
  let mut result := pricePrefix p rows out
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
  let mut links := pricePrefix p (rows.take 4) out
  for (path,step,parts) in [([0,0,0],7,rows.drop 3),
      ([0,0,1,0],7 + yes.length,yes),([0,0,2,0],7 + yes.length + no.length,no)] do
    let origins := parts.map (fun r => siteOrigin r "operation")
    if let some loc := node out path step "statement" "conservative" origins then
      links := links.push loc
  return ("guard",rows ++ yes ++ no,links)

open Positions

private def mappedNode (index : SpanIndex) (step : Nat) (role precision : String)
    (origins : List Origin) : Option Json := do
  let (a,b) ← firstSpan index
  return location step role precision a.first a.past b.first b.past origins

private def fixedCharge (index : SpanIndex) (step : Nat) (r : Row) : Option Json := do
  if let .price _ reading first past _ := index then
    return location step "resource" "direct" first past reading.first reading.past
      [siteOrigin r "gas-checkpoint"]
  let .node formal reading _ := index | none
  let first := formal.first+5
  return location step "resource" "direct" first (first+r.cost.repr.utf8ByteSize) reading.first reading.past
    [siteOrigin r "gas-checkpoint"]

private def immutableCharge (index : SpanIndex) (step : Nat) (r : Row) : Option Json := do
  if let .price .. := index then return ← fixedCharge index step r
  let .node formal reading _ := index | none
  let (inner,_) ← firstSpan (index.child 0)
  return location step "resource" "direct" (formal.first+5) (inner.first-2) reading.first reading.past
    [siteOrigin r "gas-checkpoint"]

private structure RegionSite where
  tag : Nat
  pc : Nat
  step : Nat
  body : Option Positions.Pair
  kept : Option Nat

/-- An explicit charge on an operation that retained its value or write.
    The candidate refers to a single occurrence, even when many callers
    reuse the same source instruction. -/
private structure ChargeSite where
  index : Nat
  step : Nat
  meter : Nat
  first : Nat
  past : Nat
  readingFirst : Nat
  readingPast : Nat

private abbrev ChargeSites := Std.HashMap Nat ChargeSite

open private EvmLang.High.fee EvmLang.High.readFee EvmLang.High.tokenize from EvmLang.Codec

private def wordOperand : EvmLang.High.Operand → Bool
  | .const n => n < EvmSemantics.UInt256.size
  | .var _ => true

private def memoryFee (r : Row) : EvmLang.High.Fee → Bool
  | .memory base offset size rate =>
    r.width == 1 && r.cost == base && wordOperand offset &&
      match r.opcode with
      | 0x20 => base == 30 && rate == 6 && wordOperand size
      | 0x51 | 0x52 => base == 3 && rate == 0 && size == .const 32
      | 0x53 => base == 3 && rate == 0 && size == .const 1
      | _ => false
  | _ => false

/-- The ordinary syntax index supplies the exact token. Validate that
    token with the fixed codec before creating a supplementary link.
    No scan for matching prices across neighboring statements. -/
private def ChargeSite.checked (c : ChargeSite) (r : Row) (text : ByteArray) :
    Option {fee : EvmLang.High.Fee // memoryFee r fee = true ∧
      (EvmLang.High.fee fee).toUTF8 = text.extract c.first c.past} := do
  guard (c.first < c.past && c.past ≤ text.size && c.readingFirst < c.readingPast &&
    c.meter+5 ≤ c.first && text.extract c.meter (c.meter+5) == "@gas(".toUTF8)
  let token ← String.fromUTF8? (text.extract c.first c.past)
  let (fee,[]) ← EvmLang.High.readFee (EvmLang.High.tokenize token) | none
  if ok : memoryFee r fee = true ∧ (EvmLang.High.fee fee).toUTF8 = text.extract c.first c.past then
    return ⟨fee,ok⟩
  none

private def resourcePC (rows : Array Row) (loc : Json) : Option Nat := do
  guard (loc.getObjValD "role" == .str "resource")
  let step ← (loc.getObjValD "step").getNat?.toOption
  return (← rows[step]?).pc

private def uncovered (rows : Array Row) (prior : Array Json) (sites : ChargeSites) : ChargeSites :=
  prior.foldl (init := sites) fun todo loc => match resourcePC rows loc with
    | some pc => todo.erase pc
    | none => todo

/-- A later occurrence can already pay for a physical instruction.
    Keep the proposed occurrence exactly when the original document has
    no price for that PC, regardless of traversal order. -/
private theorem uncovered_eq (rows : Array Row) (prior : Array Json) (sites : ChargeSites) (pc : Nat) :
    (uncovered rows prior sites)[pc]? =
      if prior.toList.any (fun loc => resourcePC rows loc == some pc) then none else sites[pc]? := by
  rw [uncovered,← Array.foldl_toList]
  induction prior.toList generalizing sites with
  | nil => rfl
  | cons loc rest ih =>
    rw [List.foldl_cons,ih,List.any_cons]
    cases hit : resourcePC rows loc with
    | none => simp
    | some q =>
      by_cases same : q = pc
      · subst q; simp
      · simp [Std.HashMap.getElem?_erase,same]

private def additional (rows : Array Row) (prior : Array Json) (text : ByteArray)
    (sites : ChargeSites) :
    List (Nat × Json) :=
  (sites.toList.filterMap fun (pc,c) => do
    let r ← rows[c.step]?
    let owner ← prior[c.index]?
    let role := if r.opcode == 0x52 || r.opcode == 0x53 then "statement" else "value"
    guard (r.pc == pc && owner.getObjValD "step" == toJson c.step &&
      owner.getObjValD "role" == .str role && owner.getObjValD "precision" == .str "direct")
    let _ ← c.checked r text
    return (c.index,location c.step "resource" "direct" c.first c.past c.readingFirst c.readingPast
      [siteOrigin r "gas-checkpoint"])).mergeSort (fun a b => a.1 ≤ b.1)

private structure ChargeMerge where
  done : Array Json
  left : List (Nat × Json)
  index : Nat

private def insertAfter (s : ChargeMerge) (entry : Json) : ChargeMerge :=
  let out := s.done.push entry
  match s.left with
  | (index,extra)::rest =>
    if s.index == index then ⟨out.push extra,rest,s.index+1⟩
    else ⟨out,s.left,s.index+1⟩
  | [] => ⟨out,[],s.index+1⟩

private def includePrices (prior : Array Json) (more : List (Nat × Json)) : Array Json :=
  if more.isEmpty then prior
  else (prior.foldl insertAfter ⟨Array.emptyWithCapacity (prior.size + more.length),more,0⟩).done

/-- The new price follows its own visible operation. Existing anchors
    retain their JSON, multiplicities and relative order. -/
private theorem includePrices_keeps (prior : Array Json) (more : List (Nat × Json)) :
    prior.toList.Sublist (includePrices prior more).toList := by
  unfold includePrices
  split
  · exact List.Sublist.refl _
  let init : ChargeMerge := ⟨Array.emptyWithCapacity (prior.size + more.length),more,0⟩
  have ordered : (prior.toList.take prior.size).Sublist (prior.foldl insertAfter init).done.toList := by
    refine Array.foldl_induction (as := prior) (init := init) (f := insertAfter)
      (fun i s => (prior.toList.take i).Sublist s.done.toList) (by simp) ?_
    intro i s ih
    rw [List.take_succ_eq_append_getElem (by simp),Array.getElem_toList]
    have kept := ih.append_right [prior[i]]
    unfold insertAfter
    split
    · split
      · simp only [Array.toList_push]
        exact kept.trans (List.sublist_append_left _ _)
      · simpa using kept
    · simpa using kept
  rw [List.take_of_length_le (by simp)] at ordered
  exact ordered

private structure SiteMaps where
  sites : Option ChargeSites := none
  links : Array Json := #[]
  masks : Layouts.Masks := {}
  regions : Array RegionSite := #[]
  jumps : Array (Nat × Nat × Positions.Pair) := #[]

private def SiteMaps.push (a : SiteMaps) (loc : Json) : SiteMaps :=
  {a with links := a.links.push loc}

/-- Keep one candidate per physical instruction. Existing prices on
    moved values, deferred writes and later calls take priority. -/
private def SiteMaps.nominate (a : SiteMaps) (operand : SpanIndex) (step : Nat) (r : Row) :
    SiteMaps := Id.run do
  let some sites := a.sites | return a
  unless r.opcode == 0x20 || r.opcode == 0x51 || r.opcode == 0x52 || r.opcode == 0x53 do return a
  let .price f reading first past next := operand | return a
  if next matches .moved _ then return a
  let c := ChargeSite.mk a.links.size step f.first first past reading.first reading.past
  return {a with sites := some (sites.insertIfNew r.pc c)}

private def SiteMaps.completed (maps : SiteMaps) (rows : Array Row) (text : String) : Array Json :=
  match maps.sites with
  | none => maps.links
  | some sites =>
    if sites.isEmpty || maps.regions.isEmpty then maps.links
    else includePrices maps.links (additional rows maps.links text.toUTF8 (uncovered rows maps.links sites))

/-- A substituted scalar is mapped at its actual use. If the result
    was dead, only its original charge remains. Retain both locations
    for a live moved word, even when its consumer is several lines later. -/
private def SiteMaps.value (a : SiteMaps) (operand : SpanIndex) (step : Nat) (r : Row)
    (origins : List Origin) (immediate := false) : SiteMaps :=
  let (links,atValue) := match operand.child 0 with
    | .moved use => ((immutableCharge operand step r).elim a a.push,use)
    | other => (if immediate then (fixedCharge operand step r).elim a a.push else a,other)
  -- For a by-value LOG the amount and cursor may have disappeared.
  -- Keep the contributing source row, without asserting that the
  -- payload is a literal rendering of either former coordinate.
  match atValue with
  | .window .. => (mappedNode atValue step "value" "conservative" origins).elim links links.push
  | _ =>
    match mappedNode atValue step "value" "direct" origins with
    | some value => (links.nominate operand step r).push value
    | none => links

/-- Native reads originally implement their own gas test. If a repeat
    was forwarded, the explicit price owns the operation even when no
    use of its returned word survives. -/
private def SiteMaps.sample (a : SiteMaps) (operand : SpanIndex) (step : Nat) (r : Row) : SiteMaps :=
  let origins := [siteOrigin r "operation"]
  match operand with
  | .price _ _ _ _ (.moved _) => a.value operand step r origins
  | _ => (mappedNode operand step "value" "direct" origins).elim a a.push

private def SiteMaps.note (a : SiteMaps) (meter : SpanIndex) (mask : Option (Nat × Nat)) : SiteMaps :=
  match mask, meter with
  | some info, .node loc .. | some info, .price loc .. =>
    let k := loc.reversePath
    {a with masks := a.masks.insert k (info :: a.masks.getD k [])}
  | _,_ => a

/-- A deferred write keeps its checkpoint. Its visible value is the
    corresponding component of the next image or the merged exit bytes.
    Rows remain in source order, even when writes are overwritten. -/
private def immutableSites (path operand : SpanIndex) (rows : Array Row) (links : SiteMaps)
    (pending : List (Nat × Row)) (sites : List Flow.Immutable.Site) : Array Row × SiteMaps :=
  match sites with
  | [] => (rows,links)
  | .charge atOperand delayed r::tail =>
    let meter := if atOperand then operand else path
    let link := immutableCharge meter rows.size r
    let writes := if delayed then (rows.size,r)::pending else pending
    let links := link.elim links links.push
    if atOperand then immutableSites path (operand.child 0) (rows.push r) links writes tail
    else
      let next := path.child 0
      immutableSites next (next.child 0) (rows.push r) links writes tail
  | .derived::tail =>
    -- The length derived from the paid cursor delta has no source row.
    let next := path.child 1
    immutableSites next (next.child 0) rows links pending tail
  | .image::tail =>
    let (_,links) := pending.foldl (fun (index,ls) (step,r) =>
      let part := mappedNode (index.child 2) step "value" "direct" [siteOrigin r "byte-writer"]
      (index.child 0,part.elim ls ls.push)) (operand,links)
    let next := path.child 1
    immutableSites next (next.child 0) rows links [] tail
  | .value r::tail =>
    let links := links.value operand rows.size r [siteOrigin r "operation"]
    let next := path.child 1
    immutableSites next (next.child 0) (rows.push r) links pending tail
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
private def packedSites (path operand : SpanIndex) (rows : Array Row) (links : SiteMaps)
    (pending : List (Nat × Row)) (sites : List Flow.Packed.Site) :
    SpanIndex × Array Row × SiteMaps :=
  match sites with
  | [] =>
    let write := operand.child 0
    let (_,links) := pending.reverse.foldl (fun (i,ls) (step,r) =>
      let origin := [siteOrigin r "byte-writer"]
      let part := mappedNode (write.child (2*i+2)) step "value" "direct" origin
      -- A constant image can replace the overlay of a single writer.
      -- It includes the padding. An erased commit has no surviving RHS.
      let part := part <|> match pending with
        | [_] => mappedNode write step "value" "conservative" origin
        | _ => none
      (i+1,part.elim ls ls.push)) (0,links)
    (path.child 1,rows,links)
  | .charge writer r mask::tail =>
    let links := links.note operand mask
    let fee := immutableCharge operand rows.size r
    let writes := if writer then (rows.size,r)::pending else pending
    packedSites path (operand.child 0) (rows.push r) (fee.elim links links.push) writes tail
  | .sample r::tail =>
    let seen := links.sample operand rows.size r
    let next := path.child 1
    packedSites next (next.child 0) (rows.push r) seen pending tail
  | .update r::tail =>
    let part := mappedNode operand rows.size "statement" "direct" [siteOrigin r "operation"]
    let next := path.child 1
    packedSites next (next.child 0) (rows.push r) (part.elim links links.push) pending tail
  | .intermediate r::tail =>
    -- These writes supplied the first key. They have their own price
    -- positions, but no longer appear in the final buffer assignment.
    let digest := match operand.child 0 with
      | .moved use => use
      | other => other
    let links := pending.foldl (fun ls (step,w) =>
      let part := mappedNode digest step "value" "conservative" [siteOrigin w "byte-writer"]
      part.elim ls ls.push) links
    let links := links.value operand rows.size r [siteOrigin r "operation"]
    let next := path.child 1
    packedSites next (next.child 0) (rows.push r) links [] tail
  | .value r::tail =>
    let links := links.value operand rows.size r [siteOrigin r "operation"]
    let next := path.child 1
    packedSites next (next.child 0) (rows.push r) links pending tail

/-- Wiring can put several nested meters around a statement's first operand.
    Advance through those meters once while retaining the statement node. -/
private def flowSites (path : SpanIndex) (rows : Array Row) (links : SiteMaps) (sites : Flow.SiteTree)
    (operand : SpanIndex := path.child 0) : Array Row × SiteMaps :=
  -- Only a proven exit can remove the entire suffix. A missing span
  -- still contributes rows and remains visible to coverage checks.
  if path matches .retired then (rows,links) else
  match sites with
  | .returnedWords | .leftLoop | .implicitStop => (rows,links)
  | .forwarded pc tag _ =>
    match firstSpan path with
    | some atUse => (rows,{links with jumps := links.jumps.push (tag,pc,atUse)})
    | none => (rows,links)
  | .badIf r tail =>
    let condition := mappedNode (path.child 0) rows.size "statement" "direct" [siteOrigin r "operation"]
    flowSites (path.down [2,0]) (rows.push r) (condition.elim links links.push) tail
  | .outerExit t => flowSites (path.child 0) rows links t
  | .shared first tail =>
    let (rows,links) := flowSites operand rows links first
    flowSites (path.child 1) rows links tail
  | .multiEntry initial branches =>
    let (rows,links) := flowSites operand rows links initial
    flowSites (path.down [1,0,0,0]) rows links branches
  | .routed r tag kept tail =>
    let site : RegionSite := ⟨tag,r.pc,rows.size,firstSpan path,kept⟩
    let links := {links with regions := links.regions.push site}
    let entry := mappedNode path rows.size "statement" "conservative" [siteOrigin r "loop-entry"]
    flowSites path (rows.push r) (entry.elim links links.push) tail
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
  | .wire atOperand r mask tail =>
    let meter := if atOperand then operand else path
    let links := links.note meter mask
    let link := if r.opcode == 0x51 then immutableCharge meter rows.size r else fixedCharge meter rows.size r
    let rows := rows.push r
    let links := link.elim links links.push
    if atOperand then flowSites path rows links tail (operand.child 0)
    else flowSites (path.child 0) rows links tail
  | .bind r tail =>
    -- Finish using the old row count before growing the checkpoint
    -- array so the native push can reuse its storage.
    let links := links.sample operand rows.size r
    flowSites (path.child 1) (rows.push r) links tail
  | .buffer r tail =>
    let links := match operand.child 0 with
      | .wordStore _ _ _ field =>
        let charge := immutableCharge operand rows.size r
        let paid := charge.elim links links.push
        let value := mappedNode field rows.size "value" "conservative" [siteOrigin r "word-writer"]
        value.elim paid paid.push
      | other =>
        let assignment := mappedNode other rows.size "statement" "direct" [siteOrigin r "operation"]
        match assignment with
        | some visible => (links.nominate operand rows.size r).push visible
        | none => (immutableCharge operand rows.size r).elim links links.push
    flowSites (path.child 1) (rows.push r) links tail
  | .calculate r tail =>
    -- A named immediate has both a literal and its original PUSH fee.
    let links := links.value operand rows.size r [siteOrigin r "operation"]
      (0x60 ≤ r.opcode && r.opcode ≤ 0x7f)
    flowSites (path.child 1) (rows.push r) links tail
  | .decoded leading r tail =>
    let (node,rows,links) := leading.foldl (fun (node,rows,links) op =>
      let cost := fixedCharge node rows.size op
      (node.child 0,rows.push op,cost.elim links links.push)) (operand,rows,links)
    let origins := siteOrigin r "operation" :: leading.map (siteOrigin · "operation")
    let links := links.value node rows.size r origins
    flowSites (path.child 1) (rows.push r) links tail
  | .firstInput r tail =>
    let direct := mappedNode (operand.child 0) rows.size "value" "direct" [siteOrigin r "operation"]
    flowSites path (rows.push r) (direct.elim links links.push) tail operand
  | .action numeric r tail =>
    let direct := mappedNode operand rows.size "statement" "direct" [siteOrigin r "operation"]
    let next := if numeric then path.down [1,1] else path.child 1
    flowSites next (rows.push r) (direct.elim links links.push) tail
  | .choice yes no =>
    let (rows,links) := flowSites (path.child 1) rows links yes
    flowSites (path.child 2) rows links no
  | .branch leading r yes no =>
    let (node,rows,links) := leading.foldl (fun (node,rows,links) op =>
      let cost := fixedCharge node rows.size op
      (node.child 0,rows.push op,cost.elim links links.push)) (path,rows,links)
    match node.child 0 with
    | .selected taken arm =>
      -- The choice is gone, its JUMPI is still charged. The rejected
      -- arm supplies neither a row nor a witness in the document.
      let charge := fixedCharge node rows.size r
      let links := charge.elim links links.push
      if taken then flowSites arm (rows.push r) links yes
      else flowSites arm (rows.push r) links no
    | test =>
      -- The comparison and any inversions produce the visible predicate.
      -- The last leading row only pushes the destination.
      let origins := siteOrigin r "operation" :: leading.dropLast.map (siteOrigin · "operation")
      let links := if test matches .replayed .. then
          (fixedCharge node rows.size r).elim links links.push
        else links
      let condition := mappedNode (test.child 0) rows.size "statement" "direct" origins
      let (rows,links) := flowSites (test.child 1) (rows.push r) (condition.elim links links.push) yes
      flowSites (test.child 2) rows links no

/-- Both native traversals retain the original step number and the
    complete mapping, including a retired subtree and any moved uses. -/
private theorem flowSites_bind (path operand : SpanIndex) (rows : Array Row)
    (links : SiteMaps) (r : Row) (tail : Flow.SiteTree) :
    flowSites path rows links (.bind r tail) operand =
      if path matches .retired then (rows,links) else
        flowSites (path.child 1) (rows.push r) (links.sample operand rows.size r) tail := by
  cases path <;> rfl

private theorem flowSites_decoded (path operand : SpanIndex) (rows : Array Row)
    (links : SiteMaps) (leading : List Row) (r : Row) (tail : Flow.SiteTree) :
    flowSites path rows links (.decoded leading r tail) operand =
      if path matches .retired then (rows,links) else
        let (node,rows,links) := leading.foldl (fun (node,rows,links) op =>
          let cost := fixedCharge node rows.size op
          (node.child 0,rows.push op,cost.elim links links.push)) (operand,rows,links)
        let origins := siteOrigin r "operation" :: leading.map (siteOrigin · "operation")
        flowSites (path.child 1) (rows.push r) (links.value node rows.size r origins) tail := by
  cases path <;> rfl

/-- A lower bound on cost can rule out a successful continuation. This is
    an occurrence in the document, with no assertion it is ever reached.
    Dynamic offsets and lengths receive no static diagnosis. -/
private def checkRange (p : Reading.Profile) (pos : SpanIndex) (i : Nat)
    (off len : EvmLang.High.Operand) (out : Array Json) : Array Json := Id.run do
  let .const x := off | return out
  let .const n := len | return out
  if !Entry.excluded p x n then return out
  let some (formal,reading) := firstSpan pos | return out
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
  | .meter fees e => excludedAccesses p (pos.afterMeter fees) (fees.zipIdx.foldl (checkFee p pos) out) e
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

private def pairJson (spans : Positions.Pair) :=
  Records.position (toJson spans.1.first) (toJson spans.1.past)
    (toJson spans.2.first) (toJson spans.2.past)

private def functionSites (tree : Forest) (index : Positions.Index) : Array Json := Id.run do
  let mut calls : Array (Array Json) := Array.replicate tree.functions.size #[]
  for site in index.calls do
    calls := calls.modify site.function (·.push (pairJson site.location))
  let mut defs := #[]
  for root in tree.functions, i in [:tree.functions.size] do
    let some spans := firstSpan root | continue
    defs := defs.push (Json.mkObj [("id",toJson i),("body",pairJson spans),
      ("calls",Json.arr (calls[i]?.getD #[]))])
  return defs

/-- A function can return the same transfer at several call sites.
    Record its written occurrence once per (tag, PC). The call
    inventory and the individual instruction origins remain separate. -/
private abbrev JumpSpan := Nat × Nat × Nat × Nat

private def JumpSpan.ofPair (p : Positions.Pair) : JumpSpan :=
  (p.1.first,p.1.past,p.2.first,p.2.past)

private def JumpSpan.json (p : JumpSpan) : Json :=
  Records.position (toJson p.1) (toJson p.2.1) (toJson p.2.2.1) (toJson p.2.2.2)

private def jumpLocations (seen : Std.HashSet JumpSpan) : List JumpSpan → List JumpSpan
  | [] => []
  | p::ps =>
    if p ∈ seen then jumpLocations seen ps
    else p :: jumpLocations (seen.insert p) ps

private theorem jumpLocations_mem (p : JumpSpan) (seen : Std.HashSet JumpSpan) (ps : List JumpSpan) :
    p ∈ jumpLocations seen ps ↔ p ∈ ps ∧ p ∉ seen := by
  induction ps generalizing seen with
  | nil => simp [jumpLocations]
  | cons q qs ih =>
    rw [jumpLocations]
    split
    · rename_i hit
      rw [ih,List.mem_cons]
      by_cases eq : p = q <;> simp_all
    · rename_i miss
      rw [List.mem_cons,ih,List.mem_cons,Std.HashSet.mem_insert]
      by_cases eq : p = q
      · subst p; simp [miss]
      · simp [eq,Ne.symm eq]

private theorem jumpLocations_nodup (seen : Std.HashSet JumpSpan) (ps : List JumpSpan) :
    (jumpLocations seen ps).Nodup := by
  induction ps generalizing seen with
  | nil => exact .nil
  | cons p ps ih =>
    rw [jumpLocations]
    split
    · exact ih _
    · refine List.nodup_cons.mpr ⟨?_,ih _⟩
      intro h
      exact ((jumpLocations_mem p (seen.insert p) ps).mp h).2 Std.HashSet.mem_insert_self

/-- A tag distinguishes entry contexts, including two different
    interfaces at the same PC. Keep the target and every use in both
    projections. The physical row is the charged JUMPDEST. -/
private def regionSites (maps : SiteMaps) : Array Json := Id.run do
  if maps.regions.isEmpty then return #[]
  let mut uses : Std.HashMap (Nat × Nat) (List JumpSpan) := {}
  for (tag,pc,loc) in maps.jumps do
    uses := uses.alter (tag,pc) fun prev => some (JumpSpan.ofPair loc :: prev.getD [])
  let mut blocks := #[]
  for site in maps.regions do
    let some body := site.body | continue
    let points := (uses.getD (site.tag,site.pc) []).reverse
    let jumps := (jumpLocations {} points).map JumpSpan.json
    let kept := if site.kept.getD 0 == 0 then [] else [("preserved",toJson site.kept)]
    blocks := blocks.push (Json.mkObj (kept ++ [
      ("tag",toJson site.tag),("pc",toJson site.pc),("step",toJson site.step),
      ("body",pairJson body),("jumps",toJson jumps)]))
  return blocks

private def issuesIn (p : Reading.Profile) (tree : Forest) (doc : EvmLang.High.Document) :
    Array Json := Id.run do
  unless p == .evm64 do return #[]
  let mut issues := #[]
  for root in tree.functions, fn in doc.functions do
    issues := excludedAccesses p root issues fn.body
  return excludedAccesses p tree.main issues doc.body

private def traceData (p : Reading.Profile) (src : ByteArray) (out : Output)
    (plan : Option Plan) : String × List Row × Array Json × Json × Array Json × Array Json × Array Json :=
  -- A region can supply the proof even for a closed linear sequence.
  -- Follow its actual source tree before considering the fixed schedule.
  match plan with
  | some ⟨e, some sites, edits, decisions, memory, cleanup, calls, _, layoutInput, choices, updates, branchInput⟩ =>
    let prior := branchInput.getD e.document
    let tree := spanIndex prior out branchInput.isSome
    let earlier := {tree with main := beforeUpdates [0] tree.main updates}
    let index := expandCalls earlier prior.functions calls
    let unshared := match choices with
      | none => index.root
      | some (_,trace) => beforeChoices [0] index.root trace
    let beforeCleanup := sourceSites unshared cleanup
    let original := sourceSites (beforeMemory [0] beforeCleanup memory) edits
    -- Only multi-entry menus can fold distinct callers into a shared
    -- body. Leave every other layout on the ordinary mapping path.
    let seed : SiteMaps := if sites matches .multiEntry .. then {sites := some {}} else {}
    let (rows,maps) := flowSites (beforeDecisions [0] original decisions) #[] seed sites
    -- A removed conversion can still be the only evidence for a width.
    -- A folded pointer can also hide the identity of a copied slice.
    -- The original shape supplies the layout facts. The positions
    -- come from the final pair of projections after all rewrites.
    let layouts := match layoutInput,edits,calls,choices,maps.regions.isEmpty,branchInput with
      | none,none,none,none,true,none => Layouts.analyzeWithSpans e.document out.formalSpans out.readingSpans maps.masks
      | _,_,_,_,_,_ =>
        let tracked := (edits.map Prod.fst <|> choices.map Prod.fst <|> calls.map Prod.fst).getD prior.body
        let body := layoutInput.getD tracked
        let loc := findSyntax original (layoutInput.map (·,tracked))
        Layouts.analyzeOccurrences body maps.masks loc sites.routes e.document.entryGas
          (finalOperation e.document)
    ("structured",rows.toList,maps.completed rows out.text,layouts,issuesIn p tree prior,functionSites tree index,regionSites maps)
  | _ =>
    match DecompilerBase.Formal.analyze src with
    | .ok a => ("linear",a.rows,mapping p src a.rows out,Json.arr #[],#[],#[],#[])
    | .error _ =>
      match Dispatcher.recognize src, Dispatcher.rows? src with
      | some q, some (yes,no) =>
        let (kind,rows,links) := branching p src out q yes no
        (kind,rows,links,Json.arr #[],#[],#[],#[])
      | _, _ =>
        match Dispatcher.entryRows? src with
        | some rows => ("linear",rows,mapping p src rows out,Json.arr #[],#[],#[],#[])
        | none =>
          ("unavailable",[],#[],Json.arr #[],#[],#[],#[])

private def formalJson (p : Reading.Profile) (src : ByteArray) (out : Output) (plan : Option Plan) :
    Json × Json × Json :=
  let (kind,rows,links,layouts,issues,functions,regions) := traceData p src out plan
  let version := version p
  let helpers := if functions.isEmpty then [] else [("functions",Json.arr functions)]
  let helpers := if regions.isEmpty then helpers else ("regions",Json.arr regions)::helpers
  (Json.mkObj [("status","certified"),("text",toJson out.text),("reading",toJson out.reading),
    ("certificate",Json.mkObj (helpers ++ [("source",toJson (rawHex src)),("kind",toJson kind),
      ("profile",version.getObjValD "profile"),("fork",version.getObjValD "fork"),
      ("excludedAccesses",Json.arr issues),("model",version.getObjValD "model"),("rows",toJson (rows.map rowJson))]))],Json.arr links,layouts)

/-- Export the exact checked projections. Navigation can be independently
    replayed, and has no role in authorizing a successful result. -/
def artifactWith (p : Reading.Profile) (source : ByteArray) : Json := Id.run do
  -- The HIR image and disassembly depend only on source bytes. Their
  -- construction overlaps the structured proof search, without sharing
  -- mutable caches or changing either result.
  let image := Task.spawn fun _ =>
    let hir := (recoverProgram source).toHIR
    (hirImage hir,toJson (disassembly hir.source))
  let ready := published p source
  let plan := ready.1
  let program := ready.2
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
  have actual : (published p src).2 = (generateWith p src).high := rfl
  cases h : (generateWith p src).high with
  | error err =>
    simp only [artifactWith,Id.run,actual,h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | ok out =>
    simp only [artifactWith,Id.run,actual,h]
    exact ⟨rfl,rfl,rfl,rfl,generatedWith h⟩

theorem artifact_correct : DecompilerBase.Structured.WireCorrect generate artifact :=
  artifactWith_correct .evm64

/-- The high-language portion of a single request, with exactly the
    fields in the fixed wire contract. The stream adds an input index. -/
def RecordCorrect (p : Reading.Profile) (src : ByteArray) (record : Json) : Prop :=
  match (generateWith p src).high with
  | .ok out => record.getObjValD "status" = .str "certified" ∧
      record.getObjValD "text" = .str out.text ∧
      record.getObjValD "reading" = .str out.reading ∧ DecompilerBase.Structured.Correct src out
  | .error err => record.getObjValD "status" = .str "hir-only" ∧
      record.getObjValD "pc" = toJson err.pc ∧ record.getObjValD "reason" = .str err.reason ∧
      record.getObjValD "text" = .null ∧ record.getObjValD "reading" = .null

def streamRecord (p : Reading.Profile) (index : Nat) (request : Except String ByteArray) : Json :=
  let fields : List (String × Json) := match request with
    | .error reason => [("status",.str "invalid-input"),("reason",.str reason)]
    | .ok src =>
      match commandPair p src with
      | .error err =>
        [("status",.str "hir-only"),("pc",toJson err.pc),("reason",.str err.reason)]
      | .ok (text,reading) =>
        [("status",.str "certified"),("text",.str text),("reading",.str reading)]
  Json.mkObj (("index",toJson index)::fields)

/-- Relate the actual JSON value sent to the encoder to this request.
    No rejected record carries a formal or a reading string. -/
theorem streamRecord_correct (p : Reading.Profile) (index : Nat) (request : Except String ByteArray) :
    let j := streamRecord p index request
    j.getObjValD "index" = toJson index ∧
      match request with
      | .error why => j.getObjValD "status" = .str "invalid-input" ∧
          j.getObjValD "reason" = .str why ∧ j.getObjValD "text" = .null ∧ j.getObjValD "reading" = .null
      | .ok src => RecordCorrect p src j := by
  cases request with
  | error why => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | ok src =>
    simp only [streamRecord,RecordCorrect,commandPair_correct]
    cases h : (generateWith p src).high with
    | error err => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    | ok out => exact ⟨rfl,rfl,rfl,rfl,generatedWith h⟩

/-- Interpret a physical input line in a worker. Each worker owns its
    immutable string and assigned index, including the final partial line. -/
def streamLine (p : Reading.Profile) (index : Nat) (line : String) : String :=
  (streamRecord p index (RuntimeInput.parse line)).compress

def streamJob (p : Reading.Profile) (index : Nat) (line : String) : Task String :=
  Task.spawn fun _ => streamLine p index line

theorem streamJob_eq (p : Reading.Profile) (index : Nat) (line : String) :
    (streamJob p index line).get = streamLine p index line := rfl

/-- Both command paths encode the same record as the complete CLI
    grammar, including status, diagnostic and absence of failed texts. -/
theorem streamLine_eq (p : Reading.Profile) (index : Nat) (line : String) :
    streamLine p index line =
      (streamRecord p index (RuntimeInput.reference line)).compress := by
  rw [streamLine,RuntimeInput.parse_eq]

private def field {α : Type} [FromJson α] (j : Json) (name : String) : Except String α := do
  fromJson? (← j.getObjVal? name)

/-- Structural JSON equality remains mandatory for the full packet. Check
    the language fields independently using decidable scalar equality so
    their proof needs no assumption about a recursive JSON comparator. -/
private def atom : Json → Json → Bool
  | .null,.null => true
  | .str a,.str b => decide (a = b)
  | .num a,.num b => decide (a = b)
  | _,_ => false

private theorem atom_eq {a b} (same : atom a b = true) : a = b := by
  cases a <;> cases b <;> simp [atom] at same ⊢ <;> assumption

private def exactFields (input original : Json) : Bool :=
  let a := input.getObjValD "formal"
  let b := original.getObjValD "formal"
  atom (input.getObjValD "source") (original.getObjValD "source") &&
    ["status","text","reading","pc","reason"].all (fun k => atom (a.getObjValD k) (b.getObjValD k))

private theorem fields_correct {p src input} (bound : exactFields input (artifactWith p src) = true) :
    input.getObjValD "source" = .str (rawHex src) ∧ RecordCorrect p src (input.getObjValD "formal") := by
  have spec := artifactWith_correct p src
  simp only [exactFields,Bool.and_eq_true,List.all_eq_true] at bound
  refine ⟨(atom_eq bound.1).trans spec.1,?_⟩
  have result := spec.2
  unfold RecordCorrect
  cases generated : (generateWith p src).high with
  | ok out =>
    rw [generated] at result
    exact ⟨(atom_eq (bound.2 "status" (by simp))).trans result.1,
      (atom_eq (bound.2 "text" (by simp))).trans result.2.1,
      (atom_eq (bound.2 "reading" (by simp))).trans result.2.2.1,result.2.2.2⟩
  | error err =>
    rw [generated] at result
    exact ⟨(atom_eq (bound.2 "status" (by simp))).trans result.1,
      (atom_eq (bound.2 "pc" (by simp))).trans result.2.1,
      (atom_eq (bound.2 "reason" (by simp))).trans result.2.2.1,
      (atom_eq (bound.2 "text" (by simp))).trans result.2.2.2.1,
      (atom_eq (bound.2 "reading" (by simp))).trans result.2.2.2.2⟩

/-- The producer has just decoded its complete canonical spelling. Share
    that result only when the supplied string is byte-for-byte identical.
    A different file still receives its own full parse for diagnostics. -/
private def replayParse (high original : Json) : Bool :=
  (high.getObjValAs? String "text").toOption.any fun text =>
    if atom (.str text) ((original.getObjValD "formal").getObjValD "text") then true
    else (EvmLang.High.parseWhole text).isSome

theorem replayParse_eq (p : Reading.Profile) (src : ByteArray) (high : Json) :
    replayParse high (artifactWith p src) =
      (high.getObjValAs? String "text").toOption.any (fun text => (EvmLang.High.parseWhole text).isSome) := by
  unfold replayParse
  cases (high.getObjValAs? String "text").toOption with
  | none => rfl
  | some text =>
    simp only [Option.any_some]
    split
    · rename_i same
      have linked := atom_eq same
      have result := (artifactWith_correct p src).2
      cases h : (generateWith p src).high with
      | error e =>
        rw [h] at result
        have absurdEq := linked.trans result.2.2.2.1
        contradiction
      | ok out =>
        rw [h] at result
        have eq := Json.str.inj (linked.trans result.2.1)
        obtain ⟨doc,parsed,_⟩ := result.2.2.2.1
        rw [eq,parsed]; rfl
    · rfl

private def sourceFrom (input : Json) : Except String ByteArray := do
  source? (← field input "source")

private def profileFrom (input : Json) : Reading.Profile :=
  let name := ((input.getObjValD "versions").getObjValAs? String "profile").toOption
  (name.bind Reading.Profile.parse).getD .evm64

private def comparePacket (input original : Json) (requested : Bool) : Bool × Json :=
  let same := fun key => input.getObjValD key == original.getObjValD key
  let identity := same "versions" && same "source" && same "sourceKeccak256" && requested
  let hir := identity && same "hir"
  let high := input.getObjValD "formal"
  let certified := (original.getObjValD "formal").getObjValD "status" == "certified"
  let parsed := replayParse high original
  let behavior := identity && (!certified || parsed) && same "formal"
  let origins := hir && behavior && same "disassembly" && same "mapping"
  -- Layouts are independently reproducible evidence. A type candidate
  -- cannot authorize the text, but editing it must invalidate the packet.
  let layouts := identity && behavior && same "layouts"
  let ok := (requested && exactFields input original) && (origins && layouts && input == original)
  let detail := if ok then [] else
    let keys := ["versions","source","sourceKeccak256","hir","formal","disassembly","mapping","layouts"]
    let mismatches := keys.filter (fun k => !same k)
    if !identity && mismatches.isEmpty then ["expected source"]
    else if mismatches.isEmpty then ["envelope"] else mismatches
  (ok,Json.mkObj [("ok",toJson ok),("identity",toJson identity),("hir",toJson hir),
    ("wholeTextParsed",if certified then toJson parsed else Json.null),
    ("behavior",toJson (if !behavior then "rejected" else if certified then "certified" else "hir-only")),
    ("mapping",toJson (if !origins then "rejected" else if certified then "replayed" else "unavailable")),
    ("layouts",toJson (if !layouts then "rejected" else if certified then "replayed" else "unavailable")),
    ("mismatches",toJson detail)])

def verifyArtifact (input : Json) (expectedSource : Option ByteArray := none) : Except String (Bool × Json) :=
  (sourceFrom input).map fun raw =>
    comparePacket input (artifactWith (profileFrom input) raw) (expectedSource.all (fun src => decide (src = raw)))

/-- Successful verification binds the actual external packet to the given
    bytecode. A HIR-only packet carries the original diagnostic, with neither
    high-language field present. The remaining metadata is still compared. -/
theorem verifyArtifact_correct {input expected report}
    (ok : verifyArtifact input expected = .ok (true,report)) :
    ∃ src p, (∀ external, expected = some external → external = src) ∧
      input.getObjValD "source" = .str (rawHex src) ∧ RecordCorrect p src (input.getObjValD "formal") := by
  unfold verifyArtifact at ok
  cases h : sourceFrom input with
  | error err => simp [h,Except.map] at ok
  | ok src =>
    rw [h] at ok
    have accepted := congrArg Prod.fst (Except.ok.inj ok)
    change ((expected.all (fun x => decide (x = src)) &&
      exactFields input (artifactWith (profileFrom input) src)) && _) = true at accepted
    rw [Bool.and_eq_true,Bool.and_eq_true] at accepted
    refine ⟨src,profileFrom input,?_,fields_correct accepted.1.2⟩
    rintro external rfl
    simpa using accepted.1.1

/-- Extract the actual command results from either the stream record or
    the formal portion of a verified, externally supplied artifact. -/
theorem RecordCorrect.pair {p src record text reading}
    (correct : RecordCorrect p src record)
    (certified : record.getObjValD "status" = .str "certified")
    (full : record.getObjValD "text" = .str text)
    (shown : record.getObjValD "reading" = .str reading) :
    commandPair p src = .ok (text,reading) := by
  rw [commandPair_correct]
  unfold RecordCorrect at correct
  cases h : (generateWith p src).high with
  | error err =>
    rw [h] at correct
    have impossible := Json.str.inj (certified.symm.trans correct.1)
    contradiction
  | ok out =>
    rw [h] at correct
    rw [Json.str.inj (full.symm.trans correct.2.1),Json.str.inj (shown.symm.trans correct.2.2.1)]
    rfl

theorem verifyArtifact_sound {input src report text reading}
    (ok : verifyArtifact input (some src) = .ok (true,report))
    (certified : (input.getObjValD "formal").getObjValD "status" = .str "certified")
    (full : (input.getObjValD "formal").getObjValD "text" = .str text)
    (shown : (input.getObjValD "formal").getObjValD "reading" = .str reading) :
    DecompilerBase.Structured.FinalTextCorrect src text ∧
      ∃ p, commandPair p src = .ok (text,reading) := by
  obtain ⟨raw,p,same,_,correct⟩ := verifyArtifact_correct ok
  have eq := same src rfl
  subst raw
  have pair := correct.pair certified full shown
  exact ⟨(commandPair_sound pair).1,p,pair⟩

/-- The exact bytes written by the public artifact command include its
    single terminating LF. The whole frame is deterministic for a profile. -/
private def encoded (j : Json) : ByteArray := (j.compress.push '\n').toUTF8

def artifactBytes (p : Reading.Profile) (src : ByteArray) : ByteArray :=
  encoded (artifactWith p src)

/-- Strict file identity for an external source. Do not decode a second
    copy of the full JSON tree. A successful comparison returns the
    status of the actual regenerated artifact, which may be HIR only. -/
def verifyArtifactBytes (p : Reading.Profile) (src bytes : ByteArray) : Option String :=
  let packet := artifactWith p src
  if bytes = encoded packet then
    match (packet.getObjValD "formal").getObjValD "status" with
    | .str status => some status
    | _ => none
  else none

/-- Exact acceptance and status on *all* byte strings, including invalid
    UTF-8, a missing newline, a reordered object and a diagnostic. -/
theorem verifyArtifactBytes_spec (p : Reading.Profile) (src bytes : ByteArray) :
    verifyArtifactBytes p src bytes =
      if bytes = artifactBytes p src then
        some (match (generateWith p src).high with
          | .ok _ => "certified"
          | .error _ => "hir-only")
      else none := by
  have fields : RecordCorrect p src ((artifactWith p src).getObjValD "formal") :=
    (artifactWith_correct p src).2
  unfold RecordCorrect at fields
  unfold verifyArtifactBytes artifactBytes
  cases result : (generateWith p src).high <;> rw [result] at fields <;>
    simp only [fields.1]

/-- An accepted certified byte file is exactly the emitted JSON, and
    the strings in that same JSON are the actual public command results. -/
theorem verifyArtifactBytes_sound {p : Reading.Profile} {src bytes : ByteArray}
    (ok : verifyArtifactBytes p src bytes = some "certified") :
    bytes = artifactBytes p src ∧
      ∃ text reading,
        ((artifactWith p src).getObjValD "formal").getObjValD "text" = .str text ∧
        ((artifactWith p src).getObjValD "formal").getObjValD "reading" = .str reading ∧
        commandPair p src = .ok (text,reading) ∧
        DecompilerBase.Structured.FinalTextCorrect src text := by
  rw [verifyArtifactBytes_spec] at ok
  split at ok
  · rename_i equal
    have fields : RecordCorrect p src ((artifactWith p src).getObjValD "formal") :=
      (artifactWith_correct p src).2
    unfold RecordCorrect at fields
    cases result : (generateWith p src).high with
    | error =>
      rw [result] at ok
      exact False.elim ((by decide : "hir-only" ≠ "certified") (Option.some.inj ok))
    | ok out =>
      rw [result] at fields
      have pair : commandPair p src = .ok (out.text,out.reading) := by
        rw [commandPair_correct,result]; rfl
      exact ⟨equal,_,_,fields.2.1,fields.2.2.1,pair,(commandPair_sound pair).1⟩
  · contradiction

end Decompiler.High
