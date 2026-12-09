import Decompiler.Expression
import Decompiler.Reading.CopyDemand
import Decompiler.Reading.Finalize
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer

namespace Decompiler.Reading.CopyText

open EvmSemantics Lean

/-- A component of an actual displayed parallel assignment. `source` is present
    only for a literal or a reference to an already available value. Other
    expressions retain their evaluation, including its ordering and failure
    behavior, even when the target itself has no subsequent reader. -/
structure Field where
  target : SSA.Ref
  name : String
  value : String
  source : Option (CopyDemand.Source SSA.Ref UInt256) := none

/-- The string renderer transports these typed records through private control
    delimiters. JSON escapes delimiters within nested scalar text. Neither
    variable spellings nor ordinary user/source text is parsed as a binding. -/
private def openMark : String := String.singleton (Char.ofNat 28)
private def closeMark : String := String.singleton (Char.ofNat 29)

private def refCode : SSA.Ref → String
  | .word pc => s!"w.{pc}"
  | .entry pc slot => s!"e.{pc}.{slot}"

private def parseRef (code : String) : Option SSA.Ref := do
  match code.splitOn "." with
  | ["w",pc] => return .word (← pc.toNat?)
  | ["e",pc,slot] => return .entry (← pc.toNat?) (← slot.toNat?)
  | _ => none

private def sourceJson : Option (CopyDemand.Source SSA.Ref UInt256) → Json
  | none => .null
  | some (.savedRef ref) => .arr #[.str "ref", .str (refCode ref)]
  | some (.literal value) => .arr #[.str "literal", .str (toString value.toNat)]

private def parseSource (value : Json) : Option (Option (CopyDemand.Source SSA.Ref UInt256)) := do
  if value == .null then return none
  let fields ← value.getArr?.toOption
  let tag ← fields[0]?.bind (·.getStr?.toOption)
  let arg ← fields[1]?.bind (·.getStr?.toOption)
  guard (fields.size == 2)
  match tag with
  | "ref" => return some (.savedRef (← parseRef arg))
  | "literal" => return some (.literal (UInt256.ofNat (← arg.toNat?)))
  | _ => none

private def fieldJson (field : Field) : Json :=
  .arr #[.str (refCode field.target), .str field.name, .str field.value, sourceJson field.source]

private def parseField (value : Json) : Option Field := do
  let fields ← value.getArr?.toOption
  guard (fields.size == 4)
  let target ← fields[0]?.bind (·.getStr?.toOption) >>= parseRef
  let name ← fields[1]?.bind (·.getStr?.toOption)
  let value ← fields[2]?.bind (·.getStr?.toOption)
  let source ← fields[3]? >>= parseSource
  return ⟨target,name,value,source⟩

private def mark (value : Json) : String := openMark ++ value.compress ++ closeMark

/-- This is a read of the post-substitution binding. Assignment targets use the
    separate bare-name formatter and never call this constructor. -/
def readMark (ref : SSA.Ref) (name : String) : String :=
  mark (.arr #[.str "read", .str (refCode ref), .str name])

/-- Preserve the component order and the distinction between pure copies and
    required evaluations until final demand is known. -/
def tupleMark (fields : List Field) : String :=
  mark (.arr #[.str "tuple", .arr (fields.map fieldJson).toArray])

private inductive Part where
  | text (value : String)
  | read (ref : SSA.Ref) (name : String)
  | tuple (fields : List Field)
  | invalid (value : String)

private def parseMark (value : Json) : Option Part := do
  let fields ← value.getArr?.toOption
  let tag ← fields[0]?.bind (·.getStr?.toOption)
  match tag with
  | "read" =>
    guard (fields.size == 3)
    let ref ← fields[1]?.bind (·.getStr?.toOption) >>= parseRef
    let name ← fields[2]?.bind (·.getStr?.toOption)
    return .read ref name
  | "tuple" =>
    guard (fields.size == 2)
    let args ← fields[1]?.bind (·.getArr?.toOption)
    return .tuple (← args.toList.mapM parseField)
  | _ => none

private def parts (text : String) : List Part := Id.run do
  let first::rest := text.splitOn openMark | return []
  let mut out := #[Part.text first]
  for part in rest do
    let head := part.toSlice.takeWhile (fun c => c != Char.ofNat 29)
    let tail := part.toSlice.drop head.toString.length
    if tail.startsWith closeMark then
      if let some annotation := (Json.parse head.toString).toOption >>= parseMark then
        out := (out.push annotation).push (.text (tail.drop 1).toString)
        continue
    -- A broken typed read must not turn into untracked ordinary text: that
    -- would allow its actual producer to disappear from the demand graph.
    out := out.push (.invalid (openMark ++ part))
  return out.toList

private def scalarReads (text : String) : List SSA.Ref :=
  (parts text).filterMap fun
    | .read ref _ => some ref
    | _ => none

private def scalarText (text : String) : String :=
  String.join ((parts text).map fun
    | .text value => value
    | .read _ name => name
    | .tuple _ => ""
    -- `wellFormed` rejects this before scalar text is ever published.
    | .invalid value => value)

private def sourceReads : CopyDemand.Source SSA.Ref UInt256 → List SSA.Ref
  | .savedRef ref => [ref]
  | .literal _ => []

/-- A pure assignment contributes a dependency only when its target is needed.
    In particular, its left side is never a root. Required non-copy evaluations
    contribute their actual scalar reads independently of their output target. -/
private def demandGraph (document : List Part) : CopyDemand.Graph SSA.Ref := Id.run do
  let mut roots := []
  let mut edges := []
  for part in document do
    match part with
    | .text _ | .invalid _ => pure ()
    | .read ref _ => roots := ref :: roots
    | .tuple fields =>
      for field in fields do
        match field.source with
        | none => roots := scalarReads field.value ++ roots
        | some source =>
          edges := (field.target,sourceReads source ++ scalarReads field.value) :: edges
  return {reads := roots, edges := edges}

private def tuple : List String → String
  | [] => "()"
  | [one] => one
  | values => "(" ++ String.intercalate ", " values ++ ")"

private def fieldKey (field : Field) : Option SSA.Ref :=
  field.source.map (fun _ => field.target)

/-- The actual component filter used by both structured and source-order output.
    Non-copy rows retain their original position. The proved selector cannot
    reorder the retained components or manufacture a demand from a left side. -/
def projectFields {graph : CopyDemand.Graph SSA.Ref} (certificate : CopyDemand.Certificate graph)
    (fields : List Field) : List Field :=
  CopyDemand.project certificate fields fieldKey

/-- This is a property of the actual production field filter, including mixed
    tuples. A retained pure component must have a witness starting at a real
    read or an explicitly supplied interface root. Its own definition is not
    such a witness. -/
theorem projectFields_needed {graph : CopyDemand.Graph SSA.Ref}
    (certificate : CopyDemand.Certificate graph) (fields : List Field)
    (field : Field) (source : CopyDemand.Source SSA.Ref UInt256)
    (retained : field ∈ projectFields certificate fields)
    (copy : field.source = some source) : CopyDemand.Reachable graph field.target := by
  exact CopyDemand.retained_some_needed certificate fields fieldKey retained
    (by simp [fieldKey,copy])

/-- Saved sources read the pre-assignment environment. `evaluated` supplies
    the values of required non-copy evaluations at this same assignment; their
    evaluation trace is retained separately by `projectFields_required`. -/
def fieldValue (before : SSA.Ref → UInt256) (evaluated : Field → UInt256)
    (field : Field) : UInt256 :=
  match field.source with
  | some source => source.eval before
  | none => evaluated field

def assignFields (before : SSA.Ref → UInt256) (evaluated : Field → UInt256)
    (fields : List Field) : SSA.Ref → UInt256 :=
  CopyDemand.commit Field.target (fieldValue before evaluated) fields before

/-- The production selector preserves every demanded destination. All retained
    sources still read `before`, even if another component assigns that source
    variable. Swaps and repeated destinations use the same ordered commit. -/
theorem projectFields_assign {graph : CopyDemand.Graph SSA.Ref}
    (certificate : CopyDemand.Certificate graph) (fields : List Field)
    (before : SSA.Ref → UInt256) (evaluated : Field → UInt256) (ref : SSA.Ref)
    (needed : CopyDemand.Reachable graph ref) :
    assignFields before evaluated (projectFields certificate fields) ref =
      assignFields before evaluated fields ref := by
  apply CopyDemand.project_commit_at certificate fields fieldKey Field.target
    (fieldValue before evaluated) before
  · intro field target selected
    cases source : field.source with
    | none => simp [fieldKey,source] at selected
    | some value => simpa [fieldKey,source] using selected
  · exact needed

/-- Any continuation whose observations depend only on demanded bindings sees
    the same result. This states the continuation premise explicitly instead
    of treating dependency closure alone as a semantic preservation theorem. -/
theorem projectFields_observe {graph : CopyDemand.Graph SSA.Ref}
    (certificate : CopyDemand.Certificate graph) (fields : List Field)
    (before : SSA.Ref → UInt256) (evaluated : Field → UInt256)
    {Observation : Type} (observe : (SSA.Ref → UInt256) → Observation)
    (depends : ∀ left right, (∀ ref, CopyDemand.Reachable graph ref → left ref = right ref) →
      observe left = observe right) :
    observe (assignFields before evaluated (projectFields certificate fields)) =
      observe (assignFields before evaluated fields) := by
  apply depends
  intro ref needed
  exact projectFields_assign certificate fields before evaluated ref needed

/-- A concrete connection to the existing scalar evaluator, including partial
    operators: a subsequent expression with demanded references evaluates to
    exactly the same optional result after production copy projection. -/
theorem projectFields_expression {graph : CopyDemand.Graph SSA.Ref}
    (certificate : CopyDemand.Certificate graph) (fields : List Field)
    (before : SSA.Ref → UInt256) (evaluated : Field → UInt256) (expression : Expr)
    (needed : ∀ ref ∈ Finalize.refs expression, CopyDemand.Reachable graph ref) :
    expression.eval (assignFields before evaluated (projectFields certificate fields)) =
      expression.eval (assignFields before evaluated fields) := by
  apply Finalize.eval_eq_of_agrees
  intro ref member
  exact projectFields_assign certificate fields before evaluated ref (needed ref member)

/-- Required evaluations are preserved in their original order and multiplicity;
    keeping them never promotes their output targets to demand roots. -/
theorem projectFields_required {graph : CopyDemand.Graph SSA.Ref}
    (certificate : CopyDemand.Certificate graph) (fields : List Field) :
    (projectFields certificate fields).filter (fun field => field.source.isNone) =
      fields.filter (fun field => field.source.isNone) := by
  have preserved := CopyDemand.project_mandatory certificate fields fieldKey
  simpa only [projectFields,fieldKey,Option.isNone_map] using preserved

theorem projectFields_order {graph : CopyDemand.Graph SSA.Ref}
    (certificate : CopyDemand.Certificate graph) (fields : List Field) :
    List.Sublist (projectFields certificate fields) fields := List.filter_sublist

private def erasedLine : String := String.singleton (Char.ofNat 27)

private def showTuple (fields : List Field) : String :=
  if fields.isEmpty then erasedLine
  else tuple (fields.map (fun field => scalarText field.name)) ++ " = " ++
    tuple (fields.map (fun field => scalarText field.value))

/-- Layout thresholds measure displayed text, not the transport record. This
    keeps recording a read from creating a new single-use scalar temporary. -/
def visibleLength (text : String) : Nat :=
  if !(text.contains (Char.ofNat 28)) then text.length
  else (parts text).foldl (fun count part => count + match part with
    | .text value => value.length
    | .read _ name => name.length
    | .tuple fields => (showTuple fields).length
    | .invalid value => value.length) 0

private def showParts {graph : CopyDemand.Graph SSA.Ref} (certificate : CopyDemand.Certificate graph)
    (document : List Part) : String :=
  String.join (document.map fun
    | .text value => value
    | .read _ name => name
    | .tuple fields => showTuple (projectFields certificate fields)
    | .invalid value => value)

/-- Scalar operands cannot contain another assignment. Reject an ill-shaped
    typed transport record instead of silently erasing a nested evaluation. -/
private def bare (text : String) : Bool :=
  !(text.contains (Char.ofNat 27) || text.contains (Char.ofNat 28) || text.contains (Char.ofNat 29))

private def scalar (text : String) : Bool :=
  (parts text).all fun
    | .tuple _ | .invalid _ => false
    | .read _ name => bare name
    | .text value => bare value

private def wellFormed (document : List Part) : Bool :=
  document.all fun
    | .tuple fields => fields.all fun field => bare field.name && scalar field.value
    | .read _ name => bare name
    | .text value => bare value
    | .invalid _ => false

private def removeErasedRows (text : String) : String :=
  String.intercalate "\n" ((text.splitOn "\n").filterMap fun line =>
    if line.trimAscii.toString == erasedLine then none
    else some (line.replace erasedLine ""))

/-- The checked demand closure runs on the actual substituted output before
    source-formal demand is collected. Failure is explicit: the caller selects
    the physical source listing rather than publishing an uncertified cleanup.
    The worklist has a finite vocabulary, so there is no guessed iteration cap. -/
def clean? (text : String) : Option String := do
  if !(text.contains (Char.ofNat 28)) then
    guard (bare text)
    return text
  let document := parts text
  guard (wellFormed document)
  let certificate ← CopyDemand.close (demandGraph document)
  return removeErasedRows (showParts certificate document)

end Decompiler.Reading.CopyText
