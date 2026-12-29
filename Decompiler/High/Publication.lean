import DecompilerBase.Formal.Contract
import Decompiler.High.Scanned
import Decompiler.High.FastCheck

namespace Decompiler.High.Publication
open DecompilerBase.Structured EvmLang.High

/-- The caller constructs every exported field from this document. Comparing
    its occurrence maps to a second rendering would repeat the same traversal. -/
private def bound (src : ByteArray) (e : Evidence) (text : String)
    (printed : e.document.pretty = text) : Bool :=
  decide (e.source = src) && e.document.roundtrips text printed && e.document.valid

private def rejected : Diagnostic :=
  ⟨none,some [0],"source, round-trip or static validation failed"⟩

private theorem checked_render (src : ByteArray) (e : Evidence) :
    check src (render e.document) e = bound src e e.document.pretty rfl := by
  apply Bool.eq_iff_iff.mpr
  simp [check,bound,render,Document.roundtrips_iff,parseWhole_iff,and_assoc]

private def packet (d : Document) : Output :=
  let (full,visible) := Emission.projections d
  ⟨full.text,visible.text,full.spans,visible.spans⟩

private theorem packet_eq (d : Document) : packet d = render d := by
  rw [packet,Emission.projections_spec]
  rfl

private theorem pretty_packet (d : Document) : d.pretty = (packet d).text := by
  rw [packet_eq]
  rfl

def output (produce : Producer) (src : ByteArray) : Except Diagnostic Output := do
  let e ← produce src
  let out := packet e.document
  if bound src e out.text (pretty_packet e.document) then return out else throw rejected

theorem output_eq (produce : Producer) (src : ByteArray) :
    output produce src = DecompilerBase.Structured.decompile produce src := by
  unfold output DecompilerBase.Structured.decompile
  cases h : produce src with
  | error _ => rfl
  | ok e =>
    simp only [Except.bind, bind, publish, checked_render, packet_eq]
    rfl

/-- Text clients can use one or both projections from a single checked
    plan. The full spelling is always needed for canonical validation.
    A formal-only request avoids synthesizing the second string. -/
def request {α} (full : Bool) (select : String × String → α) (produce : Producer) (src : ByteArray) :
    Except Diagnostic α := do
  let e ← produce src
  let pair := Emission.texts e.document full
  if bound src e pair.1 (Emission.pretty_texts e.document full) then return select pair
  else throw rejected

theorem request_eq {α} (full : Bool) (select : String × String → α) (produce : Producer) (src : ByteArray) :
    request full select produce src = (output produce src).map
      (fun out => select (out.text,if full then out.text else out.reading)) := by
  unfold request output
  cases h : produce src with
  | error _ => rfl
  | ok e =>
    simp only [bind,Except.bind,Emission.texts_spec,packet_eq]
    change (if bound src e e.document.pretty rfl then _ else _) =
      (if bound src e e.document.pretty rfl then _ else _ : Except Diagnostic Output).map _
    split <;> rfl

/-- An optimization can require a successful static check before it
    commits to an edited document. Reuse that result only when the
    witness refers to the very same document being published. -/
abbrev Typed (e : Evidence) := Option (PLift (e.document.valid = true))

/-- Validate an already emitted formal projection. The equality ties
    the exact spelling to the document, including fees and entry gas. -/
def admissibleText (src : ByteArray) (e : Evidence) (typed : Typed e) (text : String)
    (printed : e.document.pretty = text) : Bool :=
  decide (e.source = src) && Scanned.printedRoundtrip e.document text printed &&
    (typed.isSome || FastCheck.valid e.document)

private theorem reuse_eq (src : ByteArray) (e : Evidence) (typed : Typed e) (text : String)
    (printed : e.document.pretty = text) :
    admissibleText src e typed text printed = bound src e text printed := by
  rw [admissibleText,Scanned.printedRoundtrip,Scanned.roundtrips_eq _ _ printed,FastCheck.valid_eq]
  cases typed with
  | none => rfl
  | some proof => simp [bound,proof.down]

variable {α β : Type} (evidence : α → Evidence) (typed : ∀ a, Typed (evidence a))
  (plan : Except Diagnostic α) (source : ByteArray)

def outputUsing : Except Diagnostic Output := do
  let a ← plan
  let out := packet (evidence a).document
  if admissibleText source (evidence a) (typed a) out.text (pretty_packet (evidence a).document) then
    return out
  else throw rejected

theorem outputUsing_eq : outputUsing evidence typed plan source =
    output (fun _ => plan.map evidence) source := by
  cases plan <;> simp only [outputUsing,output,Except.map,bind,Except.bind]
  erw [reuse_eq]

/-- Candidate selection with an existing formal projection makes
    exactly the same decision as constructing and checking both maps. -/
theorem admissibleText_eq (a : α) (text : String) (printed : (evidence a).document.pretty = text) :
    admissibleText source (evidence a) (typed a) text printed =
      (outputUsing evidence typed (.ok a) source).toOption.isSome := by
  simp only [outputUsing,bind,Except.bind,admissibleText,← printed,← pretty_packet]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [Bool.eq_false_iff.mpr h]; rfl

/-- Extract the document and its static proof before rendering. A
    text-only caller can release the remaining provenance at this point. -/
@[inline] def requestUsing (full : Bool) (select : String × String → β) : Except Diagnostic β := do
  let a ← plan
  let e := evidence a
  let checked := typed a
  let pair := Emission.texts e.document full
  if admissibleText source e checked pair.1 (Emission.pretty_texts e.document full) then
    return select pair
  else throw rejected

theorem requestUsing_eq (full : Bool) (select : String × String → β) :
    requestUsing evidence typed plan source full select =
      request full select (fun _ => plan.map evidence) source := by
  cases plan <;> simp only [requestUsing,request,Except.map,bind,Except.bind]
  erw [reuse_eq]

def text (full : Bool) (produce : Producer) (src : ByteArray) : Except Diagnostic String :=
  request full Prod.snd produce src

theorem text_eq (full : Bool) (produce : Producer) (src : ByteArray) :
    text full produce src = (output produce src).map
      (fun out => if full then out.text else out.reading) :=
  request_eq full Prod.snd produce src

/-- Parsing the complete external file is independent of recovering its
    source program. The fixed parser checks the exact canonical spelling.
    Compare the entire result, including the code image and every fee. -/
def matchesSource (produce : Producer) (src : ByteArray) (contents : String) : Bool :=
  let parsed := Task.spawn fun _ => (Scanned.parseRaw contents).filter Document.valid
  match produce src with
  | .error _ => false
  | .ok e => decide (e.source = src) && decide (parsed.get = some e.document)

/-- The parallel verifier accepts exactly the previous byte-for-byte
    comparison with a successful formal export, on arbitrary file contents. -/
theorem matchesSource_iff (produce : Producer) (src : ByteArray) (contents : String) :
    matchesSource produce src contents = true ↔ text true produce src = .ok contents := by
  unfold matchesSource text request
  simp only [Scanned.parseRaw_eq,Emission.texts_spec]
  cases h : produce src with
  | error err => simp [bind,Except.bind]
  | ok e =>
    change (decide (e.source = src) && decide (parseWhole contents = some e.document)) = true ↔
      (if bound src e e.document.pretty rfl then Except.ok e.document.pretty else Except.error rejected) =
        .ok contents
    simp only [Bool.and_eq_true,decide_eq_true_eq,parseWhole_iff]
    constructor
    · rintro ⟨same,parsed,valid⟩
      have spelling := canonical parsed
      have ok : bound src e e.document.pretty rfl = true := by
        simp [bound,same,Document.roundtrips_iff,reparse parsed,valid]
      rw [ite_eq_left ok,spelling]
    · split
      · rename_i yes
        intro eq
        cases eq
        simpa [bound,Document.roundtrips_iff,and_assoc] using yes
      · intro bad; contradiction

end Decompiler.High.Publication
