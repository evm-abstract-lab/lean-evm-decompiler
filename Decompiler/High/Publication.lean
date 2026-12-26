import DecompilerBase.Formal.Contract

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
  let (full,visible) := d.projections
  ⟨full.text,visible.text,full.spans,visible.spans⟩

private theorem packet_eq (d : Document) : packet d = render d := rfl

def output (produce : Producer) (src : ByteArray) : Except Diagnostic Output := do
  let e ← produce src
  let out := packet e.document
  if bound src e out.text rfl then return out else throw rejected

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
  let pair := e.document.texts full
  if bound src e pair.1 rfl then return select pair
  else throw rejected

theorem request_eq {α} (full : Bool) (select : String × String → α) (produce : Producer) (src : ByteArray) :
    request full select produce src = (output produce src).map
      (fun out => select (out.text,if full then out.text else out.reading)) := by
  unfold request output
  cases h : produce src with
  | error _ => rfl
  | ok e =>
    change (if bound src e e.document.pretty rfl then _ else _) =
      (if bound src e e.document.pretty rfl then _ else _ : Except Diagnostic Output).map _
    split <;> rfl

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
  let parsed := Task.spawn fun _ => parseWhole contents
  match produce src with
  | .error _ => false
  | .ok e => decide (e.source = src) && decide (parsed.get = some e.document)

/-- The parallel verifier accepts exactly the previous byte-for-byte
    comparison with a successful formal export, on arbitrary file contents. -/
theorem matchesSource_iff (produce : Producer) (src : ByteArray) (contents : String) :
    matchesSource produce src contents = true ↔ text true produce src = .ok contents := by
  unfold matchesSource text request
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
      rw [if_pos ok,spelling]
    · split
      · rename_i yes
        intro eq
        cases eq
        simpa [bound,Document.roundtrips_iff,and_assoc] using yes
      · intro bad; contradiction

end Decompiler.High.Publication
