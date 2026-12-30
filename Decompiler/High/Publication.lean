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

/-- A CLI text request never needs byte ranges. Both executable paths are
    tied to exactly the same source binding and canonical parsing check. -/
def text (full : Bool) (produce : Producer) (src : ByteArray) : Except Diagnostic String := do
  let e ← produce src
  let pair := e.document.texts full
  if bound src e pair.1 rfl then return pair.2
  else throw rejected

theorem text_eq (full : Bool) (produce : Producer) (src : ByteArray) :
    text full produce src = (output produce src).map
      (fun out => if full then out.text else out.reading) := by
  unfold text output
  cases h : produce src with
  | error _ => rfl
  | ok e =>
    change (if bound src e e.document.pretty rfl then _ else _) =
      (if bound src e e.document.pretty rfl then _ else _ : Except Diagnostic Output).map _
    split <;> rfl

end Decompiler.High.Publication
