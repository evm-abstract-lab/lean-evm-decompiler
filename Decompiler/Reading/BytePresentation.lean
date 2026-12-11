import Decompiler.Reading.ByteCanonicalPadding
import Decompiler.Reading.ByteCanonicalCapturedPrefixes
import Decompiler.Reading.CaptureValues
import Decompiler.Reading.SharedWindow

namespace Decompiler.Reading.BytePresentation

open EvmSemantics MemoryBytes MemoryBytes.ByteNormalize LayoutFacts

/-- These are the same proof-bearing views used by both statement emission
    and final input collection. A presentation view does not mutate Value's
    semantics or silently turn a saved prefix query into a complete array. -/
def padding? (facts : List Fact) (input : Value) := ByteCanonical.rightPad? facts input

/-- Only an explicit outer slice authorizes this displayed prefix primitive.
    Bare saved queries keep their original width dependency. The certificate
    checks the removed inner width's totality and its coverage of the prefix. -/
def prefix? (facts : List Fact) : (input : Value) →
    Option (ByteCanonical.CapturedPrefixes.View facts input)
  | .slice bytes offset size => ByteCanonical.CapturedPrefixes.view? facts (.slice bytes offset size)
  | _ => none

private theorem same_symm {left right : Option Sequence} (same : Same left right) :
    Same right left := by
  cases same with
  | failed => exact .failed
  | values equal => exact .values ⟨equal.1.symm,fun index => (equal.2 index).symm⟩

private theorem padding_congr {left right : Option Sequence} (same : Same left right) :
    Same (left.map ByteCanonical.padRight32) (right.map ByteCanonical.padRight32) := by
  cases same with
  | failed => exact .failed
  | @values first last equal =>
      have suffix : Same (some (Sequence.zero (ByteCanonical.paddingSize first.size)))
          (some (Sequence.zero (ByteCanonical.paddingSize last.size))) := by
        rw [equal.1]
        exact .refl _
      exact (Same.values equal).concat suffix

/-- The hidden padding formula cannot add another observable input once this
    actual view is checked. Two legal environments which agree on the body
    agree on the original Value, including evaluation failure and every byte. -/
theorem padding_depends {facts : List Fact} {input : Value}
    (view : ByteCanonical.RightPadView facts input) (first last : Environment)
    (firstValid : FactsHold first.words facts) (lastValid : FactsHold last.words facts)
    (body : Same (view.body.eval first) (view.body.eval last)) :
    Same (input.eval first) (input.eval last) :=
  (view.sound first firstValid).trans
    ((padding_congr body).trans (same_symm (view.sound last lastValid)))

/-- The prefix certificate exposes exactly one saved source and its requested
    length. The removed inner query width is not an independent observation:
    its totality and prefix coverage were checked when producing the view. -/
theorem prefix_depends {facts : List Fact} {input : Value}
    (view : ByteCanonical.CapturedPrefixes.View facts input) (first last : Environment)
    (firstValid : FactsHold first.words facts) (lastValid : FactsHold last.words facts)
    (observed : Same (ByteCanonical.CapturedPrefixes.interpretation first view.site view.size)
      (ByteCanonical.CapturedPrefixes.interpretation last view.site view.size)) :
    Same (input.eval first) (input.eval last) :=
  (view.sound first firstValid).trans
    (observed.trans (same_symm (view.sound last lastValid)))

theorem prefix_inputs {facts : List Fact} {input : Value}
    (view : ByteCanonical.CapturedPrefixes.View facts input) (first last : Environment)
    (firstValid : FactsHold first.words facts) (lastValid : FactsHold last.words facts)
    (source : first.saved view.site = last.saved view.site)
    (size : view.size.eval first.words = view.size.eval last.words) :
    Same (input.eval first) (input.eval last) := by
  apply prefix_depends view first last firstValid lastValid
  rw [ByteCanonical.CapturedPrefixes.interpretation,
    ByteCanonical.CapturedPrefixes.interpretation,source,size]
  exact .refl _

/-- The accepted padded body is the real left child. Input collection can
    therefore recurse structurally, without a printer-only fuel heuristic. -/
theorem padding?_body {facts : List Fact} {left right : Value}
    {view : ByteCanonical.RightPadView facts (.concat left right)}
    (found : padding? facts (.concat left right) = some view) : view.body = left := by
  cases right <;> try {simp [padding?,ByteCanonical.rightPad?] at found}
  case zero extra =>
    cases extent : ByteCanonical.Widths.extent? facts left with
    | none => simp [padding?,ByteCanonical.rightPad?,extent] at found
    | some extentValue =>
        cases rule : ByteCanonical.paddingRule? facts extentValue.expression extra with
        | none => simp [padding?,ByteCanonical.rightPad?,extent,rule] at found
        | some ruleValue =>
            simp only [padding?,ByteCanonical.rightPad?,extent,rule,Option.some.injEq] at found
            subst view
            rfl

private def append (first last : SharedWindow.Inputs) : SharedWindow.Inputs :=
  ⟨first.exprs ++ last.exprs,first.values ++ last.values⟩

/-- Actual displayed inputs. Images retain the conservative legacy boundary;
    only recursively emitted concatenations, slices and lazy choices descend.
    A bare saved query still records its width, even if that width is hidden
    by the pre-existing whole-capture notation. -/
def valueInputs (facts : List Fact) : Value → SharedWindow.Inputs
  | input@(.concat left right) =>
      match padding? facts input with
      | some _ => valueInputs facts left
      | none => append (valueInputs facts left) (valueInputs facts right)
  | input@(.slice bytes offset size) =>
      match prefix? facts input with
      | some view => ⟨[view.size],[.saved view.site view.size]⟩
      | none =>
          let previous := valueInputs facts bytes
          {previous with exprs := previous.exprs ++ [offset,size]}
  | .select condition yes no =>
      let first := valueInputs (BranchFacts.assume facts condition true) yes
      let last := valueInputs (BranchFacts.assume facts condition false) no
      ⟨condition :: (first.exprs ++ last.exprs),first.values ++ last.values⟩
  | input => ⟨input.exprs,[input]⟩

theorem valueInputs_padding {facts : List Fact} {left right : Value}
    {view : ByteCanonical.RightPadView facts (.concat left right)}
    (found : padding? facts (.concat left right) = some view) :
    valueInputs facts (.concat left right) = valueInputs facts view.body := by
  rw [valueInputs,found,padding?_body found]

theorem valueInputs_prefix {facts : List Fact} {bytes : Value} {offset size : Expr}
    {view : ByteCanonical.CapturedPrefixes.View facts (.slice bytes offset size)}
    (found : prefix? facts (.slice bytes offset size) = some view) :
    valueInputs facts (.slice bytes offset size) = ⟨[view.size],[.saved view.site view.size]⟩ := by
  simp only [valueInputs,found]

/-- Legacy inline text may be reused only while it reads the same scalar
    inputs. Otherwise it could print a padding formula whose definitions the
    shared presentation graph has correctly stopped retaining. -/
def legacyCompatible (facts : List Fact) (input : Value) : Bool :=
  (valueInputs facts input).exprs == input.exprs

theorem legacyCompatible_exprs {facts : List Fact} {input : Value}
    (checked : legacyCompatible facts input = true) :
    (valueInputs facts input).exprs = input.exprs := by
  exact beq_iff_eq.mp checked

/-- Guard-free plans are the same existing Value used by emission. Exceptional
    fallbacks and all guard operands retain their original conservative inputs;
    a select refines only its own two lazy branches. Shared fallback windows
    retain the existing prefix multiplicity policy. -/
def planInputs (context : Context) (input : Plan) : SharedWindow.Inputs :=
  match CaptureValues.plain? input with
  | some bytes => valueInputs context.ranges bytes
  | none => match input with
      | .value bytes => valueInputs context.ranges bytes
      | .fallback _ => SharedWindow.presentation input
      | .concat left right => append (planInputs context left) (planInputs context right)
      | .slice bytes offset size =>
          let previous := planInputs context bytes
          {previous with exprs := previous.exprs ++ [offset,size]}
      | .select condition yes no =>
          match SharedWindow.extract? input with
          | some shared => shared.inputs
          | none =>
              let first := planInputs (context.branch condition true) yes
              let last := planInputs (context.branch condition false) no
              ⟨condition :: (first.exprs ++ last.exprs),first.values ++ last.values⟩
      | .guarded tests yes no =>
          let first := planInputs {context with assumptions := tests ++ context.assumptions} yes
          let last := planInputs context no
          ⟨tests.flatMap ByteLift.Test.exprs ++ first.exprs ++ last.exprs,
            tests.flatMap ByteLift.Test.values ++ first.values ++ last.values⟩

theorem planInputs_plain {context : Context} {input : Plan} {bytes : Value}
    (found : CaptureValues.plain? input = some bytes) :
    planInputs context input = valueInputs context.ranges bytes := by
  rw [planInputs.eq_def,found]

end Decompiler.Reading.BytePresentation
