import Decompiler.Reading.CaptureValues
import Decompiler.Reading.BranchFacts

namespace Decompiler.Reading.CapturePaths

open EvmSemantics MemoryBytes

/-- A later lazy choice can justify a binding which was unavailable at the
    unconditional join. Each query supplies its own facts; no conditional
    capture is added to the global availability intersection. -/
abbrev Lookup := List Fact → CaptureValues.Lookup

def Holds (env : Environment) (lookup : Lookup) : Prop :=
  ∀ facts, FactsHold env.words facts → CaptureValues.Holds env (lookup facts)

def expand (lookup : Lookup) (facts : List Fact) : Value → Value
  | .saved site size => match lookup facts site with
      | none => .saved site size
      | some bytes => .slice bytes (numeral 0) size
  | .concat left right => .concat (expand lookup facts left) (expand lookup facts right)
  | .slice bytes offset size => .slice (expand lookup facts bytes) offset size
  | .select condition yes no => .select condition
      (expand lookup (BranchFacts.assume facts condition true) yes)
      (expand lookup (BranchFacts.assume facts condition false) no)
  | .imageWrite previous offset words bytes =>
      .imageWrite (expand lookup facts previous) offset words (expand lookup facts bytes)
  | .imageSlice previous offset size => .imageSlice (expand lookup facts previous) offset size
  | other => other

/-- The exact production traversal preserves partiality and all bytes. Its
    only additional capture equations are justified in the actually selected
    branch, with the other branch's assumptions kept separate. -/
theorem expand_sound (env : Environment) (lookup : Lookup) (captured : Holds env lookup)
    (facts : List Fact) (valid : FactsHold env.words facts) (value : Value) :
    ByteNormalize.Same ((expand lookup facts value).eval env) (value.eval env) := by
  induction value generalizing facts with
  | saved site size =>
      cases found : lookup facts site with
      | none => simpa [expand,found] using (ByteNormalize.Same.refl ((Value.saved site size).eval env))
      | some bytes =>
        have same := (captured facts valid site bytes found).slice
          (some (UInt256.ofNat 0)) (size.eval env.words)
        simpa [expand,found,Value.eval,numeral,Expr.eval] using same
  | concat left right ih jh => exact (ih facts valid).concat (jh facts valid)
  | slice bytes offset size ih => exact (ih facts valid).slice _ _
  | select condition yes no ih jh =>
      cases evaluated : condition.eval env.words with
      | none => simp only [expand,Value.eval,evaluated]; exact .failed
      | some word =>
        by_cases zero : word.toNat = 0
        · have localFacts := BranchFacts.assume_sound env.words facts valid condition false evaluated zero
          simpa [expand,Value.eval,evaluated,zero] using jh _ localFacts
        · have localFacts := BranchFacts.assume_sound env.words facts valid condition true evaluated zero
          simpa [expand,Value.eval,evaluated,zero] using ih _ localFacts
  | imageWrite previous offset words bytes ih jh => exact (ih facts valid).write (jh facts valid) _ _
  | imageSlice previous offset size ih => exact (ih facts valid).query _ _
  | empty | word | byte | zero | source | region | returnedPrefix | storageWords => exact .refl _

def input (facts : List Fact) (names : ScalarNames.Names) (bind : SSA.Ref → Option Expr)
    (lookup : Lookup) (value : Value) : Value :=
  expand lookup facts (CaptureValues.prepare names bind value)

def rewriteReport (facts : List Fact) (names : ScalarNames.Names)
    (bind : SSA.Ref → Option Expr) (lookup : Lookup)
    (resolve : ByteCanonical.WordBytes) (value : Value) : Analysis.FixedPoint.Result Value :=
  ByteCanonical.canonicalizeReport facts resolve (input facts names bind lookup value)

def rewrite (facts : List Fact) (names : ScalarNames.Names)
    (bind : SSA.Ref → Option Expr) (lookup : Lookup)
    (resolve : ByteCanonical.WordBytes) (value : Value) : Value :=
  ByteCanonical.canonicalize facts resolve (input facts names bind lookup value)

theorem rewrite_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (names : ScalarNames.Names)
    (named : ScalarNames.Agrees env.words names) (bind : SSA.Ref → Option Expr)
    (bound : ∀ ref expression, bind ref = some expression →
      expression.eval env.words = some (env.words ref))
    (lookup : Lookup) (captured : Holds env lookup) (resolve : ByteCanonical.WordBytes)
    (resolved : resolve.Holds env) (value : Value) :
    ByteNormalize.Same ((rewrite facts names bind lookup resolve value).eval env) (value.eval env) := by
  unfold rewrite input
  have same := (ByteCanonical.canonicalize_same env facts valid resolve resolved
    (expand lookup facts (CaptureValues.prepare names bind value))).trans
    (expand_sound env lookup captured facts valid (CaptureValues.prepare names bind value))
  rw [CaptureValues.prepare_eval env names named bind bound value] at same
  exact same

end Decompiler.Reading.CapturePaths
