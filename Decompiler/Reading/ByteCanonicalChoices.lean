import Decompiler.Reading.BranchFacts
import Decompiler.Memory.ByteNormalizeFacts

namespace Decompiler.Reading.ByteCanonical.Choices

open MemoryBytes MemoryBytes.ByteNormalize

/-- A fact about the result of a partial expression does not prove that the
    expression succeeds. Drop a decision only when it is also scalar-total;
    otherwise retain the original lazy choice and its possible failure. -/
def selectUnder (facts : List Fact) (condition : Expr) (yes no : Value) : Value :=
  if ByteQuery.scalarTotal condition then
    if (boundsWith facts condition).hi = 0 then no
    else if 0 < (boundsWith facts condition).lo then yes
    else choose condition yes no
  else choose condition yes no

theorem selectUnder_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (condition : Expr) (yes no : Value) :
    Same ((selectUnder facts condition yes no).eval env)
      ((Value.select condition yes no).eval env) := by
  unfold selectUnder
  split
  · rename_i total
    obtain ⟨value,computed⟩ := ByteQuery.scalarTotal_sound env.words condition total
    have inside := boundsWith_sound env.words facts condition valid computed
    change (boundsWith facts condition).lo ≤ value.toNat ∧
      value.toNat ≤ (boundsWith facts condition).hi at inside
    split
    · rename_i bound
      have zero : value.toNat = 0 := by omega
      simp [Value.eval,computed,zero]
      exact .refl _
    · split
      · rename_i bound
        have positive : value.toNat ≠ 0 := by omega
        simpa [Value.eval,computed,positive] using Same.refl (yes.eval env)
      · exact choose_sound env condition yes no
  · exact choose_sound env condition yes no

/-- Two neighboring choices with the same already sampled condition can
    share one decision. Neither payload is duplicated or evaluated on the
    unselected path, so the transformation does not grow a condition tree. -/
def append (left right : Value) : Value :=
  match left,right with
  | .select condition yes no,.select other first last =>
      if condition = other then .select condition (.concat yes first) (.concat no last)
      else .concat left right
  | _,_ => .concat left right

theorem concat_select_eval (env : Environment) (condition : Expr)
    (yes no first last : Value) :
    (Value.select condition (.concat yes first) (.concat no last)).eval env =
      (Value.concat (.select condition yes no) (.select condition first last)).eval env := by
  cases computed : condition.eval env.words with
  | none => simp [Value.eval,computed]
  | some value =>
    by_cases zero : value.toNat = 0 <;> simp [Value.eval,computed,zero]

theorem append_same (env : Environment) (left right : Value) :
    Same ((append left right).eval env) ((Value.concat left right).eval env) := by
  unfold append
  split
  · rename_i condition yes no other first last
    split
    · rename_i equal
      subst other
      rw [concat_select_eval]
      exact .refl _
    · exact .refl _
  · exact .refl _

/-- Specialize choices wherever they occur, including below an outer slice
    or a recovered word source. A parent choice supplies separate path facts
    to its children. Unknown choices are kept; there is no unconditional
    distribution that copies the surrounding expression into every branch. -/
def specialize (facts : List Fact) : Value → Value
  | .select condition yes no =>
      selectUnder facts condition
        (specialize (BranchFacts.assume facts condition true) yes)
        (specialize (BranchFacts.assume facts condition false) no)
  | .concat left right => append (specialize facts left) (specialize facts right)
  | .slice value offset size => .slice (specialize facts value) offset size
  | .imageWrite previous start words value =>
      .imageWrite (specialize facts previous) start words (specialize facts value)
  | .imageSlice previous start size => .imageSlice (specialize facts previous) start size
  | value => value

theorem specialize_same (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (value : Value) :
    Same ((specialize facts value).eval env) (value.eval env) := by
  induction value generalizing facts with
  | select condition yes no ih jh =>
    apply (selectUnder_same env facts valid condition _ _).trans
    cases computed : condition.eval env.words with
    | none => simp only [Value.eval,computed]; exact .failed
    | some value =>
      by_cases zero : value.toNat = 0
      · simp [Value.eval,computed,zero]
        exact jh _ (BranchFacts.assume_sound env.words facts valid condition false computed zero)
      · simp [Value.eval,computed,zero]
        exact ih _ (BranchFacts.assume_sound env.words facts valid condition true computed zero)
  | concat left right ih jh =>
    exact (append_same env _ _).trans ((ih facts valid).concat (jh facts valid))
  | slice value offset size ih => exact (ih facts valid).slice (offset.eval env.words) (size.eval env.words)
  | imageWrite previous start words value ih jh =>
    exact (ih facts valid).write (jh facts valid) (start.eval env.words) words
  | imageSlice previous start size ih => exact (ih facts valid).query (start.eval env.words) (size.eval env.words)
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords => exact .refl _

end Decompiler.Reading.ByteCanonical.Choices
