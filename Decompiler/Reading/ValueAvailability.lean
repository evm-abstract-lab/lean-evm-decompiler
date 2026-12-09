import Decompiler.Reading.BranchFacts

namespace Decompiler.Reading.ValueAvailability

open EvmSemantics MemoryBytes

/-- Scope checking uses the actual byte Value accepted by the renderer and
    demand graph. Each scalar, capture, source snapshot, and region version must have
    permission in this path's facts. A lazy choice keeps its two environments
    separate; branch-local availability is never unioned at the parent. -/
def check (scalar : List Fact → Expr → Bool) (capture read : List Fact → Nat → Bool)
    (region : List Fact → RegionRef → Bool) (facts : List Fact) : Value → Bool
  | .empty => true
  | .word expression | .byte expression | .zero expression => scalar facts expression
  | .saved site size => scalar facts size && capture facts site
  | .region reference size => scalar facts size && region facts reference
  | .returnedPrefix site capacity => scalar facts capacity && read facts site
  | .source _ site offset size | .storageWords site offset size =>
      scalar facts offset && scalar facts size && read facts site
  | .concat left right => check scalar capture read region facts left && check scalar capture read region facts right
  | .slice bytes offset size =>
      check scalar capture read region facts bytes && scalar facts offset && scalar facts size
  | .select condition yes no =>
      scalar facts condition &&
        check scalar capture read region (BranchFacts.assume facts condition true) yes &&
        check scalar capture read region (BranchFacts.assume facts condition false) no
  | .imageWrite previous start _ bytes =>
      check scalar capture read region facts previous && scalar facts start && check scalar capture read region facts bytes
  | .imageSlice previous start size =>
      scalar facts start && scalar facts size && check scalar capture read region facts previous

/-- Source-snapshot or saved-capture permission cannot authorize an absent
    region parameter, even when their numeric source PC equals its header. -/
theorem check_region_unavailable (scalar : List Fact → Expr → Bool)
    (capture read : List Fact → Nat → Bool) (region : List Fact → RegionRef → Bool)
    (facts : List Fact) (reference : RegionRef) (size : Expr)
    (absent : region facts reference = false) :
    check scalar capture read region facts (.region reference size) = false := by
  simp [check,absent]

/-- A scope contract for the existing Value evaluator, not a second byte
    language. A select follows its actual successful predicate evaluation;
    a failed predicate needs no branch binding. Every selected context is
    known true in the supplied environment, and each accessed kind has its
    corresponding permission. Eager children are conservatively checked even
    if an earlier failed evaluation could prevent reaching them. -/
def Scoped (env : Environment) (scalar : List Fact → Expr → Bool)
    (capture read : List Fact → Nat → Bool) (region : List Fact → RegionRef → Bool)
    (facts : List Fact) : Value → Prop
  | .empty => FactsHold env.words facts
  | .word expression | .byte expression | .zero expression =>
      FactsHold env.words facts ∧ scalar facts expression = true
  | .saved site size =>
      FactsHold env.words facts ∧ scalar facts size = true ∧ capture facts site = true
  | .region reference size =>
      FactsHold env.words facts ∧ scalar facts size = true ∧ region facts reference = true
  | .returnedPrefix site capacity =>
      FactsHold env.words facts ∧ scalar facts capacity = true ∧ read facts site = true
  | .source _ site offset size | .storageWords site offset size =>
      FactsHold env.words facts ∧ scalar facts offset = true ∧
        scalar facts size = true ∧ read facts site = true
  | .concat left right => Scoped env scalar capture read region facts left ∧
      Scoped env scalar capture read region facts right
  | .slice bytes offset size => Scoped env scalar capture read region facts bytes ∧
      FactsHold env.words facts ∧ scalar facts offset = true ∧ scalar facts size = true
  | .select condition yes no =>
      FactsHold env.words facts ∧ scalar facts condition = true ∧
        ∀ word, condition.eval env.words = some word →
          if word.toNat = 0 then
            Scoped env scalar capture read region (BranchFacts.assume facts condition false) no
          else Scoped env scalar capture read region (BranchFacts.assume facts condition true) yes
  | .imageWrite previous start _ bytes =>
      Scoped env scalar capture read region facts previous ∧ FactsHold env.words facts ∧
        scalar facts start = true ∧ Scoped env scalar capture read region facts bytes
  | .imageSlice previous start size =>
      FactsHold env.words facts ∧ scalar facts start = true ∧ scalar facts size = true ∧
        Scoped env scalar capture read region facts previous

/-- Soundness of the same Boolean checker used before admitting a normalized
    candidate. The callback permissions still need their frontend meaning:
    scalar definitions, captures, source snapshots and region versions must actually exist at
    this consumer. Total evaluation in a mathematical environment is not a
    substitute for any of those permissions. -/
theorem check_sound (env : Environment) (scalar : List Fact → Expr → Bool)
    (capture read : List Fact → Nat → Bool) (region : List Fact → RegionRef → Bool)
    (facts : List Fact) (valid : FactsHold env.words facts) (value : Value)
    (checked : check scalar capture read region facts value = true) :
    Scoped env scalar capture read region facts value := by
  induction value generalizing facts with
  | empty => exact valid
  | word expression | byte expression | zero expression => exact ⟨valid,checked⟩
  | saved site size | region reference size =>
      have allowed := Bool.and_eq_true_iff.mp checked
      exact ⟨valid,allowed.1,allowed.2⟩
  | returnedPrefix site capacity =>
      have allowed := Bool.and_eq_true_iff.mp checked
      exact ⟨valid,allowed.1,allowed.2⟩
  | source kind site offset size | storageWords site offset size =>
      have allowed := Bool.and_eq_true_iff.mp checked
      have words := Bool.and_eq_true_iff.mp allowed.1
      exact ⟨valid,words.1,words.2,allowed.2⟩
  | concat left right ih jh =>
      have allowed := Bool.and_eq_true_iff.mp checked
      exact ⟨ih facts valid allowed.1,jh facts valid allowed.2⟩
  | slice bytes offset size ih =>
      have allowed := Bool.and_eq_true_iff.mp checked
      have first := Bool.and_eq_true_iff.mp allowed.1
      exact ⟨ih facts valid first.1,valid,first.2,allowed.2⟩
  | select condition yes no ih jh =>
      have allowed := Bool.and_eq_true_iff.mp checked
      have first := Bool.and_eq_true_iff.mp allowed.1
      refine ⟨valid,first.1,?_⟩
      intro word evaluated
      by_cases zero : word.toNat = 0
      · simp only [zero,↓reduceIte]
        exact jh _ (BranchFacts.assume_sound env.words facts valid condition false evaluated zero) allowed.2
      · simp only [zero,↓reduceIte]
        exact ih _ (BranchFacts.assume_sound env.words facts valid condition true evaluated zero) first.2
  | imageWrite previous start words bytes ih jh =>
      have allowed := Bool.and_eq_true_iff.mp checked
      have first := Bool.and_eq_true_iff.mp allowed.1
      exact ⟨ih facts valid first.1,valid,first.2,jh facts valid allowed.2⟩
  | imageSlice previous start size ih =>
      have allowed := Bool.and_eq_true_iff.mp checked
      have first := Bool.and_eq_true_iff.mp allowed.1
      exact ⟨valid,first.1,first.2,ih facts valid allowed.2⟩

end Decompiler.Reading.ValueAvailability
