import Decompiler.Memory.BytePathFacts

namespace Decompiler.MemoryBytes.FactIndex

open EvmSemantics MemoryRange

private theorem one_sound {env : SSA.Ref → UInt256} {expression : Expr} {range : Range}
    {value : UInt256} (computed : expression.eval env = some value)
    (inside : range.holds value) : FactsHold env [(expression,range)] := by
  intro e r member actual evaluated
  have same : (e,r) = (expression,range) := List.mem_singleton.mp member
  cases same
  have sameValue := Option.some.inj (evaluated.symm.trans computed)
  simpa [sameValue] using inside

private theorem append_sound {env : SSA.Ref → UInt256} {left right : List Fact}
    (first : FactsHold env left) (second : FactsHold env right) : FactsHold env (left ++ right) := by
  intro e r member v evaluated
  rcases List.mem_append.mp member with left | right
  · exact first e r left v evaluated
  · exact second e r right v evaluated

private theorem comparison_derived_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {opcode : UInt8} (comparison : opcode = 0x10 ∨ opcode = 0x11)
    {left right : Expr} {taken : Bool} {value : UInt256}
    (computed : (Expr.binary opcode left right).eval env = some value)
    (truth : BytePredicate.Taken taken value) :
    FactsHold env (derived (boundsWith facts) (.binary opcode left right) taken) := by
  have original := Reading.BranchFacts.related_sound env facts valid
    (.binary opcode left right) taken computed truth
  rcases comparison with rfl | rfl <;> cases taken <;>
    intro e r member v evaluated <;>
    apply original e r _ v evaluated <;>
    simpa [derived,Reading.BranchFacts.related,Reading.BranchFacts.comparison,
      or_comm,or_left_comm] using member

private theorem equality_derived_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {left right : Expr} {taken : Bool} {value : UInt256}
    (computed : (Expr.binary 0x14 left right).eval env = some value)
    (truth : BytePredicate.Taken taken value) :
    FactsHold env (derived (boundsWith facts) (.binary 0x14 left right) taken) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := eval_binary (f := UInt256.eq) rfl computed
  have relation : if taken then a.toNat = b.toNat else a.toNat ≠ b.toNat := by
    cases taken <;> by_cases equal : a.toNat = b.toNat <;>
      simp [BytePredicate.Taken,Reading.BranchFacts.Taken,UInt256.eq,equal] at truth ⊢
  cases taken with
  | true =>
      have equal : a = b := by
        apply congrArg UInt256.mk
        apply Fin.ext
        exact relation
      subst b
      have first := boundsWith_sound env facts left valid ha
      have second := boundsWith_sound env facts right valid hb
      have both := Range.meet_sound first second
      simpa [derived] using append_sound (one_sound ha both) (one_sound hb both)
  | false =>
      change a.toNat ≠ b.toNat at relation
      by_cases zeroLeft : left = numeral 0
      · have zero : a.toNat = 0 := by
          have word : a = UInt256.ofNat 0 := by simpa [zeroLeft,numeral,Expr.eval] using ha.symm
          rw [word]
          rfl
        have limit : b.toNat < UInt256.size := b.val.isLt
        have nonzero : (⟨1,UInt256.size-1⟩ : Range).holds b := by
          change 1 ≤ b.toNat ∧ b.toNat ≤ UInt256.size-1
          omega
        simpa [derived,zeroLeft] using one_sound hb nonzero
      · by_cases zeroRight : right = numeral 0
        · have zero : b.toNat = 0 := by
            have word : b = UInt256.ofNat 0 := by simpa [zeroRight,numeral,Expr.eval] using hb.symm
            rw [word]
            rfl
          have limit : a.toNat < UInt256.size := a.val.isLt
          have nonzero : (⟨1,UInt256.size-1⟩ : Range).holds a := by
            change 1 ≤ a.toNat ∧ a.toNat ≤ UInt256.size-1
            omega
          simpa [derived,zeroLeft,zeroRight] using one_sound ha nonzero
        · simp [derived,zeroLeft,zeroRight,FactsHold]

/-- The actual operand-bound producer, including comparison direction,
    equality and zero disequality, preserves the current sampled environment.
    This supplies the semantic bridge for newly decomposed OR operands. -/
theorem derived_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {expression : Expr} {taken : Bool} {value : UInt256}
    (computed : expression.eval env = some value) (truth : BytePredicate.Taken taken value) :
    FactsHold env (derived (boundsWith facts) expression taken) := by
  cases expression with
  | binary opcode left right =>
      by_cases less : opcode = 0x10
      · exact comparison_derived_sound valid (Or.inl less) computed truth
      by_cases greater : opcode = 0x11
      · exact comparison_derived_sound valid (Or.inr greater) computed truth
      by_cases equal : opcode = 0x14
      · subst opcode
        exact equality_derived_sound valid computed truth
      · simp [derived,less,greater,equal,FactsHold]
  | _ => simp [derived,FactsHold]

theorem assumeOneReference_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {condition : Expr} {taken : Bool}
    (actual : BytePredicate.Holds env condition taken) :
    FactsHold env (assumeOneReference facts condition taken) := by
  obtain ⟨value,computed,truth⟩ := BytePredicate.decompose_sound actual
    (BytePredicate.original_mem condition taken)
  let expression := (condition.predicate taken).1
  let selected := (condition.predicate taken).2
  let range : Range := if selected then ⟨1,UInt256.size-1⟩ else .exact 0
  have inside : range.holds value := by
    have limit : value.toNat < UInt256.size := value.val.isLt
    change BytePredicate.Taken selected value at truth
    change (if selected then (⟨1,UInt256.size-1⟩ : Range) else .exact 0).holds value
    by_cases branch : selected = true
    · have nonzero : value.toNat ≠ 0 := by
        simpa [BytePredicate.Taken,Reading.BranchFacts.Taken,branch] using truth
      simp only [branch,↓reduceIte]
      change 1 ≤ value.toNat ∧ value.toNat ≤ UInt256.size-1
      omega
    · have branch : selected = false := by
        cases observed : selected with
        | false => rfl
        | true => exact False.elim (branch observed)
      have zero : value.toNat = 0 := by
        simpa [BytePredicate.Taken,Reading.BranchFacts.Taken,branch] using truth
      simp only [branch,Bool.false_eq_true,↓reduceIte]
      change 0 ≤ value.toNat ∧ value.toNat ≤ 0
      omega
  have fresh : FactsHold env ((expression,range) :: facts) :=
    append_sound (one_sound computed inside) valid
  exact append_sound (derived_sound fresh computed truth) fresh

theorem Context.assumeOne_sound {env : SSA.Ref → UInt256} {context : Context}
    (valid : FactsHold env context.facts) {condition : Expr} {taken : Bool}
    (actual : BytePredicate.Holds env condition taken) :
    FactsHold env (context.assumeOne condition taken).facts := by
  rw [Context.assumeOne_facts]
  exact assumeOneReference_sound valid actual

theorem assumeReference_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {condition : Expr} {taken : Bool}
    (actual : BytePredicate.Holds env condition taken) :
    FactsHold env (assumeReference facts condition taken) := by
  have fold : ∀ (atoms : List (Expr × Bool)) (facts : List Fact),
      FactsHold env facts → (∀ atom ∈ atoms, BytePredicate.Holds env atom.1 atom.2) →
      FactsHold env (atoms.foldl
        (fun current atom => assumeOneReference current atom.1 atom.2) facts) := by
    intro atoms
    induction atoms with
    | nil => intro facts known _; exact known
    | cons atom atoms ih =>
        intro facts known selected
        exact ih _ (assumeOneReference_sound known (selected atom (by simp)))
          (fun other member => selected other (List.mem_cons_of_mem _ member))
  exact fold _ _ valid (fun _ member => BytePredicate.decompose_sound actual member)

/-- Soundness covers the production indexed refiner and every new child
    comparison. Its premise is the full source condition's successful value,
    so a failed or unexecuted expression cannot manufacture branch facts. -/
theorem Context.assume_sound {env : SSA.Ref → UInt256} {context : Context}
    (valid : FactsHold env context.facts) {condition : Expr} {taken : Bool}
    (actual : BytePredicate.Holds env condition taken) :
    FactsHold env (context.assume condition taken).facts := by
  rw [Context.assume_facts]
  exact assumeReference_sound valid actual

theorem Context.path_sound {env : SSA.Ref → UInt256} {context : Context}
    (valid : FactsHold env context.facts) {guards : List (Expr × Bool)}
    (actual : ∀ guard ∈ guards, BytePredicate.Holds env guard.1 guard.2) :
    FactsHold env (context.path guards).facts := by
  induction guards generalizing context with
  | nil => exact valid
  | cons guard guards ih =>
      simp only [Context.path,List.foldl_cons]
      exact ih (Context.assume_sound valid (actual guard (by simp)))
        (fun other member => actual other (List.mem_cons_of_mem _ member))

end Decompiler.MemoryBytes.FactIndex
