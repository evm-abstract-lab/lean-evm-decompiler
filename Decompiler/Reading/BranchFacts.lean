import Decompiler.Memory.ByteContext

namespace Decompiler.Reading.BranchFacts

open EvmSemantics MemoryBytes MemoryRange

@[simp] private theorem zero_nat : (UInt256.ofNat 0).toNat = 0 := rfl
@[simp] private theorem one_nat : (UInt256.ofNat 1).toNat = 1 := rfl

def Taken (yes : Bool) (value : UInt256) : Prop :=
  if yes then value.toNat ≠ 0 else value.toNat = 0

def comparison (facts : List Fact) (left right : Expr) (less : Bool) : List Fact :=
  let a := boundsWith facts left
  let b := boundsWith facts right
  if less then [(left,(a.refineLt b).1),(right,(a.refineLt b).2)]
  else [(right,(b.refineLe a).1),(left,(b.refineLe a).2)]

private theorem singleton_sound (env : SSA.Ref → UInt256) (expression : Expr)
    (range : Range) {value : UInt256} (computed : expression.eval env = some value)
    (inside : range.holds value) : FactsHold env [(expression,range)] := by
  intro e r member actual evaluated
  have same : e = expression ∧ r = range := by simpa only [List.mem_singleton,Prod.mk.injEq] using member
  rcases same with ⟨same,rfl⟩
  subst e
  have actualEq := Option.some.inj (evaluated.symm.trans computed)
  simpa [actualEq] using inside

private theorem append_sound {env : SSA.Ref → UInt256} {left right : List Fact}
    (first : FactsHold env left) (second : FactsHold env right) : FactsHold env (left ++ right) := by
  intro e r member v evaluated
  rcases List.mem_append.mp member with h | h
  · exact first e r h v evaluated
  · exact second e r h v evaluated

theorem comparison_sound (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (left right : Expr) (less : Bool) {a b : UInt256}
    (hl : left.eval env = some a) (hr : right.eval env = some b)
    (taken : if less then a.toNat < b.toNat else b.toNat ≤ a.toNat) :
    FactsHold env (comparison facts left right less) := by
  have first := boundsWith_sound env facts left valid hl
  have second := boundsWith_sound env facts right valid hr
  cases less with
  | true =>
    have refined := Range.refineLt_sound first second taken
    exact append_sound (singleton_sound env left _ hl refined.1) (singleton_sound env right _ hr refined.2)
  | false =>
    have refined := Range.refineLe_sound second first taken
    exact append_sound (singleton_sound env right _ hr refined.1) (singleton_sound env left _ hl refined.2)

def related (facts : List Fact) : Expr → Bool → List Fact
  | .binary 0x10 left right,yes => comparison facts left right yes
  | .binary 0x11 left right,yes => comparison facts right left yes
  | .unary 0x15 condition,yes => related facts condition (!yes)
  | _,_ => []

private theorem lt_taken (left right : UInt256) (yes : Bool)
    (taken : Taken yes (UInt256.lt left right)) :
    if yes then left.toNat < right.toNat else right.toNat ≤ left.toNat := by
  cases yes <;> by_cases less : left.toNat < right.toNat <;>
    simp [Taken,UInt256.lt,less] at taken ⊢ <;> omega

private theorem gt_taken (left right : UInt256) (yes : Bool)
    (taken : Taken yes (UInt256.gt left right)) :
    if yes then right.toNat < left.toNat else left.toNat ≤ right.toNat := by
  cases yes <;> by_cases less : right.toNat < left.toNat <;>
    simp [Taken,UInt256.gt,less] at taken ⊢ <;> omega

private theorem zero_taken (value : UInt256) (yes : Bool)
    (taken : Taken yes (UInt256.isZero value)) : Taken (!yes) value := by
  cases yes <;> by_cases zero : value.toNat = 0 <;>
    simp [Taken,UInt256.isZero,zero] at *

theorem related_sound (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (condition : Expr) (yes : Bool) {value : UInt256}
    (computed : condition.eval env = some value) (taken : Taken yes value) :
    FactsHold env (related facts condition yes) := by
  fun_induction related facts condition yes generalizing value with
  | case1 left right yes =>
    obtain ⟨a,b,ha,hb,rfl⟩ := eval_binary (f := UInt256.lt) rfl computed
    exact comparison_sound env facts valid left right yes ha hb (lt_taken a b yes taken)
  | case2 left right yes =>
    obtain ⟨a,b,ha,hb,rfl⟩ := eval_binary (f := UInt256.gt) rfl computed
    exact comparison_sound env facts valid right left yes hb ha (gt_taken a b yes taken)
  | case3 condition yes ih =>
    obtain ⟨a,ha,rfl⟩ := eval_unary (f := UInt256.isZero) rfl computed
    exact ih ha (zero_taken a yes taken)
  | case4 => simp [FactsHold]

def assume (facts : List Fact) (condition : Expr) (yes : Bool) : List Fact :=
  let range : Range := if yes then ⟨1,UInt256.size-1⟩ else .exact 0
  (condition,range) :: (related facts condition yes ++ facts)

/-- Every range added below a source selection is justified by the actual
    selected boolean value. Opposite branches obtain separate fact lists. -/
theorem assume_sound (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (condition : Expr) (yes : Bool) {value : UInt256}
    (computed : condition.eval env = some value) (taken : Taken yes value) :
    FactsHold env (assume facts condition yes) := by
  have rest := append_sound (related_sound env facts valid condition yes computed taken) valid
  unfold assume
  apply append_sound (left := [(condition,if yes then ⟨1,UInt256.size-1⟩ else Range.exact 0)])
    (right := related facts condition yes ++ facts) (second := rest)
  apply singleton_sound env condition _ computed
  have limit := value.val.isLt
  change value.toNat < UInt256.size at limit
  cases yes <;> simp only [Taken,Bool.false_eq_true,↓reduceIte] at taken ⊢
  · simp only [Range.holds,Range.contains,Range.exact]
    omega
  · simp only [Range.holds,Range.contains]
    omega

end Decompiler.Reading.BranchFacts
