import Decompiler.Memory.ByteFacts

namespace Decompiler.MemoryBytes

open EvmSemantics MemoryRange

/-- Path refinements apply to exact definitions in the current environment.
    A structural match alone does not establish this obligation. -/
def FactsHold (env : SSA.Ref → UInt256) (facts : List Fact) : Prop :=
  ∀ e range, (e,range) ∈ facts → ∀ value, e.eval env = some value → range.holds value

theorem refineBounds_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    {e : Expr} {initial : Range} {value : UInt256}
    (valid : FactsHold env facts) (actual : e.eval env = some value)
    (known : initial.holds value) : (refineBounds facts e initial).holds value := by
  induction facts generalizing initial with
  | nil => exact known
  | cons fact rest ih =>
    have tail : FactsHold env rest := fun x r member v h => valid x r (List.mem_cons_of_mem _ member) v h
    simp only [refineBounds,List.foldl_cons]
    apply ih tail
    by_cases same : fact.1 = e
    · simp only [beq_iff_eq,ite_eq_left same]
      have factKnown := valid fact.1 fact.2 (by simp) value (same ▸ actual)
      exact Range.meet_sound known factKnown
    · simpa only [beq_iff_eq,ite_eq_right same] using known

/-- Conditional interval soundness: only the additional branch facts are
    premises; all recursive arithmetic and meet operations are proved here. -/
theorem boundsWith_sound (env : SSA.Ref → UInt256) (facts : List Fact) (e : Expr)
    (valid : FactsHold env facts) {value : UInt256}
    (actual : e.eval env = some value) : (boundsWith facts e).holds value := by
  fun_induction boundsWith facts e generalizing value with
  | case1 n =>
    apply refineBounds_sound valid actual
    have same : value = n := by simpa [Expr.eval] using actual.symm
    subst value
    exact Range.exact_contains _
  | case2 a ih =>
    apply refineBounds_sound valid actual
    obtain ⟨x,hx,rfl⟩ := eval_unary (f := UInt256.isZero) rfl actual
    exact Range.isZero_sound (ih hx)
  | case3 a b ih jh =>
    apply refineBounds_sound valid actual
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.add) rfl actual
    exact Range.add_sound (ih hx) (jh hy)
  | case4 a b ih jh =>
    apply refineBounds_sound valid actual
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.mul) rfl actual
    exact Range.mul_sound (ih hx) (jh hy)
  | case5 a b ih jh =>
    apply refineBounds_sound valid actual
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.sub) rfl actual
    exact Range.sub_sound (ih hx) (jh hy)
  | case6 a b ih jh =>
    apply refineBounds_sound valid actual
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.div) rfl actual
    exact Range.div_sound (ih hx) (jh hy)
  | case7 a b ih jh =>
    apply refineBounds_sound valid actual
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.lt) rfl actual
    exact Range.lt_sound (ih hx) (jh hy)
  | case8 a b ih jh =>
    apply refineBounds_sound valid actual
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.eq) rfl actual
    exact Range.eq_sound (ih hx) (jh hy)
  | case9 a b ih jh =>
    apply refineBounds_sound valid actual
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.land) rfl actual
    exact Range.land_sound (ih hx) (jh hy)
  | case10 shift a ih =>
    apply refineBounds_sound valid actual
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := fun shift value => UInt256.shiftRight value shift) rfl actual
    have same : x = shift := by simpa [Expr.eval] using hx.symm
    subst x
    by_cases large : shift.toNat ≥ 256
    · rw [ite_eq_left large,UInt256.shiftRight,ite_eq_left large]
      exact Range.exact_contains 0
    · have inside := ih hy
      change (boundsWith facts a).lo ≤ y.toNat ∧ y.toNat ≤ (boundsWith facts a).hi at inside
      simp only [UInt256.shiftRight,large,ite_false,Range.holds,Range.contains]
      change 0 ≤ (y.toNat >>> shift.toNat)%UInt256.size ∧
        (y.toNat >>> shift.toNat)%UInt256.size ≤ (boundsWith facts a).hi / 2^shift.toNat
      refine ⟨Nat.zero_le _,?_⟩
      exact Nat.le_trans (Nat.mod_le _ _) (by
        simpa [Nat.shiftRight_eq_div_pow] using Nat.div_le_div_right inside.2)
  | case11 => exact refineBounds_sound valid actual (Range.top_holds _)

end Decompiler.MemoryBytes
