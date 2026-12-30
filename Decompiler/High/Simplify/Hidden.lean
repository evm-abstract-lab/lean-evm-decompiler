import Decompiler.High.Simplify.Fragment

/-!
An environment read may be evaluated directly at its original position.
Its result is unknown. Hiding its name requires a fresh binding and a
checked continuation, including all price operands.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High

theorem Extension.hide (n : Nat) (w : Scalar) :
    Extension {} (Scope.hide n) [(n,w)] [] where
  table := rfl
  grows := Nat.zero_le _
  left := by simp [Scope.hide]
  right := by simp
  nonempty := by simp
  agrees := by
    intro x y same i
    by_cases h : i = n
    · subst i
      simp [Scope.hide, Scope.visible, Scope.tracks]
    · have agree := same i
      simpa [Scope.hide, Scope.visible, Scope.tracks, List.lookup, h, Ne.symm h, beq_eq_false_iff_ne.mpr h] using agree

/-- These edits precede outlining and substitution. Only omitted
    results can differ, so nested projections need no lookup table. -/
structure Omissions where
  limit : Nat := 0
  ids : List Nat := []

def Omissions.scope (o : Omissions) : Scope :=
  {limit := o.limit, omitted := o.ids}

theorem Omissions.visible {o : Omissions} {x y : Locals} :
    o.scope.agree x y ↔ ∀ i, i ∉ o.ids → x.lookup i = y.lookup i := by
  simp [Scope.agree,scope,Scope.visible,Scope.tracks]
  exact forall_congr' fun i => by
    have off : (∀ k ∈ o.ids, ¬ k = i) ↔ i ∉ o.ids :=
      ⟨fun h mem => h i mem rfl,fun h k mem e => h (e ▸ mem)⟩
    rw [off]

/-- The prefix binds identical locals on both machines. Even a
    shadowed name cannot expose an omitted value. -/
theorem Omissions.prepend {o : Omissions} {x y : Locals} (same : o.scope.agree x y) (zs : Locals) :
    o.scope.agree (zs++x) (zs++y) := by
  apply visible.mpr
  intro i free
  simp [List.lookup_append,visible.mp same i free]

/-- The source installs all outputs, while the target discards them. -/
def Omissions.hide (o : Omissions) (ids : List Nat) : Omissions :=
  ⟨max o.limit (ids.foldr Nat.max 0 + 1), ids ++ o.ids⟩

private theorem below {ids : List Nat} {i : Nat} (mem : i ∈ ids) :
    i ≤ ids.foldr Nat.max 0 := by
  induction ids with
  | nil => contradiction
  | cons n ns ih =>
    rcases List.mem_cons.mp mem with rfl|more
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih more) (Nat.le_max_right ..)

theorem Extension.hideNames {o : Omissions} {ids : List Nat} {xs : Locals}
    (names : xs.map Prod.fst = ids) (used : ids ≠ []) :
    Extension o.scope (o.hide ids).scope xs [] where
  table := rfl
  grows := Nat.le_max_left ..
  left i mem := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (below (names ▸ mem))) (Nat.le_max_right ..)
  right := by simp
  nonempty e := used (names.symm.trans (by rw [e]; rfl))
  agrees := by
    intro x y same
    apply Omissions.visible.mpr
    intro i free
    simp only [Omissions.hide,List.mem_append,not_or] at free
    have miss : xs.lookup i = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      exact bne_iff_ne.mpr (fun eq => free.1 (names ▸ List.mem_map.mpr ⟨p,hp,eq.symm⟩))
    simp [List.lookup_append,miss,Omissions.visible.mp same i free.2]

/-- The continuation can use one of the two results. Even a price
    operand referring to a previous omission must remain hidden. -/
def Omissions.single (o : Omissions) (n m : Nat) (first : Bool) : Omissions :=
  ⟨max o.limit (max n m + 1), (if first then m else n)::o.ids⟩

theorem Extension.single {o : Omissions} (n m : Nat) (first : Bool) (v w : Scalar) :
    Extension o.scope (o.single n m first).scope [(n,v),(m,w)] [((if first then n else m),(if first then v else w))] where
  table := rfl
  grows := Nat.le_max_left ..
  left i mem := by
    simp at mem
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ?_) (Nat.le_max_right ..)
    rcases mem with rfl|rfl
    · exact Nat.le_max_left ..
    · exact Nat.le_max_right ..
  right i mem := by
    simp at mem
    subst i
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ?_) (Nat.le_max_right ..)
    cases first
    · exact Nat.le_max_right ..
    · exact Nat.le_max_left ..
  nonempty := by simp
  agrees := by
    intro x y same
    apply Omissions.visible.mpr
    intro i free
    simp only [Omissions.single,List.mem_cons,not_or] at free
    have eq := Omissions.visible.mp same i free.2
    have off := beq_eq_false_iff_ne.mpr free.1
    cases first <;> simp only [Bool.false_eq_true, ↓reduceIte] at off <;>
      simp [List.lookup,eq,off]

end Decompiler.High.Simplify
