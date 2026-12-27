import Init.Data.List.Sort.Lemmas

/-!
An opaque jump consumes the existing implicit stack tail as well as the
explicit outgoing words. A discovery order can reverse when live roots
are collected for the next pass. Represent just these implicit depths
in ascending stack order, retaining multiplicity.
-/
namespace Decompiler.Reading

/-- The order used at both implicit-tail roots of the finalizer. -/
def stackDepths (ds : List Nat) : List Nat := ds.mergeSort

theorem stackDepths_perm (ds : List Nat) : (stackDepths ds).Perm ds :=
  List.mergeSort_perm ds _

private theorem sorted_depths (ds : List Nat) :
    (stackDepths ds).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (fun _ _ _ a b => by simp at a b ⊢; omega)
    (fun a b => by simp; omega) ds
  simpa [stackDepths] using h

theorem stackDepths_canonical {ds es : List Nat} (same : ds.Perm es) :
    stackDepths ds = stackDepths es := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) _ (sorted_depths _) (sorted_depths _)
  · exact (stackDepths_perm ds).trans (same.trans (stackDepths_perm es).symm)
  · exact fun _ _ _ _ => Nat.le_antisymm

theorem stackDepths_idem (ds : List Nat) :
    stackDepths (stackDepths ds) = stackDepths ds :=
  stackDepths_canonical (stackDepths_perm ds)

theorem stackDepths_filter {ds es : List Nat} (same : ds.Perm es) (skip : Nat) :
    stackDepths (ds.filter (skip ≤ ·)) = stackDepths (es.filter (skip ≤ ·)) :=
  stackDepths_canonical (same.filter _)

theorem stackDepths_append {α : Type} (words : List α) (entry : Nat → α) (ds : List Nat) :
    (words ++ (stackDepths ds).map entry).Perm (words ++ ds.map entry) :=
  ((stackDepths_perm ds).map entry).append_left words

end Decompiler.Reading
