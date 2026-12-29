import Decompiler.Memory.CooperativeRange

namespace Decompiler.MemoryBytes.CooperativeRange

private abbrev Bucket := Std.DHashMap.Internal.AssocList Nat (fun _ => MemoryRange.Range)

private def sameBucket : Bucket → Bucket → Bool
  | .nil, .nil => true
  | .cons key value rest, .cons other candidate tail =>
    key == other && decide (value = candidate) && sameBucket rest tail
  | _, _ => false

private theorem sameBucket_iff (left right : Bucket) : sameBucket left right = true ↔ left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp [sameBucket]
  | cons key value rest ih =>
    cases right with
    | nil => simp [sameBucket]
    | cons other candidate tail =>
      by_cases equal : key = other
      · subst other
        simp [sameBucket,ih]
      · simp [sameBucket,equal]

private instance : DecidableEq Bucket := fun left right =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) left right fun _ =>
    if equal : sameBucket left right = true then isTrue ((sameBucket_iff left right).mp equal)
    else isFalse fun proof => equal ((sameBucket_iff left right).mpr proof)

/-- Structural equality is intentionally stronger than pointwise equality of
    lookups. In particular, no theorem about which keys a byte solver, retry,
    closure or publication might read is required for a hit. -/
private def representation (table : Table) : Nat × Array Bucket :=
  (table.inner.inner.size, table.inner.inner.buckets)

private theorem representation_injective (left right : Table)
    (same : representation left = representation right) : left = right := by
  rcases left with ⟨⟨⟨ls,lb⟩,lw⟩⟩
  rcases right with ⟨⟨⟨rs,rb⟩,rwf⟩⟩
  simp only [representation, Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  rfl

def structuralDecEq (left right : Table) : Decidable (left = right) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) left right fun _ =>
    if same : representation left = representation right then isTrue (representation_injective left right same)
    else isFalse fun proof => same (congrArg representation proof)

end Decompiler.MemoryBytes.CooperativeRange
