import Std.Data.HashSet.Lemmas

namespace Decompiler.IndexedMembership

/-- Once only a few candidates survive, direct membership avoids building a
    large index for one or two queries. The threshold changes work only. -/
private def intersect {α : Type} [BEq α] [Hashable α]
    (candidates source : List α) : List α :=
  if candidates.length ≤ 4 then candidates.filter source.contains
  else candidates.filter (Std.HashSet.ofList source).contains

private theorem intersect_eq {α : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (candidates source : List α) :
    intersect candidates source = candidates.filter source.contains := by
  unfold intersect
  split
  · rfl
  · apply List.filter_congr
    intro candidate _
    exact Std.HashSet.contains_ofList

/-- Shrink the original ordered candidates one incoming list at a time.
    Stop when none remain, so rejected candidates do not cause the remaining
    source lists to be indexed. Each surviving occurrence keeps its order;
    hashing still checks the complete lawful equality of the element. -/
def keepCommon {α : Type} [BEq α] [Hashable α]
    (candidates : List α) : List (List α) → List α
  | [] => candidates
  | source :: rest =>
    if candidates.isEmpty then [] else keepCommon (intersect candidates source) rest

/-- This is exact list equality, not set equality: publication order and any
    repeated evidence are identical to the original nested membership scan. -/
theorem keepCommon_eq {α : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (candidates : List α) (sources : List (List α)) :
    keepCommon candidates sources =
      candidates.filter (fun candidate => sources.all (·.contains candidate)) := by
  induction sources generalizing candidates with
  | nil =>
    simp only [keepCommon, List.all_nil]
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons source rest ih =>
    cases candidates with
    | nil => rfl
    | cons candidate tail =>
      simp only [keepCommon, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ih,
        intersect_eq, List.filter_filter, List.all_cons]
      simp only [Bool.and_comm]

def keepCommonOptional {α : Type} [BEq α] [Hashable α]
    (candidates : List α) (sources : List (Option (List α))) : List α :=
  keepCommon candidates (sources.map (·.getD []))

theorem keepCommonOptional_eq {α : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (candidates : List α)
    (sources : List (Option (List α))) :
    keepCommonOptional candidates sources =
      candidates.filter (fun candidate => sources.all (·.any (·.contains candidate))) := by
  rw [keepCommonOptional,keepCommon_eq]
  congr 1
  funext candidate
  simp only [List.all_map,Function.comp_def]
  congr 1
  funext source
  cases source <;> rfl

end Decompiler.IndexedMembership
