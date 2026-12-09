import Std.Data.HashSet.Lemmas

namespace Decompiler.IndexedMembership

/-- Keep the original order and duplicates, while indexing each contributing
    membership list once. Hashing only chooses a bucket: every membership
    decision still uses the complete lawful equality of the element. -/
def keepCommon {α : Type} [BEq α] [Hashable α]
    (candidates : List α) (sources : List (List α)) : List α :=
  let indexes := sources.map Std.HashSet.ofList
  candidates.filter fun candidate => indexes.all (·.contains candidate)

/-- This is exact list equality, not set equality: publication order and any
    repeated evidence are identical to the original nested membership scan. -/
theorem keepCommon_eq {α : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (candidates : List α) (sources : List (List α)) :
    keepCommon candidates sources =
      candidates.filter (fun candidate => sources.all (·.contains candidate)) := by
  simp only [keepCommon,List.all_map,Function.comp_def,Std.HashSet.contains_ofList]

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
