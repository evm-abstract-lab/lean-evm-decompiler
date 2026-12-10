import Decompiler.IndexedMembership
import Decompiler.Memory.ByteFactIndex
import Decompiler.Memory.ByteAccess
import Decompiler.Memory.ByteMergeLists

namespace Decompiler.MemoryBytes.ByteMembership

local instance : LawfulBEq MemoryRange.Range where
  eq_of_beq := by
    intro left right equal
    cases left with | mk lo hi =>
    cases right with | mk lo' hi' =>
    change (lo == lo' && hi == hi') = true at equal
    simp only [Bool.and_eq_true,beq_iff_eq] at equal
    rcases equal with ⟨rfl,rfl⟩
    rfl
  rfl := by
    intro range
    cases range
    change (_ == _ && _ == _) = true
    simp


local instance completedStoreHash : Hashable CompletedStore := ⟨fun observation =>
  hash (observation.site,observation.address)⟩

/-- Index incoming range facts once per source site. Membership retains the
    existing lawful comparison of both the expression and its interval. -/
def commonFactTables {α : Type} (inputs : List α)
    (field : α → Std.HashMap Nat (List Fact)) : Std.HashMap Nat (List Fact) :=
  ByteMergeLists.commonIndexed inputs field

theorem commonFactTables_eq {α : Type} (inputs : List α)
    (field : α → Std.HashMap Nat (List Fact)) :
    commonFactTables inputs field =
      let first := (inputs.head?.map field).getD {}
      Std.HashMap.ofList (first.toList.map fun (site,candidates) =>
        (site,candidates.filter fun candidate =>
          inputs.all fun input => ((field input).getD site []).contains candidate)) :=
  (ByteMergeLists.commonIndexed_eq inputs field).trans (ByteMergeLists.common_eq inputs field)

def commonFacts (candidates : List Fact) (sources : List (List Fact)) : List Fact :=
  IndexedMembership.keepCommon candidates sources

theorem commonFacts_eq (candidates : List Fact) (sources : List (List Fact)) :
    commonFacts candidates sources =
      candidates.filter (fun candidate => sources.all (·.contains candidate)) :=
  IndexedMembership.keepCommon_eq candidates sources

def commonStores (candidates : List CompletedStore)
    (sources : List (List CompletedStore)) : List CompletedStore :=
  IndexedMembership.keepCommon candidates sources

theorem commonStores_eq (candidates : List CompletedStore) (sources : List (List CompletedStore)) :
    commonStores candidates sources =
      candidates.filter (fun candidate => sources.all (·.contains candidate)) :=
  IndexedMembership.keepCommon_eq candidates sources

end Decompiler.MemoryBytes.ByteMembership
