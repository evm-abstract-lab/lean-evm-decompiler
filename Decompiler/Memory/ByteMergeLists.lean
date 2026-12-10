import Std.Data.HashMap.Lemmas
import Decompiler.IndexedMembership

namespace Decompiler.MemoryBytes.ByteMergeLists

/-- The first table supplies each candidate list. Checking every candidate
    against that same list again is redundant; only the other incoming
    tables can remove an item. Keep the original order, duplicates and table
    construction, including the empty-input result. -/
def common {α β : Type} [BEq α] [LawfulBEq α] (inputs : List β)
    (field : β → Std.HashMap Nat (List α)) : Std.HashMap Nat (List α) :=
  let first := (inputs.head?.map field).getD {}
  Std.HashMap.ofList (first.toList.map fun (site,candidates) =>
    (site,candidates.filter fun candidate =>
      inputs.tail.all fun input => ((field input).getD site []).contains candidate))

/-- Complete table equality: neither publication order nor the hash-table
    reconstruction changes. This is stronger than equality of membership. -/
theorem common_eq {α β : Type} [BEq α] [LawfulBEq α]
    (inputs : List β) (field : β → Std.HashMap Nat (List α)) :
    common inputs field =
      let first := (inputs.head?.map field).getD {}
      Std.HashMap.ofList (first.toList.map fun (site,candidates) =>
        (site,candidates.filter fun candidate =>
          inputs.all fun input => ((field input).getD site []).contains candidate)) := by
  cases inputs with
  | nil => simp [common]
  | cons first rest =>
    simp only [common,List.head?_cons,Option.map_some,Option.getD_some,List.tail_cons]
    congr 1
    apply List.map_congr_left
    intro item member
    obtain ⟨site,candidates⟩ := item
    have found := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member
    congr 1
    apply List.filter_congr
    intro candidate inside
    have present : candidates.contains candidate = true := List.contains_iff_mem.mpr inside
    simp only [List.all_cons]
    simp only [Std.HashMap.getD_eq_getD_getElem?,found,Option.getD_some,present,Bool.true_and]

theorem common_optional_eq {α β : Type} [BEq α] [LawfulBEq α]
    (inputs : List β) (field : β → Std.HashMap Nat (List α)) :
    common inputs field =
      let first := (inputs.head?.map field).getD {}
      Std.HashMap.ofList (first.toList.map fun (site,candidates) =>
        (site,candidates.filter fun candidate =>
          inputs.all fun input => ((field input)[site]?).any (·.contains candidate))) := by
  rw [common_eq]
  dsimp only
  congr 1
  apply List.map_congr_left
  intro item _
  obtain ⟨site,candidates⟩ := item
  congr 1
  apply List.filter_congr
  intro candidate _
  congr 1
  funext input
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases (field input)[site]? <;> rfl

/-- Intersect the candidates at one source site. A single candidate needs
    only one membership query per incoming table. For multiple candidates
    each incoming list is looked up and indexed once for the whole site. -/
private def commonAt {α : Type} [BEq α] [Hashable α] (site : Nat)
    (candidates : List α) (tables : List (Std.HashMap Nat (List α))) : List α :=
  match tables, candidates with
  | [], _ => candidates
  | _, [] => []
  | _, [candidate] =>
    if tables.all (fun table => (table.getD site []).contains candidate) then [candidate] else []
  | _, _ :: _ :: _ =>
    IndexedMembership.keepCommon candidates (tables.map fun table => table.getD site [])

private theorem commonAt_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (site : Nat)
    (candidates : List α) (tables : List (Std.HashMap Nat (List α))) :
    commonAt site candidates tables = candidates.filter fun candidate =>
      tables.all fun table => (table.getD site []).contains candidate := by
  cases tables with
  | nil =>
    simp only [commonAt, List.all_nil]
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons table tables =>
    cases candidates with
    | nil => rfl
    | cons candidate tail =>
      cases tail with
      | nil => simp [commonAt, List.filter_cons]
      | cons next tail =>
        simp only [commonAt, IndexedMembership.keepCommon_eq, List.all_map, Function.comp_def]

/-- Project incoming tables once, then intersect only the lists at sites in
    the first table. Filtering its candidate lists preserves their order and
    duplicates, and its traversal order also fixes the rebuilt table. -/
def commonIndexed {α β : Type} [BEq α] [Hashable α] (inputs : List β)
    (field : β → Std.HashMap Nat (List α)) : Std.HashMap Nat (List α) :=
  let first := (inputs.head?.map field).getD {}
  let others := inputs.tail.map field
  Std.HashMap.ofList (first.toList.map fun (site,candidates) =>
    (site, commonAt site candidates others))

/-- The complete table agrees with the original scan for every input,
    including absent sites, empty lists and repeated candidates. -/
theorem commonIndexed_eq {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (inputs : List β) (field : β → Std.HashMap Nat (List α)) :
    commonIndexed inputs field = common inputs field := by
  simp only [commonIndexed, common, commonAt_eq, List.all_map, Function.comp_def]

end Decompiler.MemoryBytes.ByteMergeLists
