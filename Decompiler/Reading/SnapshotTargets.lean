import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

namespace Decompiler.Reading.SnapshotTargets

/-- The destination-ordered incoming source lists already held by a reading
    view. Preserve their exact order: a bounded scope search may depend on
    traversal order, even when two lists denote the same set of edges. -/
abbrev Input := List (Nat × List Nat)

def targets (input : Input) (source : Nat) : List Nat :=
  input.filterMap fun (destination,sources) =>
    if sources.contains source then some destination else none

def sourceKeys (input : Input) : List Nat :=
  (Std.HashSet.ofList (input.flatMap Prod.snd)).toList

def table (input : Input) : Std.HashMap Nat (List Nat) :=
  Std.HashMap.ofList ((sourceKeys input).map fun source => (source,targets input source))

theorem targets_absent (input : Input) (source : Nat)
    (absent : source ∉ input.flatMap Prod.snd) : targets input source = [] := by
  unfold targets
  apply List.filterMap_eq_nil_iff.mpr
  intro item member
  have missing : source ∉ item.2 := by
    intro present
    exact absent (List.mem_flatMap.mpr ⟨item,member,present⟩)
  simp [missing]

/-- The complete cached list equals the old filtered traversal for every
    source, including absent keys and duplicate source occurrences. -/
theorem table_eq (input : Input) (source : Nat) :
    (table input).getD source [] = targets input source := by
  let keys := sourceKeys input
  have distinct : (keys.map fun key => (key,targets input key)).Pairwise
      (fun a b => (a.1 == b.1) = false) := by
    simpa only [List.pairwise_map,keys,sourceKeys] using
      (Std.HashSet.distinct_toList (m := Std.HashSet.ofList (input.flatMap Prod.snd)))
  by_cases member : source ∈ keys
  · exact Std.HashMap.getD_ofList_of_mem (by simp) distinct
      (List.mem_map_of_mem member)
  · have missing : ((keys.map fun key => (key,targets input key)).map Prod.fst).contains source = false := by
      simpa using member
    rw [table,Std.HashMap.getD_ofList_of_contains_eq_false missing]
    exact (targets_absent input source (by simpa [keys,sourceKeys] using member)).symm

/-- Dependency on the actual incoming relation prevents reuse after that
    relation changes. Only the finite table survives proof erasure. -/
structure Cache (input : Input) where
  entries : Std.HashMap Nat (List Nat)
  correct : ∀ source, entries.getD source [] = targets input source

def compute (input : Input) : Cache input := ⟨table input,table_eq input⟩

theorem Cache.lookup_eq {input : Input} (cached : Cache input) (source : Nat) :
    cached.entries.getD source [] = targets input source := cached.correct source

end Decompiler.Reading.SnapshotTargets
