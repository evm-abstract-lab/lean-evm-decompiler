import Decompiler.Memory.ByteContext
import Decompiler.Memory.ByteFactIndex

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- Availability belongs to a path, not only a consumer PC. Keeping each
    incoming case separately lets a later byte choice recover a branch-local
    capture without making it available on the other incoming paths. -/
structure AvailablePath where
  conditions : List (Expr × Bool) := []
  captures : List Nat := []
  reads : List Nat := []
  samples : List Nat := []
  /-- Region versions bound on this actual path; a sibling branch cannot
      obtain permission merely from a shared numeric header. -/
  regions : List RegionRef := []
  deriving DecidableEq, Repr, Inhabited

namespace AvailablePath

def Matches (env : SSA.Ref → UInt256) (path : AvailablePath) : Prop :=
  ∀ condition ∈ path.conditions, ∃ value,
    condition.1.eval env = some value ∧ (value.toNat != 0) = condition.2

/-- An unknown predicate remains feasible. Only a contradiction with an
    already established bound can remove an incoming case from consideration.
    This is a feasibility filter, never a new assumption about its condition. -/
def feasible (facts : List Fact) (path : AvailablePath) : Bool :=
  path.conditions.all fun (condition,taken) =>
    let range := boundsWith facts condition
    if taken then 0 < range.hi else range.lo == 0

/-- Reuse one fact index across the conditions of every incoming path. The
    index is tied to these exact facts; unknown predicates keep the same
    feasible result as the original list-based interval query. -/
def feasibleWithIndex {facts : List Fact} (index : FactIndex.Index facts)
    (path : AvailablePath) : Bool :=
  path.conditions.all fun (condition,taken) =>
    let range := index.bounds condition
    if taken then 0 < range.hi else range.lo == 0

theorem feasibleWithIndex_eq {facts : List Fact} (index : FactIndex.Index facts)
    (path : AvailablePath) : path.feasibleWithIndex index = path.feasible facts := by
  simp only [feasibleWithIndex,feasible,FactIndex.Index.bounds_eq]

theorem feasible_of_matches (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (path : AvailablePath) (actual : path.Matches env) :
    path.feasible facts = true := by
  apply List.all_eq_true.mpr
  intro condition member
  obtain ⟨value,evaluated,taken⟩ := actual condition member
  have inside := boundsWith_sound env facts condition.1 valid evaluated
  change (boundsWith facts condition.1).lo ≤ value.toNat ∧
    value.toNat ≤ (boundsWith facts condition.1).hi at inside
  cases selected : condition.2 with
  | false =>
      have zero : value.toNat = 0 := by simpa [selected] using taken
      simp only [selected,Bool.false_eq_true,↓reduceIte,beq_iff_eq]
      omega
  | true =>
      have nonzero : value.toNat ≠ 0 := by simpa [selected] using taken
      simp only [selected,↓reduceIte,decide_eq_true_eq]
      omega

/-- Every still-feasible incoming case must supply the requested binding.
    Empty or wholly refuted metadata does not manufacture availability.
    The caller supplies coverage of its actual execution by these cases. -/
def permits (facts : List Fact) (paths : List AvailablePath)
    (property : AvailablePath → Bool) : Bool :=
  let remaining := paths.filter (·.feasible facts)
  !remaining.isEmpty && remaining.all property

def permitsWithIndex {facts : List Fact} (index : FactIndex.Index facts)
    (paths : List AvailablePath) (property : AvailablePath → Bool) : Bool :=
  let remaining := paths.filter (·.feasibleWithIndex index)
  !remaining.isEmpty && remaining.all property

/-- The complete availability decision is unchanged, including the refusal
    when no feasible path remains. No path or property is memoized by PC. -/
theorem permitsWithIndex_eq {facts : List Fact} (index : FactIndex.Index facts)
    (paths : List AvailablePath) (property : AvailablePath → Bool) :
    permitsWithIndex index paths property = permits facts paths property := by
  simp only [permitsWithIndex,permits,feasibleWithIndex_eq]

theorem permits_actual (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (paths : List AvailablePath)
    (property : AvailablePath → Bool) (checked : permits facts paths property = true)
    (actual : AvailablePath) (member : actual ∈ paths) (selected : actual.Matches env) :
    property actual = true := by
  have kept : actual ∈ paths.filter (·.feasible facts) :=
    List.mem_filter.mpr ⟨member,feasible_of_matches env facts valid actual selected⟩
  simp only [permits,Bool.and_eq_true] at checked
  exact List.all_eq_true.mp checked.2 actual kept

end AvailablePath
end Decompiler.MemoryBytes
