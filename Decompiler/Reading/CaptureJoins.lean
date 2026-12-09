import Decompiler.Memory.ByteValue
import Decompiler.Memory.ByteNormalizeFacts

namespace Decompiler.Reading.CaptureJoins

open EvmSemantics MemoryBytes

/-- Paths remain typed predicates, including their polarity. They are used
    only to match checked source regions, never inferred from rendered text. -/
abbrev Path := List (Expr × Bool)

/-- A real selected path evaluates only the predicates recorded on that path.
    A failed predicate cannot satisfy it; predicates of unselected arms are
    absent rather than being eagerly evaluated. -/
def Path.Holds (env : SSA.Ref → UInt256) (path : Path) : Prop :=
  ∀ condition ∈ path, ∃ word,
    condition.1.eval env = some word ∧ (word.toNat != 0) = condition.2

private theorem holds_append {env : SSA.Ref → UInt256} {first rest : Path}
    (left : Path.Holds env first) (right : Path.Holds env rest) :
    Path.Holds env (first ++ rest) := by
  intro condition member
  rcases List.mem_append.mp member with member | member
  · exact left condition member
  · exact right condition member

structure Leaf where
  path : Path
  source : Option (Nat × Expr)
  deriving Repr, DecidableEq, Inhabited

/-- The production leaf's source field is its exact denotation. A capture
    reference retains its original padded query width, including evaluation
    failure of that width. The empty arm denotes the existing empty value. -/
def Leaf.value (leaf : Leaf) : Value :=
  match leaf.source with
  | none => .empty
  | some (site,size) => .saved site size

/-- Only selections of existing captures and the empty value can coalesce
    producer destinations. Arbitrary computations stay at their source join.
    Each saved query retains its width; the planner separately checks that
    renaming the producer does not change this padded-slice operation. -/
def leaves (path : Path) : Value → Option (List Leaf)
  | .empty => some [⟨path,none⟩]
  | .saved site size => some [⟨path,some (site,size)⟩]
  | .select condition yes no => do
      return (← leaves (path ++ [(condition,true)]) yes) ++
        (← leaves (path ++ [(condition,false)]) no)
  | _ => none

private theorem select_parts {path : Path} {condition : Expr} {yes no : Value}
    {branches : List Leaf} (found : leaves path (.select condition yes no) = some branches) :
    ∃ left right, leaves (path ++ [(condition,true)]) yes = some left ∧
      leaves (path ++ [(condition,false)]) no = some right ∧ branches = left ++ right := by
  cases left : leaves (path ++ [(condition,true)]) yes with
  | none => simp [leaves,left] at found
  | some leftLeaves =>
      cases right : leaves (path ++ [(condition,false)]) no with
      | none => simp [leaves,left,right] at found
      | some rightLeaves =>
          refine ⟨leftLeaves,rightLeaves,rfl,rfl,?_⟩
          simpa [leaves,left,right] using found.symm

/-- Every ancestor predicate is retained by every generated descendant leaf.
    This statement concerns the actual list consumed by CaptureRegions. -/
theorem leaves_path_member {path : Path} {input : Value} {branches : List Leaf}
    (found : leaves path input = some branches) {leaf : Leaf} (member : leaf ∈ branches)
    {condition : Expr × Bool} (ancestor : condition ∈ path) : condition ∈ leaf.path := by
  induction input generalizing path branches with
  | empty | saved =>
      simp only [leaves,Option.some.injEq] at found
      subst branches
      have same := List.mem_singleton.mp member
      subst leaf
      exact ancestor
  | select choice yes no ih jh =>
      obtain ⟨left,right,leftFound,rightFound,rfl⟩ := select_parts found
      rcases List.mem_append.mp member with inside | inside
      · exact ih leftFound inside (List.mem_append_left _ ancestor)
      · exact jh rightFound inside (List.mem_append_left _ ancestor)
  | word | byte | zero | source | storageWords | concat | slice | imageWrite | imageSlice =>
      simp [leaves] at found

/-- The selected production leaf is exactly the original value's projection
    on that real path. Equality preserves both failure and success, exact byte
    length and every byte; no detached statement language is involved. -/
theorem leaves_project (env : Environment) {path : Path} {input : Value} {branches : List Leaf}
    (found : leaves path input = some branches) {leaf : Leaf} (member : leaf ∈ branches)
    (selected : Path.Holds env.words leaf.path) : leaf.value.eval env = input.eval env := by
  induction input generalizing path branches with
  | empty | saved =>
      simp only [leaves,Option.some.injEq] at found
      subst branches
      have same := List.mem_singleton.mp member
      subst leaf
      rfl
  | select condition yes no ih jh =>
      obtain ⟨left,right,leftFound,rightFound,rfl⟩ := select_parts found
      rcases List.mem_append.mp member with inside | inside
      · have included := leaves_path_member leftFound inside
          (condition := (condition,true)) (by simp)
        obtain ⟨word,evaluated,taken⟩ := selected _ included
        have nonzero : word.toNat ≠ 0 := by simpa using taken
        simpa [Value.eval,evaluated,nonzero] using ih leftFound inside
      · have included := leaves_path_member rightFound inside
          (condition := (condition,false)) (by simp)
        obtain ⟨word,evaluated,taken⟩ := selected _ included
        have zero : word.toNat = 0 := by simpa using taken
        simpa [Value.eval,evaluated,zero] using jh rightFound inside
  | word | byte | zero | source | storageWords | concat | slice | imageWrite | imageSlice =>
      simp [leaves] at found

/-- Successful evaluation follows some generated leaf. In particular the
    actual branches cannot omit an empty arm or require a predicate belonging
    only to an unselected subtree. -/
theorem leaves_complete (env : Environment) {path : Path} {input : Value} {branches : List Leaf}
    (found : leaves path input = some branches) (initial : Path.Holds env.words path)
    {bytes : Sequence} (success : input.eval env = some bytes) :
    ∃ leaf ∈ branches, Path.Holds env.words leaf.path ∧ leaf.value.eval env = some bytes := by
  induction input generalizing path branches with
  | empty =>
      simp only [leaves,Option.some.injEq] at found
      subst branches
      exact ⟨⟨path,none⟩,List.mem_cons_self,initial,success⟩
  | saved site size =>
      simp only [leaves,Option.some.injEq] at found
      subst branches
      exact ⟨⟨path,some (site,size)⟩,List.mem_cons_self,initial,success⟩
  | select condition yes no ih jh =>
      obtain ⟨left,right,leftFound,rightFound,rfl⟩ := select_parts found
      cases evaluated : condition.eval env.words with
      | none => simp [Value.eval,evaluated] at success
      | some word =>
          by_cases zero : word.toNat = 0
          · have chosen : Path.Holds env.words [(condition,false)] := by
              intro item member
              have same := List.mem_singleton.mp member
              subst item
              exact ⟨word,evaluated,by simp [zero]⟩
            have result : no.eval env = some bytes := by simpa [Value.eval,evaluated,zero] using success
            obtain ⟨leaf,member,selected,actual⟩ := jh rightFound (holds_append initial chosen) result
            exact ⟨leaf,List.mem_append_right _ member,selected,actual⟩
          · have chosen : Path.Holds env.words [(condition,true)] := by
              intro item member
              have same := List.mem_singleton.mp member
              subst item
              exact ⟨word,evaluated,by simp [zero]⟩
            have result : yes.eval env = some bytes := by simpa [Value.eval,evaluated,zero] using success
            obtain ⟨leaf,member,selected,actual⟩ := ih leftFound (holds_append initial chosen) result
            exact ⟨leaf,List.mem_append_left _ member,selected,actual⟩
  | word | byte | zero | source | storageWords | concat | slice | imageWrite | imageSlice =>
      simp [leaves] at found

/-- The concrete source-placement matcher used by CaptureRegions. Empty arms
    must match the outer empty path. Captured arms need a real placement on
    the same full normalized path and exactly one occurrence of the producer. -/
def Leaf.matches (normalize : Path → Path) (emptyPath : Path)
    (placements : List (Nat × Path)) (leaf : Leaf) : Bool :=
  match leaf.source with
  | none => normalize leaf.path == emptyPath
  | some (producer,_) =>
      placements.any (fun (site,actual) => site == producer && actual == normalize leaf.path) &&
        (placements.filter (fun (site,_) => site == producer)).length == 1

theorem Leaf.matches_source {normalize : Path → Path} {emptyPath : Path}
    {placements : List (Nat × Path)} {leaf : Leaf} {producer : Nat} {size : Expr}
    (source : leaf.source = some (producer,size))
    (matched : leaf.matches normalize emptyPath placements = true) :
    (producer,normalize leaf.path) ∈ placements ∧
      (placements.filter (fun (site,_) => site == producer)).length = 1 := by
  have checked :
      (placements.any (fun (site,actual) => site == producer && actual == normalize leaf.path) &&
        (placements.filter (fun (site,_) => site == producer)).length == 1) = true := by
    simpa only [Leaf.matches,source] using matched
  have parts := Bool.and_eq_true_iff.mp checked
  obtain ⟨pair,member,equal⟩ := List.any_eq_true.mp parts.1
  have equal : pair.1 = producer ∧ pair.2 = normalize leaf.path := by simpa using equal
  rcases pair with ⟨site,path⟩
  rcases equal with ⟨rfl,rfl⟩
  exact ⟨member,by simpa only [beq_iff_eq] using parts.2⟩

theorem Leaf.matches_empty {normalize : Path → Path} {emptyPath : Path}
    {placements : List (Nat × Path)} {leaf : Leaf}
    (source : leaf.source = none) (matched : leaf.matches normalize emptyPath placements = true) :
    normalize leaf.path = emptyPath := by
  simpa only [Leaf.matches,source,beq_iff_eq] using matched

/-- Both semantic fields refer to `branches`, the exact production list.
    Every qualified leaf assigns this target the original value; every
    successful original evaluation has a qualified production leaf. -/
structure Candidate (target : Nat) (input : Value) where
  branches : List Leaf
  checked : leaves [] input = some branches
  correct : ∀ env leaf, leaf ∈ branches → Path.Holds env.words leaf.path →
    (leaf.value.eval env).map (target,·) = (input.eval env).map (target,·)
  complete : ∀ env bytes, input.eval env = some bytes →
    ∃ leaf ∈ branches, Path.Holds env.words leaf.path ∧ leaf.value.eval env = some bytes

def candidate? (target : Nat) (input : Value) : Option (Candidate target input) :=
  match found : leaves [] input with
  | none => none
  | some branches => some {
      branches
      checked := found
      correct := fun env leaf member selected =>
        congrArg (Option.map (target,·)) (leaves_project env found member selected)
      complete := fun env bytes success => leaves_complete env found (by simp [Path.Holds]) success }

/-- Scope-local placement metadata. A producer keeps its original source
    position and effect order while writing the common continuation binding.
    The checked production branches supply the semantic projection contract. -/
structure Placement where
  targets : Std.HashMap Nat Nat := {}
  joins : Std.HashSet Nat := {}
  initializers : Std.HashMap Nat (List Nat) := {}
  deriving Inhabited

end Decompiler.Reading.CaptureJoins
