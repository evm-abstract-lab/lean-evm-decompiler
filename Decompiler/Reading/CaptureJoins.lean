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
  | word | byte | zero | source | region | returnedPrefix | storageWords | concat | slice | imageWrite | imageSlice =>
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
  | word | byte | zero | source | region | returnedPrefix | storageWords | concat | slice | imageWrite | imageSlice =>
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
  | word | byte | zero | source | region | returnedPrefix | storageWords | concat | slice | imageWrite | imageSlice =>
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

/-- Source bindings demanded by a coalesced continuation. This is derived
    from the same production leaves, not from assignment destinations or
    from a second, independently constructed dependency list. -/
def sourceSites (branches : List Leaf) : List Nat :=
  (branches.filterMap fun leaf => leaf.source.map Prod.fst).eraseDups

theorem sourceSites_mem {branches : List Leaf} {site : Nat} :
    site ∈ sourceSites branches ↔
      ∃ leaf ∈ branches, ∃ size, leaf.source = some (site,size) := by
  simp only [sourceSites,List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨leaf,member,found⟩
    cases source : leaf.source with
    | none => simp [source] at found
    | some pair =>
        rcases pair with ⟨producer,size⟩
        have equal : producer = site := by simpa [source] using found
        subst producer
        exact ⟨leaf,member,size,source⟩
  · rintro ⟨leaf,member,size,source⟩
    exact ⟨leaf,member,by simp [source]⟩

/-- The source-region adapter may replace a saved query by the complete
    captured binding only when its requested width successfully evaluates to
    that binding's actual size. Empty leaves have no source-width obligation.
    Successful scalar evaluation is explicit: width failure cannot vanish. -/
def Leaf.Full (env : Environment) (leaf : Leaf) : Prop :=
  match leaf.source with
  | none => True
  | some (site,size) => ∃ word, size.eval env.words = some word ∧
      word.toNat = (env.saved site).size

theorem Leaf.full_eval (env : Environment) (leaf : Leaf) {site : Nat} {size : Expr}
    (source : leaf.source = some (site,size)) {word : UInt256}
    (evaluated : size.eval env.words = some word)
    (width : word.toNat = (env.saved site).size) :
    ByteNormalize.Same (leaf.value.eval env) (some (Sequence.ofBytes (env.saved site))) := by
  have same := Sequence.slice_whole (Sequence.ofBytes (env.saved site))
  simpa [Leaf.value,source,Value.eval,evaluated,width,Sequence.ofBytes] using
    (ByteNormalize.Same.values same)

private theorem same_symm {first last : Option Sequence} (same : ByteNormalize.Same first last) :
    ByteNormalize.Same last first := by
  cases same with
  | failed => exact .failed
  | values equal => exact .values ⟨equal.1.symm,fun index => (equal.2 index).symm⟩

/-- Once the full-width contract is established, a leaf reads the complete
    source bytes. Different successful width expressions add no independent
    observation. The complete captured array must still be the same sample. -/
theorem Leaf.full_depends (first last : Environment) (leaf : Leaf)
    (firstFull : leaf.Full first) (lastFull : leaf.Full last)
    (captured : ∀ site size, leaf.source = some (site,size) → first.saved site = last.saved site) :
    ByteNormalize.Same (leaf.value.eval first) (leaf.value.eval last) := by
  cases source : leaf.source with
  | none => simp only [Leaf.value,source]; exact .refl _
  | some pair =>
      rcases pair with ⟨site,size⟩
      simp only [Leaf.Full,source] at firstFull lastFull
      obtain ⟨firstWord,firstEval,firstWidth⟩ := firstFull
      obtain ⟨lastWord,lastEval,lastWidth⟩ := lastFull
      have firstValue := leaf.full_eval first source firstEval firstWidth
      have lastValue := leaf.full_eval last source lastEval lastWidth
      rw [captured site size source] at firstValue
      exact firstValue.trans (same_symm lastValue)

/-- Demand transfer for an actually selected production leaf. The original
    source control supplies the same qualified path in both environments;
    the hidden identity-copy continuation then depends only on the source
    bindings listed by sourceSites. Source path matching and full-width
    agreement remain explicit frontend obligations, never consequences of
    assigning the continuation's own target. -/
theorem Candidate.sources_depends {target : Nat} {input : Value}
    (candidate : Candidate target input) (first last : Environment) (leaf : Leaf)
    (member : leaf ∈ candidate.branches)
    (firstPath : Path.Holds first.words leaf.path) (lastPath : Path.Holds last.words leaf.path)
    (firstFull : leaf.Full first) (lastFull : leaf.Full last)
    (captured : ∀ site ∈ sourceSites candidate.branches, first.saved site = last.saved site) :
    ByteNormalize.Same (input.eval first) (input.eval last) := by
  rw [← leaves_project first candidate.checked member firstPath,
    ← leaves_project last candidate.checked member lastPath]
  apply leaf.full_depends first last firstFull lastFull
  intro site size source
  exact captured site (sourceSites_mem.mpr ⟨leaf,member,size,source⟩)

/-- Scope-local placement metadata. A producer keeps its original source
    position and effect order while writing the common continuation binding.
    The checked production branches supply the semantic projection contract. -/
structure Placement where
  targets : Std.HashMap Nat Nat := {}
  joins : Std.HashSet Nat := {}
  initializers : Std.HashMap Nat (List Nat) := {}
  /-- Actual branch-source capture dependencies of each hidden continuation.
      The original control roots continue to own its path predicates. -/
  inputs : Std.HashMap Nat (List Nat) := {}
  deriving Inhabited

end Decompiler.Reading.CaptureJoins
