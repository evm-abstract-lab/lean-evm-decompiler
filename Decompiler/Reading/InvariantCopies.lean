import Decompiler.Phi
import Decompiler.Reading.CopyDemand

namespace Decompiler.Reading.InvariantCopies

open SSA

/-- A self-copy is admitted only alongside a real external definition. The
    checker certifies the actual incoming references, not a list obtained by
    silently deleting disagreeing predecessors. Initialization and preservation
    of the external sample are separate obligations of the loop adapter. -/
structure Certificate (target : Ref) (incoming : List Ref) where
  source : Ref
  different : source ≠ target
  present : source ∈ incoming
  admitted : ∀ ref ∈ incoming, ref = target ∨ ref = source

def check (self : Ref) (incoming : List Ref) : Option (Certificate self incoming) :=
  match found : incoming.find? (fun ref => ref != self) with
  | none => none
  | some source =>
      if accepted : ∀ ref ∈ incoming, ref = self ∨ ref = source then
        some {
          source
          different := by simpa using List.find?_some (p := fun ref => ref != self) found
          present := List.mem_of_find?_eq_some found
          admitted := accepted }
      else none

/-- The source selected by a real initializing edge is the certificate's
    external definition, not an unconstrained initial value of `self`. -/
theorem Certificate.external {self : Ref} {incoming : List Ref}
    (certificate : Certificate self incoming) {ref : Ref}
    (present : ref ∈ incoming) (different : ref ≠ self) : ref = certificate.source :=
  (certificate.admitted ref present).resolve_left different

abbrev Rows (Value : Type) := List (Ref × CopyDemand.Source Ref Value)

/-- Other tuple fields may do arbitrary writes, including literal snapshots.
    Every field writing the tracked parameter must read an admitted source. -/
def Admitted {Value : Type} (self : Ref) (incoming : List Ref) (rows : Rows Value) : Prop :=
  ∀ row ∈ rows, row.1 = self → ∃ source ∈ incoming, row.2 = .savedRef source

def Preserves {Value : Type} (source : Ref) (rows : Rows Value) : Prop :=
  ∀ row ∈ rows, row.1 ≠ source

private theorem commit_value {Value : Type} (rows : Rows Value)
    (read : (Ref × CopyDemand.Source Ref Value) → Value) (env : Ref → Value)
    (target : Ref) (value : Value) (initial : env target = value)
    (writes : ∀ row ∈ rows, row.1 = target → read row = value) :
    CopyDemand.commit Prod.fst read rows env target = value := by
  induction rows generalizing env with
  | nil => exact initial
  | cons row rest ih =>
    apply ih
    · by_cases same : target = row.1
      · simp only [same,↓reduceIte]
        exact writes row List.mem_cons_self same.symm
      · simp only [same,↓reduceIte]
        exact initial
    · intro later member
      exact writes later (List.mem_cons_of_mem _ member)

private theorem commit_unwritten {Value : Type} (rows : Rows Value)
    (read : (Ref × CopyDemand.Source Ref Value) → Value) (env : Ref → Value)
    (target : Ref) (untouched : Preserves target rows) :
    CopyDemand.commit Prod.fst read rows env target = env target :=
  commit_value rows read env target (env target) rfl
    (fun row member same => False.elim (untouched row member same))

private theorem commit_append {Value : Type} (left right : Rows Value)
    (read : (Ref × CopyDemand.Source Ref Value) → Value) (env : Ref → Value) :
    CopyDemand.commit Prod.fst read (left ++ right) env =
      CopyDemand.commit Prod.fst read right (CopyDemand.commit Prod.fst read left env) := by
  induction left generalizing env with
  | nil => rfl
  | cons row rest ih => simpa only [List.cons_append,CopyDemand.commit] using ih _

private theorem commit_written {Value : Type} (rows : Rows Value)
    (read : (Ref × CopyDemand.Source Ref Value) → Value) (env : Ref → Value)
    (target : Ref) (value : Value)
    (written : ∃ row ∈ rows, row.1 = target)
    (writes : ∀ row ∈ rows, row.1 = target → read row = value) :
    CopyDemand.commit Prod.fst read rows env target = value := by
  obtain ⟨row,member,same⟩ := written
  obtain ⟨left,right,equal⟩ := List.mem_iff_append.mp member
  subst rows
  rw [commit_append]
  simp only [CopyDemand.commit]
  apply commit_value
  · simp only [same,↓reduceIte]
    exact writes row (by simp) same
  · intro later present
    exact writes later (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ present)))

/-- Parallel assignment reads every source from the old environment. Even if
    another tuple field precedes the tracked target, it cannot redirect that
    target's read to an already overwritten value. -/
theorem Certificate.parallel_preserves {Value : Type} {self : Ref} {incoming : List Ref}
    (certificate : Certificate self incoming) (env : Ref → Value) (rows : Rows Value)
    (equal : env self = env certificate.source) (admitted : Admitted self incoming rows)
    (sourcePreserved : Preserves certificate.source rows) :
    CopyDemand.parallel env rows self = CopyDemand.parallel env rows certificate.source := by
  have source := commit_unwritten rows (fun row => row.2.eval env) env certificate.source sourcePreserved
  have target := commit_value rows (fun row => row.2.eval env) env self (env certificate.source) equal
    (by
      intro row member same
      obtain ⟨ref,present,read⟩ := admitted row member same
      rw [read]
      rcases certificate.admitted ref present with rfl | rfl
      · exact equal
      · rfl)
  exact target.trans source.symm

/-- A real external entry establishes the invariant from an arbitrary
    predecessor environment. No equality for the old target is assumed. -/
theorem Certificate.parallel_initializes {Value : Type} {self : Ref} {incoming : List Ref}
    (certificate : Certificate self incoming) (env : Ref → Value) (rows : Rows Value)
    (written : ∃ row ∈ rows, row.1 = self)
    (external : ∀ row ∈ rows, row.1 = self → row.2 = .savedRef certificate.source)
    (sourcePreserved : Preserves certificate.source rows) :
    CopyDemand.parallel env rows self = CopyDemand.parallel env rows certificate.source := by
  have source := commit_unwritten rows (fun row => row.2.eval env) env certificate.source sourcePreserved
  have target := commit_written rows (fun row => row.2.eval env) env self (env certificate.source)
    written (by intro row member same; rw [external row member same]; rfl)
  exact target.trans source.symm

/-- Induction over the actual parallel-copy evaluator. The external sample
    must remain unchanged; checking a self/source incoming set alone would
    not justify aliasing a resampled external definition. -/
theorem Certificate.parallel_trace {Value : Type} {self : Ref} {incoming : List Ref}
    (certificate : Certificate self incoming) (env : Ref → Value) (batches : List (Rows Value))
    (initial : env self = env certificate.source)
    (admitted : ∀ rows ∈ batches, Admitted self incoming rows)
    (sourcePreserved : ∀ rows ∈ batches, Preserves certificate.source rows) :
    (batches.foldl CopyDemand.parallel env) self =
      (batches.foldl CopyDemand.parallel env) certificate.source := by
  induction batches generalizing env with
  | nil => exact initial
  | cons rows rest ih =>
    exact ih _ (certificate.parallel_preserves env rows initial
      (admitted rows List.mem_cons_self) (sourcePreserved rows List.mem_cons_self))
      (fun batch member => admitted batch (List.mem_cons_of_mem _ member))
      (fun batch member => sourcePreserved batch (List.mem_cons_of_mem _ member))

theorem Certificate.initialized_trace {Value : Type} {self : Ref} {incoming : List Ref}
    (certificate : Certificate self incoming) (env : Ref → Value)
    (entry : Rows Value) (batches : List (Rows Value))
    (written : ∃ row ∈ entry, row.1 = self)
    (external : ∀ row ∈ entry, row.1 = self → row.2 = .savedRef certificate.source)
    (entryPreserved : Preserves certificate.source entry)
    (admitted : ∀ rows ∈ batches, Admitted self incoming rows)
    (sourcePreserved : ∀ rows ∈ batches, Preserves certificate.source rows) :
    ((entry :: batches).foldl CopyDemand.parallel env) self =
      ((entry :: batches).foldl CopyDemand.parallel env) certificate.source :=
  certificate.parallel_trace _ batches
    (certificate.parallel_initializes env entry written external entryPreserved)
    admitted sourcePreserved

/-- Adapter for the existing SSA simultaneous argument projection. The
    requested depths are read from one predecessor stack before assignment. -/
def edgeRows (Value : Type) (block : Nat) (depths : List Nat) (stack : Stack) : Rows Value :=
  (stack.arguments depths).map fun (depth,source) => (.entry block depth,.savedRef source)

theorem edgeRows_preserves_word (Value : Type) (block : Nat) (depths : List Nat)
    (stack : Stack) (producer : Nat) : Preserves (.word producer) (edgeRows Value block depths stack) := by
  intro row member
  obtain ⟨pair,_,rfl⟩ := List.mem_map.mp member
  simp

theorem edgeRows_admitted (Value : Type) (block depth : Nat) (depths : List Nat)
    (stack : Stack) (incoming : List Ref) (selected : stack.peek depth ∈ incoming) :
    Admitted (.entry block depth) incoming (edgeRows Value block depths stack) := by
  intro row member target
  obtain ⟨pair,present,rfl⟩ := List.mem_map.mp member
  obtain ⟨d,_,equal⟩ := List.mem_map.mp present
  cases equal
  have same : d = depth := by simpa using target
  subst d
  exact ⟨stack.peek depth,selected,rfl⟩

theorem edgeRows_written (Value : Type) (block depth : Nat) (depths : List Nat)
    (stack : Stack) (needed : depth ∈ depths) :
    ∃ row ∈ edgeRows Value block depths stack, row.1 = .entry block depth := by
  refine ⟨(.entry block depth,.savedRef (stack.peek depth)),?_,rfl⟩
  apply List.mem_map.mpr
  refine ⟨(depth,stack.peek depth),?_,rfl⟩
  exact List.mem_map.mpr ⟨depth,needed,rfl⟩

theorem edgeRows_external (Value : Type) (block depth : Nat) (depths : List Nat)
    (stack : Stack) (source : Ref) (initial : stack.peek depth = source) :
    ∀ row ∈ edgeRows Value block depths stack, row.1 = .entry block depth → row.2 = .savedRef source := by
  intro row member target
  obtain ⟨pair,present,rfl⟩ := List.mem_map.mp member
  obtain ⟨d,_,equal⟩ := List.mem_map.mp present
  cases equal
  have same : d = depth := by simpa using target
  subst d
  simp only [initial]

end Decompiler.Reading.InvariantCopies
