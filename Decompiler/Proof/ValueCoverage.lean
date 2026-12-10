import Decompiler.Memory.ValueFlow
import Decompiler.Proof.Targets
import Std.Data.HashSet.Lemmas

namespace Decompiler.Proof.ValueCoverage
open EvmSemantics IR Flow MemoryValue

theorem numeric_fact (w : BoundWord) :
    w.shape.number.map UInt256.toNat = none ∨ w.shape.number.map UInt256.toNat = some w.raw.toNat := by
  cases w <;> simp [Word.shape,Word.number,Word.raw]

/-- Pruning a conditional arm or an indirect target preserves every actual
    successful branch for arbitrary values of the opaque SSA arguments. -/
theorem branch_covered (image : Code) (edge : Branch) (t c next : Nat) {target condition : Option Nat}
    (ht : target = none ∨ target = some t) (hc : condition = none ∨ condition = some c)
    (chosen : edge.choose image.targets t c = .enter next) :
    next ∈ branchTargets edge image.targets target condition := by
  have valid (h : image.targets.accepts t = true) : t ∈ image.targets.pcs := by
    rw [image.targets_ok,Targets.accepts_compile] at h
    rwa [image.targets_ok,Targets.mem_compile]
  obtain ⟨conditional,fall⟩ := edge
  cases conditional <;> cases c <;> rcases ht with rfl | rfl <;> rcases hc with rfl | rfl <;>
    cases accepted : image.targets.accepts t <;>
    simp_all [Branch.choose,branchTargets]

/-- Finite paths in the conservative transfer graph from the invocation entry. -/
inductive Visit (b : Body) : Point → Prop
  | entry : Visit b (0,{})
  | step {src dst} : Visit b src → dst ∈ outgoing b src → Visit b dst

private theorem only_edge {b : Body} {q d : Point} (h : linearNext b q = some d) : outgoing b q = [d] := by
  cases outs : outgoing b q with
  | nil => simp [linearNext,outs] at h
  | cons x xs =>
    cases xs with
    | nil =>
      by_cases follows : q.1 < x.1 && !b.image.targets.accepts x.1
      · simp [linearNext,outs,follows] at h
        rw [h.2]
      · simp [linearNext,outs,follows] at h
    | cons y ys => simp [linearNext,outs] at h

private theorem walk_entry (b : Body) (q : Point) (n : Nat) : q ∈ (walk b q n).points := by
  cases n with
  | zero => simp [walk,Span.points]
  | succ n => cases e : linearNext b q <;> simp [walk,e,Span.points]

private theorem within {b : Body} (start : Point) (fuel : Nat) {q d : Point}
    (at_ : q ∈ (walk b start fuel).points) (edge : d ∈ outgoing b q) :
    d ∈ (walk b start fuel).points ∨ d ∈ outgoing b (walk b start fuel).last := by
  induction fuel generalizing start q with
  | zero =>
    simp only [walk,Span.points,List.nil_append,List.mem_singleton] at at_
    subst q; exact Or.inr edge
  | succ n ih =>
    cases h : linearNext b start with
    | none =>
      simp only [walk,h,Span.points,List.nil_append,List.mem_singleton] at at_
      subst q; exact Or.inr (by simpa only [walk,h] using edge)
    | some next =>
      change q ∈ (walk b start (n+1)).points at at_
      simp only [walk,h,Span.points,List.cons_append,List.mem_cons] at at_ ⊢
      rcases at_ with rfl | inside
      · rw [only_edge h,List.mem_singleton] at edge
        subst d; exact Or.inl (Or.inr (walk_entry b next n))
      · rcases ih next inside edge with stays | exits
        · exact Or.inl (Or.inr stays)
        · exact Or.inr exits

inductive EntryVisit (b : Body) : Point → Prop
  | entry : EntryVisit b (0,{})
  | step {src dst} : EntryVisit b src → dst ∈ outgoing b (walk b src spanFuel).last → EntryVisit b dst

private theorem walk_reaches {b : Body} {start : Point} (h : Visit b start) (n : Nat) :
    ∀ q ∈ (walk b start n).points, Visit b q := by
  induction n generalizing start with
  | zero => simpa [walk,Span.points] using h
  | succ n ih =>
    cases e : linearNext b start with
    | none => simpa [walk,e,Span.points] using h
    | some next =>
      have reach : Visit b next := .step h (by simp [only_edge e])
      intro q at_
      simp only [walk,e,Span.points,List.cons_append,List.mem_cons] at at_
      rcases at_ with rfl | rest
      · exact h
      · exact ih reach q rest

/-- Span scheduling visits precisely the original instruction-level contexts,
    including each complete incoming stack and memory. -/
theorem visits_exact {b : Body} {q : Point} :
    Visit b q ↔ ∃ entry, EntryVisit b entry ∧ q ∈ (walk b entry spanFuel).points := by
  constructor
  · intro h; induction h with
    | entry => exact ⟨_,.entry,walk_entry ..⟩
    | step _ edge ih =>
      obtain ⟨start,known,inside⟩ := ih
      rcases within start spanFuel inside edge with same | next
      · exact ⟨start,known,same⟩
      · exact ⟨_,.step known next,walk_entry ..⟩
  · rintro ⟨start,h,inside⟩
    have reachable : Visit b start := by
      clear inside
      induction h with
      | entry => exact .entry
      | step prior edge ih =>
        exact .step (walk_reaches ih spanFuel _ (by simp [Span.points])) edge
    exact walk_reaches reachable spanFuel q inside

/-- Every point in an admitted span accepts the published operand. -/
theorem all_paths {b : Body} {rows : Array Rule} (cert : Certified b rows) (present : rows ≠ #[])
    {q : Point} (path : Visit b q) :
    permits (b.atPC (UInt256.ofNat q.1)) q.2 (rows[q.1]?.getD {}) = true := by
  obtain empty | ⟨states,valid⟩ := cert
  · contradiction
  simp only [validates,validateWith,Bool.and_eq_true,List.all_eq_true] at valid
  obtain ⟨start,path,inside⟩ := visits_exact.mp path
  have member : start ∈ states := by
    clear inside
    induction path with
    | entry => exact Std.HashSet.contains_iff_mem.mp valid.1.2
    | step prior edge ih =>
      exact Std.HashSet.contains_iff_mem.mp ((valid.2 _ (Std.HashSet.mem_toList.mpr ih)).2 _ edge)
  exact ((valid.2 _ (Std.HashSet.mem_toList.mpr member)).1 q inside).2

end Decompiler.Proof.ValueCoverage
