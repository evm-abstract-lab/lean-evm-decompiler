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

/-- A published operand is valid in every reaching type signature. A budget
    cutoff cannot turn a partially explored branch into an unconditional fact. -/
theorem all_paths {b : Body} {rows : Array Rule} (cert : Certified b rows) (present : rows ≠ #[])
    {q : Point} (path : Visit b q) :
    permits (b.atPC (UInt256.ofNat q.1)) q.2 (rows[q.1]?.getD {}) = true := by
  obtain empty | ⟨states,valid⟩ := cert
  · contradiction
  simp only [validates,Bool.and_eq_true,List.all_eq_true] at valid
  have reached : q ∈ states := by
    induction path with
    | entry => exact Std.HashSet.contains_iff_mem.mp valid.1.2
    | step prior edge ih =>
      exact Std.HashSet.contains_iff_mem.mp ((valid.2 _ (Std.HashSet.mem_toList.mpr ih)).1.2 _ edge)
  exact (valid.2 q (Std.HashSet.mem_toList.mpr reached)).2

end Decompiler.Proof.ValueCoverage
