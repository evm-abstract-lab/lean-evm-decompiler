import Decompiler.Proof.Optimized.Refinement

namespace Decompiler.Proof.Optimized

open EvmSemantics EVM

/-- The representation relation matches one source checkpoint with one source
    checkpoint. Thus every finite sequence of full observations is identical;
    no stuttering quotient or weaker observer is introduced. -/
theorem traces {a : IR.Optimized.Runtime} {b : IR.Runtime}
    (related : Related a b) (xs : List State) : a.Trace xs ↔ b.Trace xs := by
  induction xs generalizing a b with
  | nil => exact ⟨fun _ => .nil _, fun _ => .nil _⟩
  | cons state tail ih =>
    constructor
    · intro path
      cases path with
      | step active rest =>
        have active' : ¬b.done := by rw [← related.done]; exact active
        have next := related.step
        have out := IR.Runtime.Trace.step (r := b) active' ((ih next).mp rest)
        simpa only [← next.state] using out
    · intro path
      cases path with
      | step active rest =>
        have active' : ¬a.done := by rw [related.done]; exact active
        have next := related.step
        have out := IR.Optimized.Runtime.Trace.step (r := a) active' ((ih next).mpr rest)
        simpa only [next.state] using out

/-- An actual optimized run supplies a corresponding fixed-language run.
    The relation also preserves the active body, so CFG obligations transfer. -/
theorem reaches {a : IR.Optimized.Runtime} {b : IR.Runtime} {a' : IR.Optimized.Runtime}
    (related : Related a b) (path : a.Reaches a') :
    ∃ b', b.Reaches b' ∧ Related a' b' := by
  induction path with
  | initial => exact ⟨b, .initial, related⟩
  | step path active ih =>
    obtain ⟨r, reachable, same⟩ := ih
    have active' : ¬r.done := by rw [← same.done]; exact active
    exact ⟨r.step, .step reachable active', same.step⟩

/-- Every reachable reference checkpoint is realized by the actual optimized
    runner. This reverse direction prevents losing legal reference executions. -/
theorem lift_reaches {a : IR.Optimized.Runtime} {b b' : IR.Runtime}
    (related : Related a b) (path : b.Reaches b') :
    ∃ a', a.Reaches a' ∧ Related a' b' := by
  induction path with
  | initial => exact ⟨a, .initial, related⟩
  | step path active ih =>
    obtain ⟨r, reachable, same⟩ := ih
    have active' : ¬r.done := by rw [same.done]; exact active
    exact ⟨r.step, .step reachable active', same.step⟩

end Decompiler.Proof.Optimized
