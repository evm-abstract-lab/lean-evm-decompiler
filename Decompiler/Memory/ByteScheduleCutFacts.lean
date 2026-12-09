import Decompiler.Memory.ByteScheduleCuts

namespace Decompiler.MemoryBytes.Schedule

theorem certifyCuts_checked {graph : Graph} {proposal result : CutPlan}
    (accepted : certifyCuts graph proposal = some result) : result.checked graph = true := by
  by_cases h : proposal.checked graph = true
  · have same : proposal = result := by simpa [certifyCuts,h] using accepted
    simpa only [← same] using h
  · simp [certifyCuts,h] at accepted

theorem feedbackCuts_checked {graph : Graph} {result : CutPlan}
    (accepted : feedbackCuts graph = some result) : result.checked graph = true := by
  unfold feedbackCuts at accepted
  cases proposed : proposeCuts graph with
  | none => simp [proposed] at accepted
  | some candidate =>
    simp only [proposed,Option.bind_some] at accepted
    exact certifyCuts_checked accepted

theorem CutPlan.edge_increases {graph : Graph} {plan : CutPlan}
    (checked : plan.checked graph = true) {source target : Nat}
    (valid : source < graph.successors.size)
    (edge : target ∈ graph.successors[source]?.getD [])
    (retained : plan.cutsAt target = false) : plan.rank source < plan.rank target := by
  simp only [CutPlan.checked,Bool.and_eq_true] at checked
  have sourceChecked := (List.all_eq_true.mp checked.2) source (List.mem_range.mpr valid)
  have targetChecked := (List.all_eq_true.mp sourceChecked) target edge
  simpa [retained] using (Bool.and_eq_true_iff.mp targetChecked).2

/-- A nonempty path along exactly those edges on which the solver is allowed
    to retain current-iteration facts. The parameter direction follows actual
    execution, not worklist processing order or physical code addresses. -/
inductive RetainedPath (graph : Graph) (plan : CutPlan) : Nat → Nat → Prop where
  | edge {source target : Nat} (valid : source < graph.successors.size)
      (member : target ∈ graph.successors[source]?.getD [])
      (uncut : plan.cutsAt target = false) : RetainedPath graph plan source target
  | trans {source middle target : Nat} (first : RetainedPath graph plan source middle)
      (rest : RetainedPath graph plan middle target) : RetainedPath graph plan source target

theorem RetainedPath.increases {graph : Graph} {plan : CutPlan}
    (checked : plan.checked graph = true) {source target : Nat}
    (path : RetainedPath graph plan source target) : plan.rank source < plan.rank target := by
  induction path with
  | edge valid member uncut => exact CutPlan.edge_increases checked valid member uncut
  | trans _ _ first rest => exact Nat.lt_trans first rest

/-- Every dynamic revisit crosses a checked cut. Thus the same physical
    producer cannot be executed twice while its previous snapshot is retained
    solely by an internal edge. The byte frame separately proves which
    outside-component values can survive the cut itself. -/
theorem CutPlan.no_retained_cycle {graph : Graph} {plan : CutPlan}
    (checked : plan.checked graph = true) (node : Nat) :
    ¬ RetainedPath graph plan node node := by
  intro path
  exact Nat.lt_irrefl _ (path.increases checked)

end Decompiler.MemoryBytes.Schedule
