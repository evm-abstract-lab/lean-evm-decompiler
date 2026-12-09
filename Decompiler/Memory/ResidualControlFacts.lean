import Decompiler.Memory.ResidualControl

namespace Decompiler.MemoryPresentation.ResidualControl

open EvmSemantics MemoryRangeFlow

theorem covers_iff (data : Data) (k : Key) :
    covers data k = true ↔
      ∃ index, data.indices[k]? = some index ∧ data.keys[index]? = some k := by
  cases found : data.indices[k]? <;> simp [covers,found]

theorem transition_iff (data : Data) (origin target : Key) :
    transition data origin target = true ↔
      ∃ before after, data.indices[origin]? = some before ∧
        data.indices[target]? = some after ∧ data.keys[before]? = some origin ∧
        data.keys[after]? = some target ∧ before ∈ data.parents[after]?.getD [] := by
  cases first : data.indices[origin]? <;> cases second : data.indices[target]? <;>
    simp [transition,first,second,Bool.and_eq_true,and_assoc]

theorem Plan.local_valid {ranges : MemoryRangeFlow.Plan} (plan : Plan ranges)
    {item : Key × State} (member : item ∈ ranges.states.toList) :
    localValid ranges.body plan.toData item = true := by
  have valid := plan.checked
  simp only [validates,Bool.and_eq_true,List.all_eq_true] at valid
  exact valid.2 item member

/-- Every context in the source certificate has a real solver coordinate.
    Seeding all indices with the reader PC therefore includes each actual
    admitted caller of that physical instruction. -/
theorem Plan.context_covered {ranges : MemoryRangeFlow.Plan} (plan : Plan ranges)
    {k : Key} {state : State} (member : (k,state) ∈ ranges.states.toList) :
    ∃ index, plan.indices[k]? = some index ∧ plan.keys[index]? = some k := by
  have valid := plan.local_valid member
  simp only [localValid,Bool.and_eq_true] at valid
  exact (covers_iff plan.toData k).mp valid.1.1

theorem Plan.entry_covered {ranges : MemoryRangeFlow.Plan} (plan : Plan ranges) :
    ∃ index, plan.indices[key ranges.body (0,{})]? = some index ∧
      plan.keys[index]? = some (key ranges.body (0,{})) := by
  have valid := plan.checked
  simp only [validates,Bool.and_eq_true] at valid
  exact (covers_iff plan.toData _).mp valid.1.1.2

/-- The exact backward graph consumed by the residual worklist contains
    every forward certificate transition reversed. It does not connect a
    helper return to a different caller merely because their PCs coincide. -/
theorem Plan.edge_covered {ranges : MemoryRangeFlow.Plan} (plan : Plan ranges)
    {k : Key} {state : State} (member : (k,state) ∈ ranges.states.toList)
    {destination : Point} (edge : destination ∈ outgoing ranges.body (k.1,state)) :
    ∃ before after, plan.indices[k]? = some before ∧
      plan.indices[key ranges.body destination]? = some after ∧
      plan.keys[before]? = some k ∧ plan.keys[after]? = some (key ranges.body destination) ∧
      before ∈ plan.parents[after]?.getD [] := by
  have valid := plan.local_valid member
  simp only [localValid,Bool.and_eq_true,List.all_eq_true] at valid
  exact (transition_iff plan.toData _ _).mp (valid.2 destination edge)

end Decompiler.MemoryPresentation.ResidualControl
