import Decompiler.Memory.ByteControl

namespace Decompiler.MemoryBytes.ByteControl

open EvmSemantics MemoryRangeFlow

theorem hasKey_iff (keys : List Key) (destination : Key) :
    hasKey keys destination = true ↔ destination ∈ keys := by
  simp [hasKey,List.any_eq_true]

theorem Plan.node_valid {ranges : MemoryRangeFlow.Plan} {img : Graph.Image}
    (plan : Plan ranges img) (index : Nat) (bound : index < plan.nodes.size) :
    nodeValid ranges img plan.toData ranges.body index = true := by
  have checked := plan.checked
  simp only [validates,Bool.and_eq_true,List.all_eq_true] at checked
  exact checked.2 index (List.mem_range.mpr bound)

theorem Plan.source_matches {ranges : MemoryRangeFlow.Plan} {img : Graph.Image}
    (plan : Plan ranges img) : img.code = ranges.source := by
  have checked := plan.checked
  simp only [validates,sourceMatches,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
  exact checked.1.1.1.1.1.1.1.1.1

theorem Plan.entry_matches {ranges : MemoryRangeFlow.Plan} {img : Graph.Image}
    (plan : Plan ranges img) :
    ∃ node, plan.nodes[plan.entry]? = some node ∧ node.key = key ranges.body (0,{}) := by
  have checked := plan.checked
  simp only [validates,Bool.and_eq_true] at checked
  have entry := checked.1.2
  cases found : plan.nodes[plan.entry]? with
  | none => simp [found] at entry
  | some node => exact ⟨node,rfl,by simpa [found] using entry⟩

theorem Plan.node_info {ranges : MemoryRangeFlow.Plan} {img : Graph.Image}
    (plan : Plan ranges img) {index : Nat} (bound : index < plan.nodes.size)
    {node : Node} {inside : List Key} {successors : List Nat}
    (nodeAt : plan.nodes[index]? = some node)
    (insideAt : plan.interior[index]? = some inside)
    (successorsAt : plan.successors[index]? = some successors) :
    ∃ block, img.blocks[node.block]? = some block ∧ node.key.1 = block.pc ∧
      ranges.states[node.key]? = some node.state ∧ node.key ∈ inside ∧
      (∀ k ∈ inside, localValid ranges img plan.toData ranges.body block inside successors k = true) := by
  have checked := plan.node_valid index bound
  simp only [nodeValid,nodeAt,insideAt,successorsAt] at checked
  cases blockAt : img.blocks[node.block]? with
  | none => simp [blockAt] at checked
  | some block =>
    simp only [blockAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,hasKey_iff,List.all_eq_true] at checked
    exact ⟨block,rfl,checked.1.1.1.1,checked.1.1.1.2,checked.1.1.2,checked.1.2⟩

/-- Every recorded interior state is a state from the exact certificate and
    its key describes that state's actual stack/continuation context. -/
theorem Plan.interior_key {ranges : MemoryRangeFlow.Plan} {img : Graph.Image}
    (plan : Plan ranges img) {index : Nat} (bound : index < plan.nodes.size)
    {node : Node} {inside : List Key} {successors : List Nat}
    (nodeAt : plan.nodes[index]? = some node)
    (insideAt : plan.interior[index]? = some inside)
    (successorsAt : plan.successors[index]? = some successors)
    {k : Key} (member : k ∈ inside) :
    ∃ state, ranges.states[k]? = some state ∧ key ranges.body (k.1,state) = k := by
  obtain ⟨block,_,_,_,_,all⟩ := plan.node_info bound nodeAt insideAt successorsAt
  have valid := all k member
  cases found : ranges.states[k]? with
  | none => simp [localValid,found] at valid
  | some state =>
    simp only [localValid,found,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact ⟨state,rfl,valid.1.2⟩

/-- The checked adapter covers every source-certificate transition inside
    the block. An internal step remains in its recorded closure; a block
    boundary is mapped to an actual successor with the exact destination key.
    This is about the graph returned by `build`, not a separate graph model. -/
theorem Plan.edge_coverage {ranges : MemoryRangeFlow.Plan} {img : Graph.Image}
    (plan : Plan ranges img) {index : Nat} (bound : index < plan.nodes.size)
    {node : Node} {inside : List Key} {successors : List Nat}
    (nodeAt : plan.nodes[index]? = some node)
    (insideAt : plan.interior[index]? = some inside)
    (successorsAt : plan.successors[index]? = some successors)
    {k : Key} (member : k ∈ inside) {state : State}
    (stateAt : ranges.states[k]? = some state) {destination : Point}
    (edge : destination ∈ outgoing ranges.body (k.1,state)) :
    if img.blockIndex.contains (key ranges.body destination).1 then
      ∃ target ∈ successors, ∃ next, plan.nodes[target]? = some next ∧
        next.key = key ranges.body destination
    else key ranges.body destination ∈ inside := by
  obtain ⟨block,_,_,_,_,all⟩ := plan.node_info bound nodeAt insideAt successorsAt
  have valid := all k member
  simp only [localValid,stateAt,Bool.and_eq_true,List.all_eq_true] at valid
  have covered := valid.2 destination edge
  unfold coversTransition at covered
  split at covered
  · rename_i boundary
    simp only [boundary,↓reduceIte]
    obtain ⟨target,member,found⟩ := List.any_eq_true.mp covered
    cases atTarget : plan.nodes[target]? with
    | none => simp [atTarget] at found
    | some next => exact ⟨target,member,next,atTarget,by simpa [atTarget] using found⟩
  · rename_i internal
    simpa only [internal,Bool.false_eq_true,↓reduceIte,hasKey_iff] using covered

/-- A finite sequence of the certificate's actual instruction transitions
    before reaching the next physical block entry. These are the same keys
    and transfers checked by the production adapter. -/
inductive InteriorPath (ranges : MemoryRangeFlow.Plan) (img : Graph.Image) (start : Key) :
    Key → Prop
  | entry : InteriorPath ranges img start start
  | step {previous : Key} {state : State} {destination : Point}
      (path : InteriorPath ranges img start previous)
      (stateAt : ranges.states[previous]? = some state)
      (edge : destination ∈ outgoing ranges.body (previous.1,state))
      (internal : img.blockIndex.contains (key ranges.body destination).1 = false) :
      InteriorPath ranges img start (key ranges.body destination)

theorem Plan.path_membership {ranges : MemoryRangeFlow.Plan} {img : Graph.Image}
    (plan : Plan ranges img) {index : Nat} (bound : index < plan.nodes.size)
    {node : Node} {inside : List Key} {successors : List Nat}
    (nodeAt : plan.nodes[index]? = some node)
    (insideAt : plan.interior[index]? = some inside)
    (successorsAt : plan.successors[index]? = some successors)
    {k : Key} (path : InteriorPath ranges img node.key k) : k ∈ inside := by
  induction path with
  | entry => exact (plan.node_info bound nodeAt insideAt successorsAt).choose_spec.2.2.2.1
  | step path stateAt edge internal ih =>
    have covered := plan.edge_coverage bound nodeAt insideAt successorsAt ih stateAt edge
    simpa only [internal,Bool.false_eq_true,↓reduceIte] using covered

/-- Every boundary reached after any finite interior source path appears in
    the returned graph with its exact context key. No physical-PC projection
    is needed as a premise, and an unvisited helper-return context cannot be
    silently chosen in place of this destination. -/
theorem Plan.path_exit_covered {ranges : MemoryRangeFlow.Plan} {img : Graph.Image}
    (plan : Plan ranges img) {index : Nat} (bound : index < plan.nodes.size)
    {node : Node} {inside : List Key} {successors : List Nat}
    (nodeAt : plan.nodes[index]? = some node)
    (insideAt : plan.interior[index]? = some inside)
    (successorsAt : plan.successors[index]? = some successors)
    {k : Key} (path : InteriorPath ranges img node.key k) {state : State}
    (stateAt : ranges.states[k]? = some state) {destination : Point}
    (edge : destination ∈ outgoing ranges.body (k.1,state))
    (boundary : img.blockIndex.contains (key ranges.body destination).1 = true) :
    ∃ target ∈ successors, ∃ next, plan.nodes[target]? = some next ∧
      next.key = key ranges.body destination := by
  have member := plan.path_membership bound nodeAt insideAt successorsAt path
  have covered := plan.edge_coverage bound nodeAt insideAt successorsAt member stateAt edge
  simpa only [boundary,↓reduceIte] using covered

end Decompiler.MemoryBytes.ByteControl
