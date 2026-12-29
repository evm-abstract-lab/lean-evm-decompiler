import Decompiler.Memory.ByteControlMacro

namespace Decompiler.MemoryBytes.ByteControlMacro

theorem Plan.entry_visited {blocks : Array Graph.Block} {successors : Array (List Nat)}
    {entry lower upper : Nat} (plan : Plan blocks successors entry lower upper) :
    entry ∈ plan.visited := by
  have checked := plan.checked
  simp only [validates,Bool.and_eq_true,List.contains_iff_mem] at checked
  exact checked.1.1.2

theorem Plan.node_valid {blocks : Array Graph.Block} {successors : Array (List Nat)}
    {entry lower upper node : Nat} (plan : Plan blocks successors entry lower upper)
    (member : node ∈ plan.visited) : nodeValid blocks successors lower upper plan.toData node = true := by
  have checked := plan.checked
  simp only [validates,Bool.and_eq_true,List.all_eq_true] at checked
  exact checked.1.2 node member

/-- A boundary present in the actual visited region is an exposed macro
    destination. This is the exact exit list consumed by the byte scheduler. -/
theorem Plan.visited_exit {blocks : Array Graph.Block} {successors : Array (List Nat)}
    {entry lower upper node : Nat} (plan : Plan blocks successors entry lower upper)
    (member : node ∈ plan.visited) (boundary : isExit blocks upper node = true) :
    node ∈ plan.exits := by
  have valid := plan.node_valid member
  cases found : blocks[node]? with
  | none => simp [isExit,found] at boundary
  | some block =>
    have atExit : block.pc == upper := by simpa [isExit,found] using boundary
    simpa only [nodeValid,found,atExit,↓reduceIte,List.contains_iff_mem] using valid

/-- Every edge from a visited non-exit node is represented in the returned
    visited region. The premise names the real input adjacency row. -/
theorem Plan.edge_coverage {blocks : Array Graph.Block} {successors : Array (List Nat)}
    {entry lower upper source target : Nat} (plan : Plan blocks successors entry lower upper)
    (member : source ∈ plan.visited) (internal : isExit blocks upper source = false)
    (edge : target ∈ successors[source]?.getD []) : target ∈ plan.visited := by
  have valid := plan.node_valid member
  cases found : blocks[source]? with
  | none => simp [nodeValid,found] at valid
  | some block =>
    have notExit : (block.pc == upper) = false := by simpa [isExit,found] using internal
    simp only [nodeValid,found,notExit,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,
      List.all_eq_true,List.contains_iff_mem] at valid
    exact valid.2 target edge

theorem Plan.exits_are_boundaries {blocks : Array Graph.Block} {successors : Array (List Nat)}
    {entry lower upper node : Nat} (plan : Plan blocks successors entry lower upper)
    (member : node ∈ plan.exits) : node ∈ plan.visited ∧ isExit blocks upper node = true := by
  have checked := plan.checked
  simp only [validates,Bool.and_eq_true,List.all_eq_true] at checked
  simpa only [Bool.and_eq_true,List.contains_iff_mem] using checked.2 node member

/-- Successful adaptation cannot contain an unknown node or an escape to a
    different physical region. The declared exit is the only exception to
    the half-open macro body interval. -/
theorem Plan.visited_location {blocks : Array Graph.Block} {successors : Array (List Nat)}
    {entry lower upper node : Nat} (plan : Plan blocks successors entry lower upper)
    (member : node ∈ plan.visited) :
    ∃ block, blocks[node]? = some block ∧
      (block.pc = upper ∨ lower ≤ block.pc ∧ block.pc < upper) := by
  have valid := plan.node_valid member
  cases found : blocks[node]? with
  | none => simp [nodeValid,found] at valid
  | some block =>
    refine ⟨block,rfl,?_⟩
    by_cases boundary : block.pc = upper
    · exact Or.inl boundary
    · simp only [nodeValid,found,beq_iff_eq,ite_eq_right boundary,Bool.and_eq_true,
        decide_eq_true_eq] at valid
      exact Or.inr valid.1

/-- A path in the exact input graph which has not crossed an exit before its
    last node. Source addresses are used solely to recognize the macro exit;
    no ordering of context node indices is interpreted as control flow. -/
inductive UntilExit (blocks : Array Graph.Block) (successors : Array (List Nat))
    (entry upper : Nat) : Nat → Prop
  | entry : UntilExit blocks successors entry upper entry
  | step {source target : Nat}
      (path : UntilExit blocks successors entry upper source)
      (internal : isExit blocks upper source = false)
      (edge : target ∈ successors[source]?.getD []) :
      UntilExit blocks successors entry upper target

theorem Plan.path_visited {blocks : Array Graph.Block} {successors : Array (List Nat)}
    {entry lower upper node : Nat} (plan : Plan blocks successors entry lower upper)
    (path : UntilExit blocks successors entry upper node) : node ∈ plan.visited := by
  induction path with
  | entry => exact plan.entry_visited
  | step path internal edge ih => exact plan.edge_coverage ih internal edge

/-- Every finite real graph path which first reaches the declared physical
    exit ends at one of the adapter's exact context destinations. This proves
    coverage of the production macro routing, not the byte-loop semantics. -/
theorem Plan.first_exit_covered {blocks : Array Graph.Block} {successors : Array (List Nat)}
    {entry lower upper node : Nat} (plan : Plan blocks successors entry lower upper)
    (path : UntilExit blocks successors entry upper node)
    (boundary : isExit blocks upper node = true) : node ∈ plan.exits :=
  plan.visited_exit (plan.path_visited path) boundary

end Decompiler.MemoryBytes.ByteControlMacro
