import Std

namespace Decompiler.MemoryBytes.Schedule

/-- A finite graph over array indices. The caller has already charged every
    edge to its analysis budget. This module does not identify a jump to a
    smaller source address with a cycle. -/
structure Graph where
  successors : Array (List Nat)
  predecessors : Array (List Nat)
  edges : Nat

def build (successors : Array (List Nat)) : Option Graph := Id.run do
  let mut predecessors := Array.replicate successors.size ([] : List Nat)
  let mut edges := 0
  for (targets,source) in successors.toList.zipIdx do
    for target in targets do
      if target ≥ successors.size then return none
      predecessors := predecessors.modify target (source :: ·)
      edges := edges+1
  return some ⟨successors,predecessors,edges⟩

/-- Mark precisely the nodes in nontrivial SCCs or with a self edge. Ordinary
    backwards edges in an acyclic graph remain eligible for propagation.
    Both traversals have explicit bounds derived from vertices and edges;
    an unfinished traversal is rejected, never used to cut a dependency. -/
def cyclic (graph : Graph) : Option (Array Bool) := Id.run do
  let n := graph.successors.size
  let mut seen := Array.replicate n false
  let mut finished : Array Nat := #[]
  let mut todo := (List.range n).map fun node => (node,false)
  for _ in [:2*n+graph.edges+1] do
    let (node,close) :: rest := todo | break
    todo := rest
    if close then finished := finished.push node
    else if !(seen[node]?.getD true) then
      seen := seen.set! node true
      todo := (node,true) :: todo
      for target in graph.successors[node]?.getD [] do
        todo := (target,false) :: todo
  if !todo.isEmpty || finished.size != n then return none
  let mut assigned := Array.replicate n false
  let mut result := Array.replicate n false
  let mut remaining := n+graph.edges+1
  for root in finished.reverse do
    if assigned[root]?.getD true then continue
    let mut group : List Nat := []
    let mut pending := [root]
    for _ in [:remaining] do
      let node :: rest := pending | break
      pending := rest
      remaining := remaining-1
      if assigned[node]?.getD true then continue
      assigned := assigned.set! node true
      group := node :: group
      for parent in graph.predecessors[node]?.getD [] do
        pending := parent :: pending
    if !pending.isEmpty then return none
    if group.length > 1 || (graph.successors[root]?.getD []).contains root then
      for node in group do result := result.set! node true
  return some result

end Decompiler.MemoryBytes.Schedule
