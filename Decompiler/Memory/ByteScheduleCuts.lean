import Decompiler.Memory.ByteSchedule

namespace Decompiler.MemoryBytes.Schedule

/-- Removing every edge into a cut point leaves a strictly ranked graph.
    A byte fact can travel between cuts within one dynamic traversal, while
    a producer cannot be revisited without crossing a retirement boundary. -/
structure CutPlan where
  cuts : Array Bool
  ranks : Array Nat
  deriving Inhabited, Repr

def CutPlan.cutsAt (plan : CutPlan) (node : Nat) : Bool := plan.cuts[node]?.getD true

def CutPlan.rank (plan : CutPlan) (node : Nat) : Nat := plan.ranks[node]?.getD 0

/-- The certificate is checked against every actual dependency edge. A DFS
    traversal is only a proposal: neither source-PC ordering nor a claimed
    loop header is trusted as evidence that all cycles have been cut. -/
def CutPlan.checked (plan : CutPlan) (graph : Graph) : Bool :=
  plan.cuts.size == graph.successors.size && plan.ranks.size == graph.successors.size &&
    (List.range graph.successors.size).all fun source =>
      (graph.successors[source]?.getD []).all fun target =>
        target < graph.successors.size &&
          (plan.cutsAt target || plan.rank source < plan.rank target)

/-- Unchecked DFS proposal; only `feedbackCuts` publishes a usable plan. -/
def proposeCuts (graph : Graph) : Option CutPlan := Id.run do
  let n := graph.successors.size
  let mut seen := Array.replicate n false
  let mut finished : Array Nat := #[]
  let mut pending := (List.range n).map fun node => (node,false)
  for _ in [:2*n+graph.edges+1] do
    let (node,close) :: rest := pending | break
    pending := rest
    if close then finished := finished.push node
    else if !(seen[node]?.getD true) then
      seen := seen.set! node true
      pending := (node,true) :: pending
      for target in graph.successors[node]?.getD [] do
        pending := (target,false) :: pending
  if !pending.isEmpty || finished.size != n then return none
  let mut ranks := Array.replicate n 0
  for (node,rank) in finished.reverse.toList.zipIdx do ranks := ranks.set! node rank
  let mut cuts := Array.replicate n false
  for source in [:n] do
    for target in graph.successors[source]?.getD [] do
      if target ≥ n then return none
      -- Reverse finishing order already ranks acyclic dependencies. Every
      -- remaining violation selects its actual target as a feedback cut.
      if ranks[target]?.getD 0 ≤ ranks[source]?.getD 0 then cuts := cuts.set! target true
  return some ⟨cuts,ranks⟩

def certifyCuts (graph : Graph) (proposal : CutPlan) : Option CutPlan :=
  if proposal.checked graph then some proposal else none

def feedbackCuts (graph : Graph) : Option CutPlan :=
  (proposeCuts graph).bind (certifyCuts graph)

end Decompiler.MemoryBytes.Schedule
