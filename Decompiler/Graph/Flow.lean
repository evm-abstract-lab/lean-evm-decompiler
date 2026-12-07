import Decompiler.Graph
import Decompiler.Failure
import Decompiler.Region
import Decompiler.IR.Branch

namespace Decompiler.Graph

def Block.literal? (b : Block) : Option (Nat × Nat) := do
  guard (b.lines.size ≥ 2)
  let i := (← b.lines[b.lines.size-2]?).instruction
  if i == op 0x5f then return (0,0)
  return (← i.pushSize?,i.pushedValue)

/-- Frame termination and faults lead to the virtual sink. Real destinations
    are indexed separately from that sink. -/
structure Flow where
  successors : Array (List Nat)
  predecessors : Array (List Nat)
  dom : Array Nat
  postdom : Array Nat
  normalPostdom : Array Nat
  failureRank : Array (Option Nat)

private def order (adj : Array (List Nat)) (root : Nat) : Array Nat := Id.run do
  let mut visited := Array.replicate adj.size false
  let mut post := #[]
  let mut stack := [(root,false)]
  let edges := adj.foldl (fun s xs => s + xs.length) 0
  for _ in [:2*adj.size+edges+1] do
    let (x,close) :: rest := stack | break
    stack := rest
    if close then post := post.push x
    else if !(visited[x]?.getD true) then
      visited := visited.set! x true
      stack := (x,true) :: stack
      for y in adj[x]?.getD [] do stack := (y,false) :: stack
  return post.reverse

private def intersect (p rank : Array Nat) (a b : Nat) : Nat := Id.run do
  let mut x := a
  let mut y := b
  for _ in [:p.size+1] do
    if x == y then return x
    if rank[x]! > rank[y]! then x := p[x]! else y := p[y]!
  return p.size

/-- Immediate dominators in reverse postorder (Cooper–Harvey–Kennedy).
    An unfinished iteration publishes no tree. It cannot justify dropping edges. -/
def immediateDominators (adj back : Array (List Nat)) (root : Nat) : Array Nat := Id.run do
  let rpo := order adj root
  let n := adj.size
  let mut rank := Array.replicate n n
  for (node,i) in rpo.toList.zipIdx do rank := rank.set! node i
  let mut parent := (Array.replicate n n).set! root root
  for _ in [:min (n+1) 64] do
    let mut changed := false
    for node in rpo do
      if node == root then continue
      let ps := (back[node]?.getD []).filter fun p => parent[p]?.getD n < n
      let p :: xs := ps | continue
      let id := xs.foldl (intersect parent rank) p
      if id < n && parent[node]! != id then
        parent := parent.set! node id
        changed := true
    if !changed then return parent
  return Array.replicate n n

def Flow.dominates (f : Flow) (a b : Nat) : Bool := Id.run do
  let mut current := b
  for _ in [:f.dom.size+1] do
    if a == current then return true
    let some p := f.dom[current]? | break
    if p == current then break
    current := p
  return false

private def buildFlow (a : Analysis) (destinations : Block → Nat → List Nat) : Flow := Id.run do
  let img := a.image
  let n := img.blocks.size
  let mut succ := Array.replicate (n+1) []
  let mut pred := succ
  let mut normal := succ
  let mut normalBack := succ
  for (b,index) in img.blocks.toList.zipIdx do
    let some last := b.lines.back? | continue
    let opc := last.instruction.opcode
    let fall := img.blockIndex.getD b.nextPC n
    let mut targets := []
    if opc == 0x56 || opc == 0x57 then
      targets := destinations b last.pc
      if opc == 0x57 then targets := fall :: targets.erase fall
    else targets := [if SSA.boundaryAfter last.instruction then n else fall]
    succ := succ.set! index targets
    for dest in targets do pred := pred.modify dest (index :: ·)
    let fail := opc == 0xfd || opc == 0xfe || (EvmSemantics.EVM.Decode.opcodeOf opc).isNone
    if !fail then
      normal := normal.set! index targets
      for dest in targets do normalBack := normalBack.modify dest (index :: ·)
  let reverts := img.blocks.map fun b => b.lines.back?.any (·.instruction == op 0xfd)
  return ⟨succ,pred,immediateDominators succ pred 0,immediateDominators pred succ n,immediateDominators normalBack normal n,
    Failure.ranks succ pred reverts⟩

/-- Ordinary graph traversal can follow every legal indirect target, including
    destinations never enumerated by the abstract interpreter. -/
def flow (a : Analysis) : Flow :=
  let img := a.image
  let labels := (IR.Targets.compile img.code).pcs.filterMap (fun d => img.blockIndex[d]?)
  let choices := img.blocks.size :: labels
  buildFlow a (fun _ _ => choices)

/-- Candidate dominance and SCCs order proposals for the region checker. -/
def shapeFacts (a : Analysis) : Flow :=
  let img := a.image
  let end_ := img.blocks.size
  buildFlow a fun b site =>
    match b.literal? with
    | some (_,d) => [if img.labels.contains d then img.blockIndex.getD d end_ else end_]
    | none => end_ :: ((a.hints.getD site []).filterMap fun d => img.blockIndex[d]?).eraseDups

/-- Kosaraju components with at least two distinct entry blocks. Source gaps are
    permitted in a bounded local dispatcher; those cases keep their own entries. -/
def Flow.multiEntry (f : Flow) : Array (Nat × Nat × Array Nat) := Id.run do
  let n := f.successors.size-1
  let adj := (f.successors.map (List.filter (· < n))).set! n (List.range n)
  let traversal := order adj n
  let mut assigned := Array.replicate (n+1) false
  let mut result := #[]
  let edgeCount := f.predecessors.foldl (fun s xs => s+xs.length) 0
  for root in traversal do
    if root == n || assigned[root]! then continue
    let mut stack := [root]
    let mut group := #[]
    let mut set : Std.HashSet Nat := {}
    for _ in [:n+edgeCount+1] do
      let x :: rest := stack | break
      stack := rest
      if x == n || assigned[x]! then continue
      assigned := assigned.set! x true
      group := group.push x
      set := set.insert x
      for y in f.predecessors[x]! do stack := y :: stack
    if group.size < 2 then continue
    let entries := group.filter fun x => x == 0 || (f.predecessors[x]!).any (!set.contains ·)
    let first := group.foldl min n
    let last := group.foldl max 0
    if entries.size ≥ 2 && last-first+1 ≤ 3*group.size && last-first < 256 then
      result := result.push (first,last+1,group)
  return result

end Decompiler.Graph
