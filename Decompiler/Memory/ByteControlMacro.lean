import Decompiler.Graph

namespace Decompiler.MemoryBytes.ByteControlMacro

/-- Actual nodes visited by the contextual macro adapter and all of its
    discovered exit contexts. These are node indices, never source PCs. -/
structure Data where
  visited : List Nat
  exits : List Nat
  processed : Nat

def isExit (blocks : Array Graph.Block) (upper node : Nat) : Bool :=
  (blocks[node]?).any (fun block => block.pc == upper)

def nodeValid (blocks : Array Graph.Block) (successors : Array (List Nat))
    (lower upper : Nat) (data : Data) (node : Nat) : Bool :=
  match blocks[node]? with
  | none => false
  | some block =>
    if block.pc == upper then data.exits.contains node
    else lower ≤ block.pc && block.pc < upper &&
      (successors[node]?.getD []).all data.visited.contains

/-- Recheck the adapter's complete visited region. An exit terminates this
    traversal; every other visited node must stay in the physical macro and
    account for every actual contextual successor. A missing node/row or an
    unexplained escape cannot certify a truncated macro graph. -/
def validates (blocks : Array Graph.Block) (successors : Array (List Nat))
    (entry lower upper : Nat) (data : Data) : Bool :=
  successors.size == blocks.size && data.visited.contains entry &&
  data.visited.all (nodeValid blocks successors lower upper data) &&
  data.exits.all (fun node => data.visited.contains node && isExit blocks upper node)

/-- This certificate covers the control adapter only. The caller still needs
    its existing byte-loop summary and physical-boundary validation. -/
structure Plan (blocks : Array Graph.Block) (successors : Array (List Nat))
    (entry lower upper : Nat) extends Data where
  checked : validates blocks successors entry lower upper toData = true

/-- The production contextual-macro walker, extracted without changing its
    route selection. Stop at every context whose physical PC is `upper`;
    otherwise follow the real graph through `[lower,upper)`. Exhaustion or
    an unexplained escape rejects the entire adapter. The returned cost also
    charges the independent node/edge closure check below. -/
def build (blocks : Array Graph.Block) (successors : Array (List Nat))
    (entry lower upper budget : Nat) : Option (Plan blocks successors entry lower upper) := Id.run do
  let mut pending := [entry]
  let mut seen : Std.HashSet Nat := {}
  let mut exits : List Nat := []
  let mut processed := 0
  for _ in [:budget+1] do
    let node :: rest := pending | break
    pending := rest
    if seen.contains node then continue
    seen := seen.insert node
    processed := processed+1
    if processed > budget then return none
    let some block := blocks[node]? | return none
    if block.pc == upper then exits := node :: exits
    else
      if !(lower ≤ block.pc && block.pc < upper) then return none
      let next := successors[node]?.getD []
      processed := processed+next.length
      if processed > budget then return none
      pending := next ++ pending
  if !pending.isEmpty then return none
  -- The closure checker revisits each internal edge, plus each exit record.
  processed := 2*processed+exits.length+1
  if processed > budget then return none
  let data : Data := ⟨seen.toList.mergeSort,exits.mergeSort,processed⟩
  if checked : validates blocks successors entry lower upper data then
    return some ⟨data,checked⟩
  else return none

end Decompiler.MemoryBytes.ByteControlMacro
