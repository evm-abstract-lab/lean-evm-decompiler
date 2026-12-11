import Decompiler.Memory.RangeFlow
import Decompiler.Graph

namespace Decompiler.MemoryBytes.ByteControl

open EvmSemantics MemoryRangeFlow

/-- One physical block entered under one actual range-certificate key. The
    state is the certificate's closed state at that key, never a fresh stack
    guessed from the source PC or a projected return destination. -/
structure Node where
  key : Key
  block : Nat
  state : State
  deriving BEq, Inhabited

structure Data where
  nodes : Array Node
  successors : Array (List Nat)
  interior : Array (List Key)
  entry : Nat
  processed : Nat

private def pairsBefore : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [],_ => true
  | _::_,[] => false
  | a::as,b::bs =>
      if a.1 != b.1 then a.1 < b.1 else if a.2 != b.2 then a.2 < b.2
      else pairsBefore as bs

/-- Stable order makes context scheduling independent of hash-table layout. -/
def keyBefore (a b : Key) : Bool :=
  if a.1 != b.1 then a.1 < b.1 else if a.2.height != b.2.height then a.2.height < b.2.height
  else pairsBefore a.2.continuations b.2.continuations

private def sameBlock (a b : Graph.Block) : Bool :=
  a.pc == b.pc && a.nextPC == b.nextPC && a.lines == b.lines &&
  a.exitStack.block == b.exitStack.block && a.exitStack.skipped == b.exitStack.skipped &&
  a.exitStack.words == b.exitStack.words

/-- Check the compiled source and the block partition actually consumed by
    ByteFlow. Cached source PCs or an unrelated image cannot supply routes. -/
def sourceMatches (ranges : MemoryRangeFlow.Plan) (img : Graph.Image) : Bool :=
  let expected := Graph.index ranges.source img.ops.toList
  decide (img.code = ranges.source) &&
  (⟨(img.ops.toList.flatMap (·.encode)).toArray⟩ : ByteArray) == ranges.source &&
  img.blocks.size == expected.blocks.size &&
  (img.blocks.toList.zip expected.blocks.toList).all (fun (a,b) => sameBlock a b) &&
  img.blockIndex.size == expected.blockIndex.size &&
  expected.blockIndex.toList.all (fun (pc,id) => img.blockIndex[pc]? == some id)

def coversExit (data : Data) (successors : List Nat) (destination : Key) : Bool :=
  successors.any fun target => (data.nodes[target]?).any (fun node => decide (node.key = destination))

def hasKey (keys : List Key) (destination : Key) : Bool :=
  keys.any (fun other => decide (other = destination))

def coversTransition (img : Graph.Image) (data : Data) (inside : List Key)
    (successors : List Nat) (destination : Key) : Bool :=
  if img.blockIndex.contains destination.1 then coversExit data successors destination
  else hasKey inside destination

def localValid (ranges : MemoryRangeFlow.Plan) (img : Graph.Image) (data : Data)
    (body : IR.Body) (block : Graph.Block) (inside : List Key) (successors : List Nat) (k : Key) : Bool :=
  match ranges.states[k]? with
  | none => false
  | some state =>
    block.lines.any (·.pc == k.1) && decide (key body (k.1,state) = k) &&
    (outgoing body (k.1,state)).all fun destination =>
      coversTransition img data inside successors (key body destination)

def nodeValid (ranges : MemoryRangeFlow.Plan) (img : Graph.Image) (data : Data)
    (body : IR.Body) (index : Nat) : Bool :=
  match data.nodes[index]?,data.interior[index]?,data.successors[index]? with
  | some node,some inside,some successors =>
    match img.blocks[node.block]? with
    | none => false
    | some block =>
      node.key.1 == block.pc && decide (ranges.states[node.key]? = some node.state) &&
      hasKey inside node.key &&
      inside.all (localValid ranges img data body block inside successors) &&
      successors.all (fun target => target < data.nodes.size)
  | _,_,_ => false

def validates (ranges : MemoryRangeFlow.Plan) (img : Graph.Image) (data : Data) : Bool :=
  let body := ranges.body
  sourceMatches ranges img && data.successors.size == data.nodes.size &&
  data.interior.size == data.nodes.size &&
  (data.nodes[data.entry]?).any (fun node => decide (node.key = key body (0,{}))) &&
  (List.range data.nodes.size).all (nodeValid ranges img data body)

/-- The exact graph returned to production carries the source identity and
    local closure check. This is a graph-adapter certificate; it does not
    replace the source execution theorem or prove ByteFlow transfer sound. -/
structure Plan (ranges : MemoryRangeFlow.Plan) (img : Graph.Image) extends Data where
  checked : validates ranges img toData = true

private def walk (ranges : MemoryRangeFlow.Plan) (img : Graph.Image)
    (body : IR.Body) (indices : Std.HashMap Key Nat) (node : Node) (budget : Nat) :
    Option (List Key × List Nat × Nat) := Id.run do
  let some block := img.blocks[node.block]? | return none
  let mut seen : Std.HashSet Key := {}
  let mut inside : List Key := []
  let mut successors : List Nat := []
  let mut pending := [node.key]
  let mut processed := 0
  for _ in [:budget+1] do
    let current :: rest := pending | break
    pending := rest
    if seen.contains current then continue
    processed := processed+1
    if processed > budget then return none
    let some state := ranges.states[current]? | return none
    if !(block.lines.any (·.pc == current.1)) then return none
    seen := seen.insert current
    inside := current :: inside
    for destination in outgoing body (current.1,state) do
      processed := processed+1
      if processed > budget then return none
      let target := key body destination
      if img.blockIndex.contains target.1 then
        let some index := indices[target]? | return none
        if !successors.contains index then successors := index :: successors
      else pending := target :: pending
  if !pending.isEmpty then return none
  return some (inside.reverse,successors.mergeSort,processed)

/-- Expand only keys present in the closed range certificate. Every internal
    instruction follows `outgoing` and looks up its real next key. A source
    block's numeric successor projection is never used to invent a context.
    Budget charges include internal states, edges, and the closure recheck;
    failure returns no graph so the caller can retain its previous fallback. -/
def build (ranges : MemoryRangeFlow.Plan) (img : Graph.Image) (budget : Nat := 1000000) :
    Option (Plan ranges img) := Id.run do
  if !sourceMatches ranges img then return none
  let body := ranges.body
  let mut processed := 2*ranges.source.size+ranges.states.size
  if processed > budget then return none
  let nodes := ((ranges.states.toList.filterMap fun (k,state) => do
    let block ← img.blockIndex[k.1]?
    return ({key := k,block,state} : Node)).mergeSort
      (fun a b => keyBefore a.key b.key)).toArray
  let mut indices : Std.HashMap Key Nat := {}
  for (node,index) in nodes.toList.zipIdx do indices := indices.insert node.key index
  let some entry := indices[key body (0,{})]? | return none
  let mut successors : Array (List Nat) := #[]
  let mut interior : Array (List Key) := #[]
  for node in nodes do
    let some (inside,next,spent) := walk ranges img body indices node ((budget-processed)/2)
      | return none
    -- The independent check below traverses these same interior edges again.
    processed := processed+2*spent+next.length+1
    if processed > budget then return none
    interior := interior.push inside
    successors := successors.push next
  let data : Data := ⟨nodes,successors,interior,entry,processed⟩
  if checked : validates ranges img data then return some ⟨data,checked⟩
  else return none

end Decompiler.MemoryBytes.ByteControl
