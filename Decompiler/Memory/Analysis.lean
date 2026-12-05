import Decompiler.Graph
import Decompiler.IR.Memory

namespace Decompiler.MemoryAnalysis
open EvmSemantics SSA

abbrev Key := Graph.Address Ref

structure Cell where
  key : Key
  sites : List Nat
  deriving BEq

abbrev Facts := List Cell

private def origins (facts : Facts) (key : Key) : List Nat :=
  ((facts.find? (fun c => c.key == key)).map (·.sites)).getD []

private def join (a b : Facts) : Facts := a.filterMap fun c => Id.run do
  let other := origins b c.key
  if other.isEmpty then return none
  let sites := (c.sites ++ other).mergeSort |>.eraseDups
  if sites.length > 8 then return none
  return some {c with sites}

private def invalidate (facts : Facts) (key : Key) (width : Nat) : Facts :=
  facts.filter fun c => c.key.disjoint 32 key width

private def boundary (facts : Facts) : Facts := facts.filter fun c => c.key matches .literal _

inductive Access where
  | put (key : Key)
  | kill (key : Key) (size : Nat)
  | load (key : Key)
  | hash (key : Key) (size : Option Nat)
  | forget
  deriving Inhabited

private def transfer (facts : Facts) (pc : Nat) : Access → Facts
  | .put key => (⟨key,[pc]⟩ :: invalidate facts key 32).take 32
  | .kill key size => if size == 0 then facts else invalidate facts key size
  | .forget => []
  | _ => facts

private def offer (facts : Facts) : Access → IR.MemoryUse
  | .load key => ⟨origins facts key,[]⟩
  | .hash key size => Id.run do
    let a := origins facts key
    let b := origins facts (key.add 32)
    if size == some 32 then return ⟨a,[]⟩
    if size.isSome && size != some 64 then return {}
    if !a.isEmpty && !b.isEmpty then return ⟨a,b⟩
    -- Shared helpers often receive a symbolic base and hash [0,base+64).
    -- Offer the pair; the executable checks both actual addresses and length.
    if let last :: prior :: _ := facts then
      if prior.key.add 32 == last.key then return ⟨prior.sites,last.sites⟩
    return ⟨a,b⟩
  | _ => {}

private def literal : Key → Option Nat
  | .literal n => some n
  | _ => none

structure Block where
  events : Array (Nat × Access)
  edges : List Nat
  deriving Inhabited

private def summarize (image : Graph.Image) (block : Graph.Block) : Block := Id.run do
  let mut defs : Std.HashMap Ref Key := {}
  let mut events := #[]
  let mut jump := none
  for row in block.lines do
    let opc := row.instruction.opcode
    let operand := fun (n : Nat) =>
      let ref := row.inputs[n]?.getD (.entry block.pc n)
      defs.getD ref (.variable ref)
    let a := operand 0
    let b := operand 1
    let c := operand 2
    if let some result := row.output then
      let key : Key := Id.run do
        if opc ≥ 0x5f && opc ≤ 0x7f then return .literal row.instruction.pushedValue
        if opc == 0x01 then
          if let some k := literal a then return b.add k
          if let some k := literal b then return a.add k
        if opc == 0x03 then
          if let some k := literal b then return a.add (UInt256.size-k)
        return .variable result
      defs := defs.insert result key
    let access : Option Access := match opc with
      | 0x51 => some (.load a)
      | 0x52 => some (.put a)
      | 0x53 => some (.kill a 1)
      | 0x20 => some (.hash a (literal b))
      | 0x37 | 0x39 | 0x3e | 0x5e => some ((literal c).map (Access.kill a) |>.getD .forget)
      | 0x3c => some ((literal (operand 3)).map (Access.kill b) |>.getD .forget)
      | 0xf1 | 0xf2 | 0xf4 | 0xfa => some .forget
      | _ => none
    if let some x := access then events := events.push (row.pc,x)
    if opc == 0x56 || opc == 0x57 then jump := some (literal a)
  let last := (block.lines.back?.map (·.instruction.opcode)).getD 0
  let fall := (image.blockIndex[block.nextPC]?).toList
  let edges := match jump with
    | some target =>
      let taken := match target with
        | some pc => if image.labels.contains pc then (image.blockIndex[pc]?).toList else []
        | none => [image.blocks.size]
      if last == 0x57 then taken ++ fall else taken
    | none => if [0x00,0xf3,0xfd,0xfe,0xff].contains last then [] else fall
  return ⟨events,edges⟩

/-- The synthetic tail node distributes an unknown jump to all legal labels.
    Joins keep common absolute ranges and bounded disjunctions of reaching
    writers. Local symbolic bases expire at re-entry to a block. -/
def analyze (source : ByteArray) (lines : Array Line) : Array IR.MemoryUse := Id.run do
  let img := Graph.index source (lines.toList.map (·.instruction))
  let n := img.blocks.size
  let labels := img.sortedLabels.toList.filterMap fun pc => img.blockIndex[pc]?
  let blocks := (img.blocks.map (summarize img)).push ⟨#[],labels⟩
  let mut incoming : Array (Option Facts) := (Array.replicate (n+1) none).set! 0 (some [])
  let mut todo := [0]
  let mut queued := ({} : Std.HashSet Nat).insert 0
  for _ in [:16*(n+1)+64] do
    let id :: rest := todo | break
    todo := rest
    queued := queued.erase id
    let block := blocks[id]!
    let output := boundary (block.events.foldl (fun f (pc,ev) => transfer f pc ev) ((incoming[id]!).getD []))
    for succ in block.edges do
      let old := incoming[succ]!
      let next := old.map (join · output) |>.getD output
      if old != some next then
        incoming := incoming.set! succ (some next)
        unless queued.contains succ do
          todo := succ :: todo
          queued := queued.insert succ
  let mut result := Array.replicate source.size ({} : IR.MemoryUse)
  for id in [:n] do
    let mut facts := if todo.isEmpty then (incoming[id]!).getD [] else []
    for (pc,ev) in blocks[id]!.events do
      let use := offer facts ev
      if !use.first.isEmpty || !use.second.isEmpty then result := result.setIfInBounds pc use
      facts := transfer facts pc ev
  return result

end Decompiler.MemoryAnalysis
