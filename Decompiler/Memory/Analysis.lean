import Decompiler.Memory.Preimage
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

private def stable : Key → Bool
  | .literal _ | .environment _ | .calldata _ => true
  | .offset a _ => stable a
  | .variable _ => false

private def boundary (facts : Facts) (advanced : Bool) : Facts :=
  facts.filter fun c => if advanced then stable c.key else c.key matches .literal _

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
  | .load key => ⟨origins facts key,[],[],[]⟩
  | .hash key size => Id.run do
    let a := origins facts key
    let b := origins facts (key.add 32)
    if size == some 32 then return ⟨a,[],[],[]⟩
    if size.isSome && size != some 64 then return {}
    if !a.isEmpty && !b.isEmpty then return ⟨a,b,[],[]⟩
    -- Shared helpers often receive a symbolic base and hash [0,base+64).
    -- Offer the pair; the executable checks both actual addresses and length.
    if let last :: prior :: _ := facts then
      if prior.key.add 32 == last.key then return ⟨prior.sites,last.sites,[],[]⟩
    return ⟨a,b,[],[]⟩
  | _ => {}

private def literal : Key → Option Nat
  | .literal n => some n
  | _ => none

structure Block where
  events : Array (Nat × Access)
  edges : List Nat
  hints : Array (Nat × IR.MemoryHint) := #[]
  deriving Inhabited

private def summarize (image : Graph.Image) (advanced : Bool) (numeric : Std.HashMap Nat IR.MemoryHint)
    (block : Graph.Block) : Block := Id.run do
  let mut defs : Std.HashMap Ref Key := {}
  let mut events := #[]
  let mut plans := #[]
  let mut loads : List (Key × Key) := []
  let mut jump := none
  for row in block.lines do
    let opc := row.instruction.opcode
    let operand := fun (n : Nat) =>
      let ref := row.inputs[n]?.getD (.entry block.pc n)
      defs.getD ref (.variable ref)
    let hint := numeric.getD row.pc {}
    let root := operand 0
    let b := operand 1
    let c := operand 2
    let destination := if opc == 0x3c then b else root
    let a := if advanced && hint.offsets.length == 1 && (literal destination).isNone && opc != 0x3c then
        .literal hint.offsets.head! else root
    let input := match opc with
      | 0xf1 | 0xf2 => some 3 | 0xf4 | 0xfa => some 2 | 0xf0 | 0xf5 => some 1 | _ => none
    let length := if let some i := input then literal (operand (i+1)) else if [0x37,0x39,0x3e,0x5e].contains opc then literal c else if opc == 0x3c then literal (operand 3)
      else if opc == 0x51 || opc == 0x52 then some 32 else if opc == 0x53 then some 1 else literal b
    let localHint : IR.MemoryHint := ⟨(literal (input.map operand |>.getD destination)).toList,length.toList,[]⟩
    if advanced && [0x20,0x51,0x52,0x53,0x37,0x39,0x3c,0x3e,0x5e,0xa0,0xa1,0xa2,0xa3,0xa4,0xf0,0xf1,0xf2,0xf3,0xf4,0xf5,0xfa,0xfd].contains opc then
      plans := plans.push (row.pc,localHint.union hint)
    if let some result := row.output then
      let key : Key := Id.run do
        if opc ≥ 0x5f && opc ≤ 0x7f then return .literal row.instruction.pushedValue
        if opc == 0x01 then
          if let some k := literal a then return b.add k
          if let some k := literal b then return a.add k
        if opc == 0x03 then
          if let some k := literal b then return a.add (UInt256.size-k)
        if advanced then
          if let some values := (List.range row.inputs.length).mapM (fun i => literal (operand i)) then
            if let some v := Word.eval opc (values.map UInt256.ofNat) then return .literal v.toNat
          if [0x30,0x32,0x33,0x34,0x36].contains opc then return .environment opc
          if opc == 0x35 then
            if let some offset := literal a then return .calldata offset
          if opc == 0x51 then
            if let [v] := hint.values then return .literal v
            if let some (_,k) := loads.find? (fun x => x.1 == a) then return k
          if a == b && (opc == 0x03 || opc == 0x18) then return .literal 0
        return .variable result
      defs := defs.insert result key
      if advanced && opc == 0x51 then loads := ((a,key) :: loads).take 32
    let access : Option Access := match opc with
      | 0x51 => some (.load a)
      | 0x52 => some (.put a)
      | 0x53 => some (.kill a 1)
      | 0x20 => some (.hash a (literal b))
      | 0xf3 | 0xfd | 0xa0 | 0xa1 | 0xa2 | 0xa3 | 0xa4 =>
        if advanced then some (.hash a (literal b)) else none
      | 0x37 | 0x39 | 0x3e | 0x5e => some ((literal c).map (Access.kill a) |>.getD .forget)
      | 0x3c => some ((literal (operand 3)).map (Access.kill b) |>.getD .forget)
      | 0xf1 | 0xf2 | 0xf4 | 0xfa =>
        let out := if opc == 0xf1 || opc == 0xf2 then 5 else 4
        if advanced then some ((literal (operand (out+1))).map (Access.kill (operand out)) |>.getD .forget)
        else some .forget
      | _ => none
    if advanced then
      if let some i := input then events := events.push (row.pc,.hash (operand i) length)
    if let some x := access then
      events := events.push (row.pc,x)
      if advanced then
        match x with
        | .put k => loads := loads.filter fun v => v.1.disjoint 32 k 32
        | .kill k n => if n != 0 then loads := loads.filter fun v => v.1.disjoint 32 k n
        | .forget => loads := []
        | _ => pure ()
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
  return ⟨events,edges,plans⟩

/-- The synthetic tail node distributes an unknown jump to all legal labels.
    Joins keep common absolute ranges and bounded disjunctions of reaching
    writers. Local symbolic bases expire at re-entry to a block. -/
private def compile (source : ByteArray) (lines : Array Line) (advanced : Bool)
    (numeric : Std.HashMap Nat IR.MemoryHint) : Array IR.MemoryUse × Array IR.MemoryHint := Id.run do
  let img := Graph.index source (lines.toList.map (·.instruction))
  let n := img.blocks.size
  let labels := img.sortedLabels.toList.filterMap fun pc => img.blockIndex[pc]?
  let blocks := (img.blocks.map (summarize img advanced numeric)).push ⟨#[],labels,#[]⟩
  let mut incoming : Array (Option Facts) := (Array.replicate (n+1) none).set! 0 (some [])
  let mut todo := [0]
  let mut queued := ({} : Std.HashSet Nat).insert 0
  for _ in [:16*(n+1)+64] do
    let id :: rest := todo | break
    todo := rest
    queued := queued.erase id
    let block := blocks[id]!
    let output := boundary (block.events.foldl (fun f (pc,ev) => transfer f pc ev) ((incoming[id]!).getD [])) advanced
    for succ in block.edges do
      let old := incoming[succ]!
      let next := old.map (join · output) |>.getD output
      if old != some next then
        incoming := incoming.set! succ (some next)
        unless queued.contains succ do
          todo := succ :: todo
          queued := queued.insert succ
  let mut result := Array.replicate source.size ({} : IR.MemoryUse)
  let mut hints := if advanced then Array.replicate source.size ({} : IR.MemoryHint) else #[]
  for id in [:n] do
    for (pc,h) in blocks[id]!.hints do hints := hints.setIfInBounds pc h
    let mut facts := if todo.isEmpty then (incoming[id]!).getD [] else []
    for (pc,ev) in blocks[id]!.events do
      let mut use := offer facts ev
      if advanced then
        if let .load _ := ev then
          let alternatives := (hints[pc]?.getD {}).offsets.flatMap fun off => origins facts (.literal off)
          use := {use with first := (((use.first ++ alternatives).eraseDups).mergeSort).take 8}
      if !use.first.isEmpty || !use.second.isEmpty then result := result.setIfInBounds pc use
      facts := transfer facts pc ev
  if advanced then
    for b in img.blocks do result := Preimage.specialize b hints result
    let mut parents := Array.replicate n ([] : List Nat)
    for id in [:n] do
      for dst in blocks[id]!.edges do
        if dst < n then parents := parents.modify dst (id :: ·)
    result := Preimage.predecessors img parents hints result
  return (result,hints)

def analyze (source : ByteArray) (lines : Array Line) := (compile source lines false {}).1

def specialize (source : ByteArray) (lines : Array Line) (numeric : Std.HashMap Nat IR.MemoryHint) : IR.MemoryMode :=
  let (uses,hints) := compile source lines true numeric
  .regions uses hints

end Decompiler.MemoryAnalysis
