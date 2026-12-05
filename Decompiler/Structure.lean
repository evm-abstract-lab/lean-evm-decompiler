import Decompiler.Graph.Flow

namespace Decompiler.Structure

open Graph

inductive Strategy where
  | dispatcher | split
  deriving DecidableEq, Repr, Inhabited

/-- Instruction-index spans are half-open. A continuation label belongs to the
    following region, so nested branches may share a join without copying it. -/
private inductive Shape where
  | sharedFailure (w : Nat) (copy : TailCopy)
  | failPath (operand : BranchOperand) (from_ : Nat)
  | wordTable (depth : Nat) (arms : Array WordCase)
  | splitCycle (cases : Array StateCase) (order : List Nat)
  | machine (cases : Array StateCase)
  | cloneTail (cond : Bool) (w : Nat) (copy : TailCopy)
  | direct (conditional : Bool) (width dest : Nat)
  | computed (cond : Bool) (code : Array Instr) (dest : Nat)
  | indirect (conditional : Bool) (cases : DispatchInfo)
  | guard_ (operand : BranchOperand) (from_ : Nat)
  | single (operand : BranchOperand) (from_ : Nat)
  | diamond (operand : BranchOperand) (from_ skip yes endWidth : Nat)
  | preLoop (headEnd bodyStart back : Nat) (operand : BranchOperand) (backWidth : Nat)
  | postLoop (branch : Nat) (operand : BranchOperand)

private structure Plan where
  stop : Nat
  shape : Shape

private abbrev Plans := Array (List Plan)

private def add (plans : Plans) (start stop : Nat) (s : Shape) : Plans :=
  if start < stop && stop ≤ plans.size then plans.modify start (⟨stop,s⟩ :: ·) else plans

private def literalBefore (img : Image) (j : Nat) : Option (Nat × Nat) := do
  guard (j > 0)
  let i ← img.ops[j-1]?
  if i == op 0x5f then return (0,0)
  return (← i.pushSize?,i.pushedValue)

private def branchRegions (a : Analysis) (flow : Flow) (plans : Plans) (b : Block)
    (bi j start dest : Nat) (k : BranchOperand) : Plans := Id.run do
  let img := a.image
  let some ti := img.index[dest]? | return plans
  let some tb := img.blockIndex[dest]? | return plans
  let head := img.index.getD b.pc j
  let mut p := plans
  if ti ≤ start then
    if flow.dominates tb bi then p := add p ti (j+1) (.postLoop start k)
    return p
  let some next := img.blockIndex[b.nextPC]?.bind (img.blocks[·]?) | return p
  let join := flow.postdom[bi]?.bind (img.blocks[·]?) |>.map (·.pc)
  let normalJoin := flow.normalPostdom[bi]?.bind (img.blocks[·]?) |>.map (·.pc)
  let straightThrough := next.nextPC == dest && next.lines.back?.any (!SSA.boundaryAfter ·.instruction)
  if join == some dest || normalJoin == some dest || straightThrough then
    p := add p start ti (.single k (j+1))
  if ti ≥ 2 && img.ops[ti-1]?.any (· == op 0x56) then
    if let some (width,endPC) := literalBefore img (ti-1) then
      if endPC == b.pc && b.lines[0]?.any (·.instruction == op 0x5b) && head < start then
        let backBlock := flow.predecessors[bi]?.getD [] |>.find? fun x =>
          img.blocks[x]?.any (·.nextPC == dest)
        if backBlock.any (flow.dominates bi) then
          p := add p head ti (.preLoop start (j+1) (ti-2) k width)
      else if endPC > dest && img.labels.contains endPC &&
          (join == some endPC || normalJoin == some endPC) then
        if let some endIx := img.index[endPC]? then
          if (flow.predecessors[tb]?.getD []).all (· == bi) then
            p := add p start endIx (.diamond k (j+1) (ti-2) (ti+1) width)
  if let some fi := img.blockIndex[b.nextPC]? then
    if (flow.failureRank[fi]?.join).isSome && ti-(j+1) ≤ 512 then
      if Failure.closed b.nextPC (img.ops.extract (j+1) ti) then
        p := add p start ti (.failPath k (j+1))
  if next.nextPC == dest && next.lines.back?.any (·.instruction == op 0xfd) then
    let prep := img.ops.extract (j+1) (ti-1)
    if prep.all SSA.straight then p := add p start ti (.guard_ k (j+1))
  return p

private def wordCase (img : Image) (i : Nat) : Option (Nat × WordCase) := do
  let dup ← img.ops[i]?
  guard (0x80 ≤ dup.opcode && dup.opcode ≤ 0x8f)
  let lit ← img.ops[i+1]?
  guard (lit == op 0x5f || lit.pushSize?.isSome)
  guard (img.ops[i+2]? == some (op 0x14) && img.ops[i+4]? == some (op 0x57))
  let (width,dest) ← literalBefore img (i+4)
  guard (img.labels.contains dest)
  return (dup.opcode.toNat-0x80,⟨lit,width,dest⟩)

private def wordTables (img : Image) (plans : Plans) : Plans := Id.run do
  let mut p := plans
  let mut i := 0
  for _ in [:img.ops.size] do
    if i ≥ img.ops.size then break
    let some (depth,c) := wordCase img i | i := i+1; continue
    let start := i
    let mut arms := #[c]
    i := i+5
    for _ in [:img.ops.size/5] do
      let some (other,arm) := wordCase img i | break
      if other != depth then break
      arms := arms.push arm
      i := i+5
    if arms.size ≥ 2 then p := add p start i (.wordTable depth arms)
  return p

private def ringOrder (cs : Array StateCase) (members : List Nat) : Option (List Nat) := do
  guard (2 ≤ members.length && members.length ≤ 8 && cs.size ≤ 16)
  guard (members.length * (cs.foldl (fun n c => n+c.code.size) 0) ≤ 4096)
  let some head := members.min? | none
  let mut current := head
  let mut order := #[]
  for _ in members do
    guard (!order.contains current)
    let c ← cs.find? (·.pc == current)
    let targets ← c.successors
    let [next] := (targets.filter members.contains).eraseDups | none
    order := order.push current
    current := next
  guard (current == head && validRing cs order.toList)
  return order.toList

private def producer (img : Image) (head j dest : Nat) : Option (Nat × Array Instr) := Id.run do
  for length in [1:min 16 (j-head)+1] do
    let ops := img.ops.extract (j-length) j
    if (Target.result ops).map (·.toNat) == some dest then return some (j-length,ops)
  return none

private def plans (a : Analysis) (flow : Flow) (strategy : Strategy) : Plans := Id.run do
  let img := a.image
  let mut out := Array.replicate img.ops.size []
  let mut copyBytes := 0
  for (b,bi) in img.blocks.toList.zipIdx do
    let some last := b.lines.back? | continue
    let opc := last.instruction.opcode
    if opc != 0x56 && opc != 0x57 then continue
    let conditional := opc == 0x57
    let some j := img.index[last.pc]? | continue
    let hints := a.hints.getD last.pc []
    if let some (width,dest) := b.literal? then
      if img.labels.contains dest then
        out := add out (j-1) (j+1) (.direct conditional width dest)
        if let some dst := img.blockIndex[dest]? then
          if let some target := img.blocks[dst]? then
            let bytes := target.nextPC-target.pc
            if (flow.predecessors[dst]?.getD []).length > 1 && bytes ≤ 48 && copyBytes+bytes ≤ 2048 then
              let copy : TailCopy := ⟨dest,target.lines.map (·.instruction)⟩
              if copy.closed then
                out := add out (j-1) (j+1) (.cloneTail conditional width copy)
                copyBytes := copyBytes+bytes
        if conditional then
          out := branchRegions a flow out b bi j (j-1) dest (.literal width)
          if let some di := img.blockIndex[dest]? then
            if (flow.failureRank[di]?.join).isSome then
              -- Try successively larger closed prefixes for a shared, branched handler.
              let start := img.index.getD dest 0
              for offset in [:min 16 (img.blocks.size-di)] do
                let some lastBlock := img.blocks[di+offset]? | break
                let stop := img.index.getD lastBlock.nextPC img.ops.size
                if stop-start > 128 then break
                if lastBlock.lines.back?.any (·.instruction == op 0xfd) then
                  let copy : TailCopy := ⟨dest,img.ops.extract start stop⟩
                  if Failure.closed dest copy.code && copyBytes+(lastBlock.nextPC-dest) ≤ 2048 then
                    out := add out (j-1) (j+1) (.sharedFailure width copy)
                    copyBytes := copyBytes+(lastBlock.nextPC-dest)
                    break
        continue
    out := add out j (j+1) (.indirect conditional (a.dispatch last.pc))
    if let [dest] := hints then
      if let some (start,code) := producer img (img.index.getD b.pc j) j dest then
        out := add out start (j+1) (.computed conditional code dest)
        if conditional then out := branchRegions a flow out b bi j start dest (.computed code)
      else if conditional then out := branchRegions a flow out b bi j j dest .stack
  for (first,stop,group) in flow.multiEntry do
    let members := img.blocks.extract first stop
    let cs := members.map fun b =>
      let hints := (b.lines.back?.map fun l => a.dispatch l.pc).getD {}
      (⟨b.pc,b.lines.map (·.instruction),hints⟩ : StateCase)
    if let some a := members[0]? then
      if let some b := members.back? then
        let shape := if strategy == .split then
          let members := group.toList.filterMap fun i => img.blocks[i]?.map (·.pc)
          (ringOrder cs members).map (Shape.splitCycle cs) |>.getD (.machine cs)
          else .machine cs
        out := add out (img.index.getD a.pc 0) (img.index.getD b.nextPC img.ops.size) shape
  return wordTables img out

/-- Keep sequence concatenation logarithmic in depth even for large runtimes. -/
private def carry (r : Region) (level : Nat) : List (Nat × Region) → List (Nat × Region)
  | [] => [(level,r)]
  | (k,previous) :: rest => if k == level then carry (.seq previous r) (level+1) rest
    else (level,r) :: (k,previous) :: rest

private def sequence (forest : List (Nat × Region)) : Region :=
  match forest.reverse with
  | [] => .ops #[]
  | (_,head) :: rest => rest.foldl (fun r (_,next) => .seq r next) head

private def span (img : Image) (ps : Plans) (lo hi : Nat) : Nat → StateM Nat Region
  | 0 => pure (.ops (img.ops.extract lo hi))
  | depth+1 => do
    let mut forest := []
    let mut from_ := lo
    let mut i := lo
    for _ in [lo:hi] do
      if i ≥ hi || (← get) == 0 then break
      modify (·-1)
      let subtree (first last : Nat) := span img ps first last depth
      let mut accepted := none
      for plan in ps[i]?.getD [] do
        if plan.stop ≤ i || hi < plan.stop then continue
        -- Failed proposals also pay. Sibling regions share the same account.
        let work := 1+plan.stop-i
        if (← get) < work then continue
        modify (·-work)
        let region ← match plan.shape with
          | .sharedFailure w c => pure (Region.sharedGuard w c)
          | .failPath k begin_ => do pure (.failPath k (← subtree begin_ plan.stop))
          | .wordTable d cs => pure (.switchWord d cs)
          | .splitCycle cs order => pure (.splitCycle cs order)
          | .machine cs => pure (.dispatcher cs)
          | .cloneTail cond w copy => pure (.cloneJump cond w copy)
          | .computed cond code target => pure (.computedJump cond code target)
          | .direct cond w target => pure (.jump cond w target)
          | .indirect cond targets => pure (.indirect cond targets)
          | .guard_ k body => pure (.require_ k (img.ops.extract body (plan.stop-1)))
          | .single k body => do pure (.single k (← subtree body plan.stop))
          | .diamond k body skip yes w => do pure (.diamond k w (← subtree body skip) (← subtree yes plan.stop))
          | .preLoop testEnd begin_ back k w => do
            pure (.preLoop (img.ops.extract (i+1) testEnd) k w (← subtree begin_ back))
          | .postLoop branch k => do pure (.postLoop k (← subtree (i+1) branch))
        if let some enc := region.encode img.offsets[i]! then
          if enc.ops == img.ops.extract i plan.stop && enc.targets.all img.labels.contains &&
              enc.copies.all (TailCopy.agrees img.ops img.index) then
            accepted := some (region,plan.stop)
            break
      let some (r,stop) := accepted | i := i+1; continue
      if from_ < i then forest := carry (.ops (img.ops.extract from_ i)) 0 forest
      forest := carry r 0 forest
      i := stop
      from_ := i
    if from_ < hi then forest := carry (.ops (img.ops.extract from_ hi)) 0 forest
    return sequence forest

def recoverWithBudget (a : Analysis) (strategy : Strategy) (budget : Nat) : Region :=
  let ps := plans a (shapeFacts a) strategy
  let tree := (span a.image ps 0 a.image.ops.size 96).run' budget
  if a.payloads.isEmpty then tree else .payloadCases (a.payloads.toList.mergeSort (fun a b => a.1 ≤ b.1)) tree

def recover (a : Analysis) (strategy : Strategy := .dispatcher) : Region :=
  recoverWithBudget a strategy (96*a.image.ops.size+1024)

end Decompiler.Structure
