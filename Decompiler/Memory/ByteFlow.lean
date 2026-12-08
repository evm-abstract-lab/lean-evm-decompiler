import Decompiler.Memory.ByteState
import Decompiler.Memory.ByteLoops
import Decompiler.Graph.Flow

namespace Decompiler.MemoryBytes

open EvmSemantics SSA

/-- Every claim is keyed by a source instruction. Values refer to immutable
    snapshots defined at their actual producer, never a later re-evaluation. -/
structure FlowPlan where
  consumers : Std.HashMap Nat Value := {}
  loads : Std.HashMap Nat Value := {}
  captures : Std.HashMap Nat Value := {}
  writes : Std.HashSet Nat := {}
  loops : Std.HashMap Nat MemoryByteLoops.Summary := {}
  complete : Bool := true
  processed : Nat := 0
  deriving Inhabited

/-- One interface for every byte consumer. CALL inputs are inspected before
    its output writes and storage effects; CREATE reads initcode similarly. -/
def consumerIndex : UInt8 → Option Nat
  | 0x20 | 0xf3 | 0xfd | 0xa0 | 0xa1 | 0xa2 | 0xa3 | 0xa4 => some 0
  | 0xf1 | 0xf2 => some 3
  | 0xf4 | 0xfa => some 2
  | 0xf0 | 0xf5 => some 1
  | _ => none

def copyOpcode (op : UInt8) : Bool := [0x37,0x39,0x3e,0x3c,0x5e].contains op

private def exprNodes : Nat → Expr → Nat
  | 0,_ => 129
  | _+1,.ref _ | _+1,.lit _ | _+1,.sampledHash _ => 1
  | n+1,.unary _ a | n+1,.sampledUnary _ _ a => 1+exprNodes n a
  | n+1,.binary _ a b => 1+exprNodes n a+exprNodes n b
  | n+1,.ternary _ a b c => 1+exprNodes n a+exprNodes n b+exprNodes n c

private def boundedExpr (fallback : Expr) (e : Expr) : Expr :=
  if exprNodes 24 e ≤ 128 then e else fallback

structure PathGuard where
  site : Nat
  condition : Expr
  taken : Bool
  deriving DecidableEq, Repr

structure BranchEdge where
  site : Nat
  condition : Expr
  takenPC : Nat
  fallPC : Nat

structure FlowState where
  heap : Heap := {}
  stack : List Expr := []
  storage : List (Expr × Expr) := []
  guards : List PathGuard := []
  branch : Option BranchEdge := none
  deriving Inhabited

private def sampled (line : Line) : Expr := .ref (line.output.getD (.word line.pc))

private def scalarValue (captures : Std.HashMap Nat Value) : Nat → Value → Option Expr
  | 0,_ => none
  | _+1,.word e => some e
  | n+1,.saved pc size => do
      guard (size == numeral 32)
      scalarValue captures n (← captures[pc]?)
  | n+1,.slice value off size => do
      guard (off == numeral 0 && size == numeral 32)
      scalarValue captures n value
  | _,_ => none

private def sourceKind : UInt8 → Option Source
  | 0x37 => some .calldata
  | 0x39 => some .code
  | 0x3e => some .returndata
  | 0x3c => some .externalCode
  | _ => none

private def accept (value : Option Value) : Option Value :=
  value.filter fun v => v.nodes ≤ 128

private def step (source : ByteArray) (line : Line) (args : List Expr)
    (state : FlowState) (plan : FlowPlan) : FlowState × FlowPlan × Expr := Id.run do
  let op := line.instruction.opcode
  let get (k : Nat) := args[k]?.getD (.ref (.entry line.pc k))
  let a := get 0
  let b := get 1
  let c := get 2
  let mut s := state
  let mut p := plan
  let mut result := sampled line
  if let some idx := consumerIndex op then
    if let some value := accept (s.heap.resolve (get idx) (get (idx+1))) then
      p := {p with consumers := p.consumers.insert line.pc value}
  if op == 0x51 then
    if let some value := accept (s.heap.resolve a (numeral 32)) then
      p := {p with loads := p.loads.insert line.pc value}
      if let some e := scalarValue p.captures 8 value then result := e
  else if op == 0x52 || op == 0x53 then
    let size := numeral (if op == 0x52 then 32 else 1)
    let value := if op == 0x52 then Value.word b else .byte b
    p := {p with captures := p.captures.insert line.pc value, writes := p.writes.insert line.pc}
    s := {s with heap := s.heap.write a size (.saved line.pc size)}
  else if let some kind := sourceKind op then
    let offset := if op == 0x3c then c else b
    let size := if op == 0x3c then get 3 else c
    let dst := if op == 0x3c then b else a
    let value := Value.source kind line.pc offset size
    p := {p with captures := p.captures.insert line.pc value, writes := p.writes.insert line.pc}
    s := {s with heap := s.heap.write dst size (.saved line.pc size)}
  else if op == 0x5e then
    -- MCOPY reads the complete source snapshot before writing any byte.
    let copied := accept (s.heap.resolve b c)
    s := {s with heap := s.heap.erase a c}
    if let some value := copied then
      p := {p with captures := p.captures.insert line.pc value, writes := p.writes.insert line.pc}
      s := {s with heap := s.heap.write a c (.saved line.pc c)}
  else if op == 0x54 then
    if let some (_,v) := s.storage.find? (fun (key,_) => key == a) then result := v
    else s := {s with storage := ((a,result) :: s.storage).take 32}
  else if op == 0x55 then
    -- Distinct symbolic keys can alias. Only different literal keys survive.
    let kept := s.storage.filter fun (key,_) =>
      match constant key,constant a with
      | some x,some y => x != y
      | _,_ => false
    s := {s with storage := ((a,b) :: kept).take 32}
  else if let some idx := Graph.callOutputIndex? op then
    -- Output capacity is a may-write range, never a complete overwrite.
    s := {s with heap := s.heap.erase (get idx) (get (idx+1)), storage := if op == 0xfa then s.storage else []}
  else if op == 0xf0 || op == 0xf5 then
    s := {s with storage := []}
  else if op == 0x38 then
    result := numeral source.size
  else if 0x5f ≤ op && op ≤ 0x7f then
    result := numeral line.instruction.pushedValue
  else if let some value := scalar op args then
    result := boundedExpr result value
  return (s,p,result)

private def blockSuccessors (img : Graph.Image) (block : Graph.Block)
    (ranges : Option MemoryRangeFlow.Plan) : List Nat := Id.run do
  let some last := block.lines.back? | return []
  if let some r := ranges then
    return (r.edges[last.pc]?.getD []).filterMap fun pc => img.blockIndex[pc]?
  let op := last.instruction.opcode
  if op == 0x56 || op == 0x57 then
    let targets := match block.literal? with
      | some (_,pc) => if img.labels.contains pc then (img.blockIndex[pc]?).toList else []
      | none => img.sortedLabels.toList.filterMap fun pc => img.blockIndex[pc]?
    if op == 0x57 then
      -- The graph's labels are already unique. Only the added fallthrough can
      -- duplicate a target; a full quadratic duplicate-elimination pass would
      -- make unknown conditional jumps needlessly expensive.
      if let some fall := img.blockIndex[block.nextPC]? then
        return fall :: targets.filter (· != fall)
    return targets
  if boundaryAfter last.instruction then return []
  return (img.blockIndex[block.nextPC]?).toList

private def instantiate (header : Nat) (stack : List Expr) (e : Expr) : Expr :=
  e.substitute fun r => match r with
    | .entry pc depth => if pc == header then stack[depth]? else none
    | _ => none

/-- A successful loop summary needs both structural evidence and these value
    conditions. No integer reasoning is silently applied to wrapped EVM ADD.
    Unknown bounds or overlap simply leave the original loop in place. -/
private def summarize (summary : MemoryByteLoops.Summary) (state : FlowState)
    (plan : FlowPlan) : Option (FlowState × FlowPlan) := do
  let subst := instantiate summary.header state.stack
  guard (state.stack[summary.indexDepth]? == some (numeral 0))
  let len := subst summary.length
  if summary.indexStep == 32 then guard ((bounds len).hi+31 < UInt256.size)
  let count := subst summary.count
  let span := (scalar 2 [count,numeral 32]).getD (.binary 2 count (numeral 32))
  guard ((bounds count).hi*32 < UInt256.size)
  let dst := subst summary.destination
  let src := subst summary.source
  guard ((bounds dst).hi+(bounds span).hi ≤ UInt256.size)
  let value ← match summary.sourceKind with
    | .memory => do
      guard ((bounds src).hi+(bounds span).hi ≤ UInt256.size)
      guard (src == dst || disjoint src span dst span)
      accept (state.heap.resolve src span)
    | .storage => some (.storageWords summary.header src count)
  let state := {state with
    heap := state.heap.write dst span (.saved summary.header span)
    stack := summary.exitStack.map subst ++ state.stack.drop 32, branch := none}
  let index := Expr.ref (.entry summary.header summary.indexDepth)
  let byteIndex := if summary.indexStep == 1 then
    (scalar 2 [index,numeral 32]).getD (.binary 2 index (numeral 32)) else index
  let copiedWord := Value.slice (.saved summary.header span) byteIndex (numeral 32)
  let plan := {plan with
    captures := plan.captures.insert summary.header value
    loads := plan.loads.insert summary.readPC copiedWord
    loops := plan.loops.insert summary.header summary
    writes := plan.writes.insert summary.writePC}
  return (state,plan)

def retainCaptures (plan : FlowPlan) : FlowPlan := Id.run do
  let mut needed : Std.HashSet Nat := {}
  let loopOwners := Std.HashMap.ofList (plan.loops.toList.map fun (pc,s) => (s.readPC,pc))
  let externalLoads := plan.loads.toList.filter fun (pc,_) => !loopOwners.contains pc
  let mut todo := (plan.consumers.toList ++ externalLoads).flatMap fun (_,v) => v.savedSites
  for _ in [:plan.captures.size+1] do
    if todo.isEmpty then break
    let batch := todo
    todo := []
    for pc in batch do
      if needed.contains pc then continue
      needed := needed.insert pc
      if let some value := plan.captures[pc]? then todo := value.savedSites ++ todo
  let captures := Std.HashMap.ofList (plan.captures.toList.filter fun (pc,_) => needed.contains pc)
  let loops := Std.HashMap.ofList (plan.loops.toList.filter fun (pc,_) => needed.contains pc)
  let loads := Std.HashMap.ofList (plan.loads.toList.filter fun (pc,_) =>
    (loopOwners[pc]?).all needed.contains)
  return {plan with captures,loops,loads}

/-- Attach only an unambiguous conditional edge. A dynamic target or a
    jump to the fallthrough cannot manufacture complementary path evidence. -/
private def arriving (state : FlowState) (pc : Nat) : FlowState :=
  match state.branch with
  | none => state
  | some branch =>
      let taken := if pc == branch.takenPC then some true
        else if pc == branch.fallPC then some false else none
      match taken with
      | none => {state with guards := [],branch := none}
      | some bit =>
          let guards := if state.guards.length < 16 then
            state.guards ++ [⟨branch.site,branch.condition,bit⟩] else []
          {state with guards,branch := none}

/-- Joins require exhaustive complementary edges of one sampled branch, not
    merely two incoming values. The chosen Value is evaluated lazily, so its
    unexecuted arm need not define that arm's saved snapshot. -/
private def joinArms (pc : Nat) (a b : FlowState) : Option FlowState := do
  guard (a.guards.length == b.guards.length && !a.guards.isEmpty)
  let pairs := a.guards.zip b.guards
  let different := pairs.filter fun (x,y) => x != y
  let [(left,right)] := different | none
  guard (left.site == right.site && left.condition == right.condition && left.taken != right.taken)
  let common := a.guards.filter fun g => g.site != left.site
  guard (common == b.guards.filter fun g => g.site != right.site)
  let segments := a.heap.segments.filterMap fun x => do
    let y ← b.heap.segments.find? fun y => x.start == y.start && x.size == y.size
    let value := if x.value == y.value then x.value else if left.taken then
      Value.select left.condition x.value y.value else Value.select left.condition y.value x.value
    guard (value.nodes ≤ 128)
    return {x with value}
  let stack := (List.range (max a.stack.length b.stack.length)).map fun depth =>
    let fallback := Expr.ref (.entry pc depth)
    let x := a.stack[depth]?.getD fallback
    let y := b.stack[depth]?.getD fallback
    if x == y then x else fallback
  let storage := a.storage.filter fun x => b.storage.contains x
  return {heap := ⟨segments⟩,stack,storage,guards := common}

private def loopCount : Region → Nat
  | .payloadCases _ body | .single _ body | .postLoop _ body => loopCount body
  | .seq a b | .diamond _ _ a b => loopCount a + loopCount b
  | .preLoop _ _ _ body => 1 + loopCount body
  | _ => 0

/-- Analyze canonical physical SSA. Facts cross a control-flow edge only when
    its destination has a unique earlier predecessor, or a checked loop has
    discharged its sole back edge. Unrecognized joins and unsummarized cycles start with an
    unknown heap; this loses precision rather than identifying different
    dynamic occurrences of a producer. All byte consumers share Heap.resolve.

    The analysis is bounded and fail-closed. The byte-value algebra has its own
    semantics; this finite frontend is not advertised as an end-to-end proof
    of arbitrary printed pseudocode. -/
def analyze (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan := none) (budget : Nat := 1000000) : FlowPlan := Id.run do
  if lines.isEmpty then return {}
  if lines.size > budget then return {complete := false}
  if lines[0]?.any (·.pc != 0) then return {complete := false}
  let encoded : ByteArray := ⟨(lines.toList.flatMap (·.instruction.encode)).toArray⟩
  if encoded != source then return {complete := false}
  let some layout := tree.encode 0 | return {complete := false}
  if layout.ops != lines.map (·.instruction) then return {complete := false}
  let img := Graph.index source (lines.map (·.instruction)).toList
  if img.blocks.flatMap (·.lines) != lines then return {complete := false}
  if ranges.any (fun p => !(p.matchesBody (IR.Body.compile (IR.Code.compile source) p.fork))) then
    return {complete := false}
  let summaryCost := lines.size*(loopCount tree+1)
  if summaryCost > budget then return {complete := false}
  let mut spent := summaryCost
  if let some r := ranges then
    -- Loop discovery also reads every physical CFG edge, including edges
    -- inside blocks. Charge them before that traversal starts, stopping as
    -- soon as the budget is exhausted rather than counting an unbounded list
    -- after discovery. Empty rows count too because the table is byte-indexed.
    for destinations in r.edges do
      spent := spent+1
      if spent > budget then return {complete := false}
      for _ in destinations do
        spent := spent+1
        if spent > budget then return {complete := false}
  let mut parents := Array.replicate img.blocks.size ([] : List Nat)
  for block in img.blocks.toList.zipIdx do
    if ranges.isNone then
      -- Without a checked range plan, an unknown jump visits every legal
      -- label. Bound that allocation before constructing its successor list.
      let dynamicJump := block.1.lines.back?.any (fun line =>
        line.instruction.opcode == 0x56 || line.instruction.opcode == 0x57) &&
        block.1.literal?.isNone
      let maximum := if dynamicJump then img.sortedLabels.size+1 else 2
      if spent+maximum > budget then return {complete := false}
    let successors := blockSuccessors img block.1 ranges
    spent := spent+successors.length+1
    if spent > budget then return {complete := false}
    for dst in successors do
      -- Duplicate edges can only prevent a unique-predecessor optimization.
      -- Avoid a growing predecessor-list scan at every unknown jump edge.
      parents := parents.modify dst (block.2 :: ·)
  let summaries := MemoryByteLoops.analyze tree source lines ranges
  let byHeader := Std.HashMap.ofList (summaries.toList.map fun s => (s.header,s))
  let mut outgoing : Array (Option FlowState) := Array.replicate img.blocks.size none
  let mut summaryExits : Std.HashMap Nat FlowState := {}
  let mut skipped : Std.HashSet Nat := {}
  let mut plan : FlowPlan := {}
  for (block,id) in img.blocks.toList.zipIdx do
    if skipped.contains block.pc then continue
    spent := spent+block.lines.size+1
    if spent > budget then return {complete := false}
    let unknown := (List.range 96).map fun d => Expr.ref (.entry block.pc d)
    let mut s : FlowState := {stack := unknown}
    if let some merged := summaryExits[block.pc]? then s := merged
    else if let [pred] := parents[id]?.getD [] then
      if pred < id then
        if let some inherited := outgoing[pred]?.join then s := arriving inherited block.pc
    else if let some summary := byHeader[block.pc]? then
      let candidates := (parents[id]?.getD []).filter fun pred =>
        (img.blocks[pred]?.bind (·.lines.back?)).any (·.pc == summary.entryPC)
      if let [pred] := candidates then
        if pred < id then
          if let some inherited := outgoing[pred]?.join then
            if let some (after,nextPlan) := summarize summary inherited plan then
              plan := nextPlan
              summaryExits := summaryExits.insert summary.exitPC after
              spent := spent+img.blocks.size
              if spent > budget then return {complete := false}
              for interior in img.blocks do
                if summary.header ≤ interior.pc && interior.pc < summary.exitPC then
                  skipped := skipped.insert interior.pc
              continue
    if let [left,right] := parents[id]?.getD [] then
      if left < id && right < id && !(summaryExits.contains block.pc) then
        if let some a := outgoing[left]?.join then
          if let some b := outgoing[right]?.join then
            if let some joined := joinArms block.pc (arriving a block.pc) (arriving b block.pc) then s := joined
    let entries := s.stack
    let entryValues := entries.toArray
    let mut defs : Std.HashMap Ref Expr := {}
    let lookup := fun (defs : Std.HashMap Ref Expr) (r : Ref) =>
      match r with
      | .entry pc d => if pc == block.pc then entryValues[d]?.getD (.ref r) else .ref r
      | _ => defs.getD r (.ref r)
    for line in block.lines do
      let args := line.inputs.map (lookup defs)
      let (next,nextPlan,value) := step source line args s plan
      s := next
      plan := {nextPlan with processed := nextPlan.processed+1}
      if let some output := line.output then defs := defs.insert output value
      if line.instruction.opcode == 0x57 then
        if let some destination := args[0]?.bind constant then
          if destination != line.pc+line.instruction.size then
            s := {s with branch := some ⟨line.pc,args[1]?.getD (numeral 0),destination,line.pc+line.instruction.size⟩}
    -- Stack.peek repeatedly walks the same prefix. Read the explicit words
    -- once, then append the surviving entry suffix. Missing tracked entries
    -- retain their original block and depth, including skipped > 96; they are
    -- not rebased to zero or confused with newly produced stack words.
    let exit := block.exitStack
    let words := (exit.words.take 96).map (lookup defs)
    let remaining := 96-words.length
    let inherited := if exit.block == block.pc then
      (entries.drop exit.skipped).take remaining else []
    let missing := (List.range (remaining-inherited.length)).map fun d =>
      Expr.ref (.entry exit.block (exit.skipped+inherited.length+d))
    s := {s with stack := words ++ inherited ++ missing}
    outgoing := outgoing.set! id (some s)
  return retainCaptures plan

end Decompiler.MemoryBytes
