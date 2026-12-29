import Decompiler.High.Flow.BranchSeries

/-!
A second view of a saturated context graph for large, finite call families.

The physical graph is keyed by (PC, height). At its labels retain *separate*
vectors of saved return addresses. A shared body may be tried for different
vectors, but no component-wise product of the vectors is used to discharge
a transfer. All target, stack and shared-expression checks are left to the
region builder. Computed labels not explained by stack wiring may prevent
this optional plan from being proposed.
-/
namespace Decompiler.High.Flow.ReturnPlan
open EvmSemantics EVM

abbrev Key := Nat × Nat

structure Plan where
  shapes : List Route := []
  calls : Std.HashMap Key (List Nat) := {}
  edges : Std.HashMap Nat (Nat × List Nat) := {}
  height : Nat := 0
  uniform : Bool := false

-- Zero denotes an ordinary operand. A label is represented by its PC plus one.
private inductive Source where
  | input (index : Nat)
  | value (encoded : Nat)
  | lowMask
  deriving Inhabited

private def Source.read (stack : List Nat) : Source → Nat
  | .input i => stack[i]?.getD 0
  | .value n => n
  | .lowMask => 0

private inductive End where
  | halt (short : Bool)
  | flow (next : Nat)
  | resume (next : Nat)
  | jump (site : Nat) (dest : Source) (masked : Bool)
  | branch (dest : Source) (next : Nat)
  deriving Inhabited

private structure Summary where
  consumed : Nat
  output : List Source
  last : End
  /-- Guarded targets omitted from the continuing path, with the net
      stack change from block entry to the attempted transfer. -/
  exits : List (Nat × Int)
  deriving Inhabited

/-- Consume only as much caller stack as this block reads. Each DUP and
    SWAP refers to its original operand, not a position in the next block.
    A computation outside this tiny domain simply loses its label hint. -/
private def scan (src : ByteArray) (targets : IR.Targets) (start : Nat) : Option Summary := do
  let mut pc := start
  let mut stack : List Source := []
  let mut consumed := 0
  for i in [:512] do
    if pc ≥ src.size then return ⟨consumed,stack,.halt false,[]⟩
    if pc != start && src[pc]? == some 0x5b then return ⟨consumed,stack,.flow pc,[]⟩
    let some (op,imm) := Fetch.decode src pc | return ⟨consumed,stack,.halt false,[]⟩
    let size := stack.length
    let extra := op.popArity-size
    if extra > 0 then
      stack := stack ++ (List.range' consumed extra).map Source.input
      consumed := consumed+extra
    let rest := stack.drop op.popArity
    match op with
    | .Push p =>
      let word := if p.width.val == 0 then 0 else (imm.map Prod.fst).getD 0
      let label := if targets.accepts word.toNat then word.toNat+1 else 0
      stack := (if word.toNat == 0xffffffff && label == 0 then .lowMask else .value label)::stack
    | .CompBit .AND =>
      -- A checked block can return through the low 32 bits of a
      -- label. Only nominate the immediate AND/JUMP pair. The actual
      -- AND still needs a bound on all incoming words in the builder.
      if src.size ≤ 2^32 && src[pc+1]? == some 0x56 then
        match stack with
        | .lowMask::v::_ | v::.lowMask::_ => return ⟨consumed,rest,.jump (pc+1) v true,[]⟩
        | _ => pure ()
      stack := .value 0::rest
    | .Dup k =>
      let x ← stack[k.idx.val]?
      stack := x::stack
    | .Swap k => stack ← stack.exchange 0 (k.idx.val+1)
    | .StackMemFlow .JUMP => return ⟨consumed,rest,.jump pc (← stack.head?) false,[]⟩
    | .StackMemFlow .JUMPI => return ⟨consumed,rest,.branch (← stack.head?) (pc+1),[]⟩
    | .STOP | .REVERT | .INVALID => return ⟨consumed,rest,.halt (i ≤ 3),[]⟩
    | .RETURN | .SELFDESTRUCT => return ⟨consumed,rest,.halt false,[]⟩
    | _ => stack := List.replicate op.pushArity (.value 0) ++ rest
    pc := pc+1+pushWidth (src[pc]?.getD 0)
  -- A scan boundary is not a jump target. Resume the fallthrough in
  -- a fresh worklist item, with the output of this chunk as its input.
  return ⟨consumed,stack,.resume pc,[]⟩

private def feed (stack : List Nat) (block : Summary) : List Nat :=
  block.output.map (Source.read stack) ++ stack.drop block.consumed

/-- Substitute the values at a block exit for the next block's inputs.
    Deeper references name the surviving suffix of the original stack. -/
private def Summary.substitute (left : Summary) : Source → Source
  | .input i => left.output[i]?.getD (.input (left.consumed + (i-left.output.length)))
  | other => other

private def Summary.followedBy (left right : Summary) : Summary :=
  let last := match right.last with
    | .jump site target mask => End.jump site (left.substitute target) mask
    | .branch target next => End.branch (left.substitute target) next
    | other => other
  ⟨left.consumed + (right.consumed-left.output.length),
    right.output.map left.substitute ++ left.output.drop right.consumed,last,
    left.exits ++ right.exits.map fun (pc,n) => (pc,n+left.output.length-left.consumed)⟩

/-- Composing summaries preserves stack wiring for every vector. Routing
    the EVM itself still requires the checked instruction and transfer rules. -/
private theorem read_substitute (stack : List Nat) (left : Summary) (src : Source) :
    (left.substitute src).read stack = src.read (feed stack left) := by
  cases src with
  | value | lowMask => rfl
  | input i =>
    simp only [Summary.substitute]
    by_cases inside : i < left.output.length
    · rw [List.getElem?_eq_getElem inside]
      change _ = ((left.output.map (Source.read stack) ++ stack.drop left.consumed)[i]?).getD 0
      rw [List.getElem?_append_left (by simpa using inside),List.getElem?_map,List.getElem?_eq_getElem inside]
      rfl
    · rw [List.getElem?_eq_none (by omega)]
      change _ = ((left.output.map (Source.read stack) ++ stack.drop left.consumed)[i]?).getD 0
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt inside),List.length_map,List.getElem?_drop]
      rfl

private theorem feed_followedBy (stack : List Nat) (left right : Summary) :
    feed stack (left.followedBy right) = feed (feed stack left) right := by
  have eq : Source.read stack ∘ left.substitute = Source.read (feed stack left) := by
    funext src
    exact read_substitute stack left src
  simp only [Summary.followedBy,feed,List.map_append,List.map_map,List.append_assoc]
  rw [eq, List.drop_append, List.length_map, List.drop_drop, List.map_drop]
  rfl

/-- One arm may end locally or through a short chain of jumps. This is
    only a hint for grouping callers. The builder checks both arms,
    including the gas checkpoints of an actual exceptional halt. -/
private def terminalPath (raw : Nat → Option Summary) (p : Nat) : Nat → Bool
  | 0 => false
  | n+1 => match (raw p).map Summary.last with
    | some (.halt _) => true
    | some (.flow dest) | some (.jump _ (.value (dest+1)) _) => terminalPath raw dest n
    | some (.branch (.value (dest+1)) fall) => terminalPath raw dest n && terminalPath raw fall n
    | _ => false

/-- A single fallthrough block may jump back to its test without
    changing the height. Only the region builder can discharge the
    latch and establish that the proposed suffix is preserved. -/
private def loopExit (raw : Nat → Option Summary) (pc : Nat) (b : Summary) :
    Option (Nat × Nat) := do
  let .branch (.value (dest+1)) fall := b.last | none
  let body ← raw fall
  let .jump _ (.value (back+1)) _ := body.last | none
  guard (back == pc && b.output.length == b.consumed && body.output.length == body.consumed)
  return (dest,max b.consumed body.consumed)

/-- Keep the continuing arm in the summary. An explicit jump to a
    shared failure or other terminal can still have its own menu entry. -/
private def continuing (raw : Nat → Option Summary) (loops : Bool) (pc : Nat) : Option Summary := do
  let b ← raw pc
  let .branch (.value (dest+1)) fall := b.last | return b
  if loops && (loopExit raw pc b).isSome then return {b with last := .flow dest}
  if terminalPath raw fall 4 then return {b with last := .flow dest}
  if terminalPath raw dest 4 then
    return {b with last := .flow fall, exits := [(dest,Int.ofNat b.output.length-b.consumed)]}
  return b

/-- Summarize a bounded chain only when the final transfer reads an
    input. A cyclic or unresolved chain simply has no summary. -/
private def helper (next : Nat → Option Summary) (pc : Nat) : Option Summary := do
  let mut out ← next pc
  for _ in [:32] do
    match out.last with
    | .jump _ (.input _) _ => return out
    | .flow dest | .jump _ (.value (dest+1)) _ =>
      let b ← next dest
      out := out.followedBy b
    | _ => return ← none
  none

private def helpers (src : ByteArray) (targets : IR.Targets) (loops : Bool) : Std.HashMap Nat Summary := Id.run do
  let step := continuing (scan src targets) loops
  let mut entries := ({} : Std.HashMap Nat Summary)
  for pc in targets.pcs do
    if let some b := step pc then entries := entries.insert pc b
  let mut calls := ({} : Std.HashMap Nat Summary)
  for pc in targets.pcs do
    if let some b := helper (fun p => entries[p]? <|> step p) pc then calls := calls.insert pc b
  return calls

/-- Contract only calls whose immediate caller supplied the return
    label. Saved addresses belonging to deeper callers remain separate.
    This changes the suggested cuts, never the checked code path. -/
private def contracted (calls : Std.HashMap Nat Summary) (src : ByteArray) (targets : IR.Targets)
    (loops : Bool) (pc : Nat) : Option Summary := do
  let mut out ← continuing (scan src targets) loops pc
  for _ in [:32] do
    let .jump _ (.value (dest+1)) _ := out.last | break
    let some b := calls[dest]? | break
    let .jump _ (.input i) _ := b.last | break
    let some (.value (_+1)) := out.output[i]? | break
    out := out.followedBy b
  return out

private structure Vertex where
  inputs : List (List Nat) := []
  incoming : Option Key := none
  join : Bool := false
  visits : Nat := 0
  successors : List Key := []
  exits : List Key := []
  jump : Option Nat := none
  deriving Inhabited

private structure Graph where
  nodes : Std.HashMap Key Vertex
  labels : List Key
  blocks : Std.HashMap Nat Summary
  resumed : Bool

private structure Request where
  pc : Nat
  stack : List Nat
  parent : Option Key

/-- A closed terminal block, or a static transfer directly to one, can
    be proposed with a completely generic parameter vector. An attempt
    that actually needs a label must still fail the ordinary checks. -/
private def terminal (blocks : Std.HashMap Nat Summary) (block : Summary) : Bool :=
  match block.last with
  | .halt _ => true
  | .jump _ (.value (n+1)) _ => match blocks[n]? with
    | some ⟨_,_,.halt _,_⟩ => true
    | _ => false
  | _ => false

/-- Only an actual vector count beyond the extended limit requests a
    retry. Unresolved transfers and growing stacks carry no such signal. -/
abbrev Saturation (src : ByteArray) := {n : Nat // 2 * Context.graphLimit src < n}

/-- The top of a return vector is the stack *after* the branch has
    consumed the address and condition. A saved caller of either
    normalization can suggest a narrower successor list on re-entry.
    The guard and both arms still belong to the checked walk. -/
private def pendingCall? (src : ByteArray) (ratios : Context.Divisions) (jump : Nat) :
    Option (Nat × Nat × Bool) :=
  match ratios.branches[jump]? with
  | some r => some (if r.taken then 1 else 2,r.label,r.taken)
  | none => (Context.negatedReturn? src jump).map fun v => (2,v.toNat,false)

private def reentry (hint : Option (Nat × Nat × Bool)) (next : List Nat) (n fall : Nat) :
    List Nat :=
  match hint with
  | some (i,addr,taken) =>
    if next[i]? == some (addr+1) then [if taken then fall else n] else [n,fall]
  | none => [n,fall]

/-- Every omitted edge in this proposal requires an actual nonzero
    label in the indicated return slot. Ordinary operands are encoded
    as zero, even for an image with a label at address zero. -/
private theorem reentry_witness {hint next n fall} (shrink : reentry hint next n fall ≠ [n,fall]) :
    ∃ i addr taken, hint = some (i,addr,taken) ∧ next[i]? = some (addr+1) ∧
      reentry hint next n fall = [if taken then fall else n] := by
  cases hint with
  | none => exact (shrink rfl).elim
  | some h =>
    obtain ⟨i,a,t⟩ := h
    simp only [reentry] at shrink ⊢
    split at shrink
    · rename_i found
      exact ⟨i,a,t,rfl,eq_of_beq found,ite_eq_left found⟩
    · contradiction

/-- The context limit counts distinct vectors entering a JUMPDEST. A
    separate counter charges all requests, including duplicates and
    fallthrough blocks. Exhaustion rejects the entire proposal. -/
private def graph (src : ByteArray) (targets : IR.Targets) (expanded : Bool)
    (series : Option BranchSeries.Hint) (contract : Bool) (loops := false)
    (ratios : Context.Divisions := {}) : Option (Except (Saturation src) Graph) := do
  let calls := if contract then helpers src targets loops else {}
  let lookup := if contract then contracted calls src targets loops else scan src targets
  let maxHeight := if expanded then 128 else 96
  let vectors := (if expanded then 2 else 1) * Context.graphLimit src
  let mut blocks : Std.HashMap Nat Summary := {}
  let mut nodes : Std.HashMap Key Vertex := {}
  let mut seen : Std.HashSet (Nat × List Nat) := {}
  let mut labels := []
  let mut resumed := false
  -- Traverse nested calls first. Unknown targets or excessive growth
  -- can reject this optional plan before a large sibling frontier is
  -- materialized. All pending edges must be processed on success.
  let mut pending : List Request := [⟨0,[],none⟩]
  for _ in [:131072] do
    let req::more := pending | break
    pending := more
    let start := req.pc
    let height := req.stack.length
    guard (height ≤ maxHeight)
    let key := (start,height)
    let label := targets.accepts start
    let block ← match blocks[start]? with
      | some block => pure block
      | none => do
        let block ← lookup start
        blocks := blocks.insert start block
        if let .jump _ (.value (n+1)) _ := block.last then
          if !blocks.contains n then blocks := blocks.insert n (← lookup n)
        pure block
    let init := !nodes.contains key
    let mut v := nodes.getD key {}
    v := {v with
      incoming := v.incoming <|> req.parent
      join := v.join || (v.incoming.isSome && v.incoming != req.parent)
      visits := v.visits+1}
    if label then
      if init then labels := key::labels
      let words := if terminal blocks block then List.replicate height 0 else req.stack
      let (dup,newSeen) := seen.containsThenInsert (start,words)
      seen := newSeen
      if dup then
        nodes := nodes.insert key v
        continue
      if vectors < seen.size then
        if over : 2 * Context.graphLimit src < seen.size then return .error ⟨seen.size,over⟩
        return ← none
      v := {v with inputs := words::v.inputs}
    guard (block.consumed ≤ height)
    if init then
      for (pc,net) in block.exits do
        let n := (Int.ofNat height+net).toNat
        if !v.exits.contains (pc,n) then
          v := {v with exits := (pc,n)::v.exits}
          pending := ⟨pc,List.replicate n 0,some key⟩::pending
    let next := feed req.stack block
    let mut dests := []
    match block.last with
    | .halt _ => pure ()
    | .flow n => dests := [n]
    | .resume n =>
      guard (expanded && start < n)
      resumed := true
      dests := [n]
    | .jump site target _ =>
      let n+1 := target.read req.stack | none
      v := {v with jump := some site}
      dests := [n]
    | .branch target fall =>
      let n+1 := target.read req.stack | none
      dests := match series with
        | some hint => BranchSeries.successors hint src next n fall
        | none => if ratios.tests.isEmpty then [n,fall]
          else reentry (pendingCall? src ratios (fall-1)) next n fall
    for n in dests do
      let dest := (n,next.length)
      if !v.successors.contains dest then
        guard (v.successors.length < 128)
        v := {v with successors := dest::v.successors}
      pending := ⟨n,next,some key⟩::pending
    nodes := nodes.insert key v
  guard pending.isEmpty
  return .ok ⟨nodes,labels.reverse,blocks,resumed⟩

/-- Select all successors of a shared return. Its label tests use the
    original source addresses. The chosen arm still pays the jump fee. -/
private def cuts (g : Graph) (capacity : Nat) (contract : Bool) : Option (Std.HashSet Key × Std.HashMap Key (List Nat)) := do
  let mut stops : Std.HashSet Key := {}
  let mut calls : Std.HashMap Key (List Nat) := {}
  for (_,v) in g.nodes do
    let some site := v.jump | continue
    let first::_::_ := v.successors | continue
    let targets := (v.successors.map Prod.fst).mergeSort
    calls := calls.insert (site,first.2) targets
    for k in v.successors do stops := stops.insert k
  for k in g.labels do
    let v ← g.nodes[k]?
    -- A short stop or revert can be cheaper and clearer inline than
    -- returning a padded tuple just to dispatch to a terminal block.
    let block ← g.blocks[k.1]?
    let small := match block.last with | .halt short => short | _ => false
    -- A frequently reached shared stub can have one abstract vector
    -- even when it occurs in many different suspended callers.
    if (v.join && (!small || (contract && v.visits ≥ 4))) ||
        (v.visits ≥ 16 && v.inputs.length == 1 && !v.successors.isEmpty) then
      stops := stops.insert k
  guard (!stops.isEmpty && stops.size ≤ capacity && !calls.isEmpty)
  return (stops,calls)

/-- Track the source register of each unchanged word through local
    stack wiring. A DUP reads its source without overwriting it, and
    a pair of SWAPs may restore several caller registers. No proposal
    survives unless every returning arm rechecks the exact saved names. -/
private def forwarded (inputs : List Nat) (block : Summary) : List Nat :=
  block.output.map (fun item => match item with
    | .input n => inputs[n]?.getD 0
    | .value _ | .lowMask => 0) ++ inputs.drop block.consumed

/-- Positive origin identifiers refer to inputs of the enclosing
    region. Zero marks an untracked value, including a newly pushed
    return address. -/
private def follows (input : Nat → Nat) (ids words : List Nat) : Prop :=
  ∀ i j : Nat, ids[i]? = some (j+1) → words[i]? = some (input j)

/-- Carrying a local name across a chunk also carries its actual label
    in the proposal. This includes untouched arguments below the portion
    read by the chunk. The final builder rechecks the real machine words. -/
private theorem forwarded_feed {input : Nat → Nat} {ids words : List Nat}
    (known : follows input ids words) (block : Summary) :
    follows input (forwarded ids block) (feed words block) := by
  intro i j hit
  unfold forwarded at hit
  unfold feed
  by_cases inside : i < block.output.length
  · rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map] at hit
    rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map]
    cases pos : block.output[i]? with
    | none => simp [pos] at hit
    | some item =>
      rw [pos] at hit
      cases item with
      | input n =>
        have found : ids[n]? = some (j+1) := by
          cases atName : ids[n]? <;> simp [atName] at hit ⊢
          exact hit
        simp [Source.read,known n j found]
      | value | lowMask => simp at hit
  · have outside := Nat.le_of_not_lt inside
    rw [List.getElem?_append_right (by simpa using outside),List.length_map,List.getElem?_drop] at hit
    rw [List.getElem?_append_right (by simpa using outside),List.length_map,List.getElem?_drop]
    exact known _ j hit

private def common (xs : List Nat) (limit : Nat) : Nat := Id.run do
  let mut kept := 0
  for x in xs.reverse do
    if kept == limit || x != kept+1 then break
    kept := kept+1
  return kept

private def window (g : Graph) (stops : Std.HashSet Key) (start : Key) :
    Option (Nat × List Key × Nat) := do
  let mut keep := start.2
  let mut exits := []
  let mut sent := 0
  let mut pending := [(start,(List.range' 1 start.2).reverse)]
  let mut seen : Std.HashSet Key := {}
  for _ in [:1024] do
    let (k,inputs)::rest := pending | break
    pending := rest
    if seen.contains k then continue
    seen := seen.insert k
    let node ← g.nodes[k]?
    let block ← g.blocks[k.1]?
    let outputs := forwarded inputs block
    for dest in node.exits do
      if stops.contains dest then
        keep := min keep (min dest.2 (k.2-block.consumed))
        if !exits.contains dest then exits := dest::exits
    for dest in node.successors do
      if stops.contains dest then
        keep := common outputs keep
        for reg in outputs do sent := sent ||| (1 <<< reg)
        if !exits.contains dest then exits := dest::exits
      else pending := (dest,outputs)::pending
  guard pending.isEmpty
  return (keep,exits,sent)

private def field (n : Nat) : Parameter :=
  if n == 0 then .any else .choices [n-1]

/-- Combine contexts differing at just one unforwarded label. Position
    zero in the origin map means a fresh computation. Positions 1 and
    up count from the bottom, in the same order as the register bank.
    No other word can differ within a bucket. Every resulting set still
    has to pass both the incoming and outgoing interface checks. -/
private def layouts (inputs : List (List Nat)) (sent : Nat) : List (List Parameter) := Id.run do
  if let [one] := inputs then return [one.map field]
  let mut groups : Std.HashMap (List Nat) (List Parameter) := {}
  for words in inputs do
    let mut key := []
    let mut chosen := false
    for value in words.reverse, i in [1:words.length+1] do
      if !chosen && value != 0 && !sent.testBit i then
        -- Odd denotes the only varying position, even denotes a fixed value.
        key := 1::key
        chosen := true
      else key := (2*value)::key
    if let some old := groups[key]? then
      let add := fun (p : Parameter) (n : Nat) => match p with
        | .choices ns => if ns.contains (n-1) then p else .choices ((n-1)::ns)
        | _ => p
      groups := groups.insert key (List.zipWith add old words)
    else groups := groups.insert key (words.map field)
  return groups.toList.map Prod.snd

/-- Merge along a single column at a time, including columns sent
    to another region. Rows can share a class only with identical
    label sets at every other position. Ordinary operands do not join
    the label sets. Each resulting interface still needs a witness for
    every transfer, including the transfers of unchanged registers. -/
private def combine (inputs : List (List Nat)) : List (List Parameter) := Id.run do
  let first::more := inputs | return []
  if more.isEmpty then return [first.map field]
  let mut rows := inputs.map fun ns => ns.map fun n => if n == 0 then [] else [n-1]
  for back in [:first.length] do
    if rows.length < 2 then break
    let i := first.length-1-back
    let v := first[i]?.getD 0
    if more.all (fun r => r[i]?.getD 0 == v) then continue
    let mut grouped : Std.HashMap (List (List Nat)) (List Nat) := {}
    let mut same := []
    for row in rows do
      let values := row[i]?.getD []
      if values.isEmpty then same := row::same
      else grouped := grouped.alter (row.set i []) (fun old => some (values ++ old.getD []))
    for (key,values) in grouped do same := key.set i values.mergeSort :: same
    rows := same
  return rows.map fun row => row.map fun ns => if ns.isEmpty then .any else .choices ns

/-- Only after ordinary plans fail, allow more physical entries within
    the normal region builder's instruction and work limits. Small menus
    can afford separate witnesses for forwarded labels. In a large menu,
    try to compress such witnesses along one common column at a time. -/
private def plan? (g : Graph) (expanded : Bool) (series : Option BranchSeries.Hint)
    (contract := false) (inlineAt : Std.HashSet Nat := {}) : Option (Plan × Context.Plans) := do
  let (original,calls) ← cuts g (if expanded then 6144 else 4096) contract
  let mut stops := if inlineAt.isEmpty then original else original.filter fun k => !inlineAt.contains k.1
  if let some hint := series then
    stops := stops.filter fun k => !hint.keepInline.contains k.1
    for k in g.labels do
      if k.1 == hint.start then stops := stops.insert k
    guard (stops.size ≤ 6144)
  let masked := g.blocks.any (fun _ b => b.last matches .jump _ _ true)
  -- Replaying a long common body once per incoming vector duplicates
  -- the checked work. Merge one column at a time only for the new plans.
  let merge := contract || g.resumed || series.isSome || (if expanded then stops.size > 4096 else masked)
  -- Dense tags follow traversal order. The route and every actual jump test
  -- retain the absolute source address.
  let mut ids : Std.HashMap Key Nat := {}
  for k in g.labels do
    if stops.contains k then ids := ids.insert k ids.size
  guard (ids.size == stops.size)
  let mut shapes := []
  let mut height := 0
  let mut edges := {}
  for k in g.labels do
    let some id := ids[k]? | continue
    let v ← g.nodes[k]?
    let (keep,dests,sent) ← window g stops k
    height := max height k.2
    edges := edges.insert id (keep,← dests.mapM (fun dest => ids[dest]?))
    let alternatives := if merge then combine v.inputs else layouts v.inputs sent
    for fixed in alternatives do
      shapes := ⟨.ofNat k.1,.ofNat id,fixed,0,[]⟩::shapes
  let localPlans := match series with
    | none => {}
    | some hint => BranchSeries.localPlans hint.spans (fun pc h => g.nodes.contains (pc,h))
  return (⟨shapes,calls,edges,height,masked || expanded⟩,localPlans)

def propose (src : ByteArray) (targets : IR.Targets) (expanded := false) : Option Plan := do
  let .ok g ← graph src targets expanded none false | none
  return (← plan? g expanded none).1

/-- The extended attempt already observed the cardinality. Defer any
    new work until the original alternatives have also failed. -/
def extended (src : ByteArray) (targets : IR.Targets) : Option (Except (Saturation src) Plan) := do
  match ← graph src targets true none false with
  | .ok g => return .ok (← plan? g true none).1
  | .error count => return .error count

/-- Carrying the saturation signal never removes a previously available
    extended plan or fabricates one from a failed attempt. -/
theorem extended_eq (src : ByteArray) (targets : IR.Targets) :
    (extended src targets).bind Except.toOption = propose src targets true := by
  unfold extended propose
  cases graph src targets true none false with
  | none => rfl
  | some g =>
    cases g with
    | error => rfl
    | ok g =>
      simp only [bind, Option.bind]
      cases plan? g true none <;> rfl

def proposeHelpers (src : ByteArray) (targets : IR.Targets) (_ : Saturation src) : Option Plan := do
  let .ok g ← graph src targets true none true | none
  return (← plan? g true none true).1

/-- Keep short loops inside the same helper. The suggested exits let
    the builder check a sequence of loops without repeatedly visiting
    the continuation while trying to identify each backedge. -/
def proposeLoops (src : ByteArray) (targets : IR.Targets) (_ : Saturation src) :
    Option (Plan × Context.Plans) := do
  let raw := scan src targets
  let mut hints := []
  for pc in targets.pcs do
    let some b := raw pc | continue
    if let some (exit,n) := loopExit raw pc b then
      hints := (pc,exit,n)::hints
      guard (hints.length ≤ 32)
  guard (!hints.isEmpty)
  let .ok g ← graph src targets true none true true | none
  let (plan,_) ← plan? g true none true
  let mut exits : Context.Plans := {}
  for h in [:129] do
    let key := List.replicate h 0
    let slots := List.replicate h none
    for (pc,exit,n) in hints do
      if n ≤ h then exits := exits.insert (pc,key) (⟨exit,slots⟩,h-n)
  return (plan,exits)

def proposeSeries (src : ByteArray) (targets : IR.Targets) (hint : BranchSeries.Hint) :
    Option (Plan × Context.Plans) := do
  let .ok g ← graph src targets true (some hint) false | none
  plan? g true (some hint)

/-- A new menu entry may forget both the signed range and the identity
    of its operand. Leave the normalization and its short approach
    inline, even when a helper's return goes through another basic block.
    This bounded backward walk only suppresses proposed cuts. -/
def proposeReentry (src : ByteArray) (targets : IR.Targets) (ratios : Context.Divisions) :
    Option Plan := do
  guard (!ratios.tests.isEmpty)
  let .ok g ← graph src targets true none true false ratios | none
  let mut keep : Std.HashSet Nat := {}
  for (pc,b) in g.blocks do
    if let .branch _ fall := b.last then
      if (pendingCall? src ratios (fall-1)).isSome then keep := keep.insert pc
  guard (!keep.isEmpty)
  for _ in [:4] do
    let prior := keep
    for (k,v) in g.nodes do
      if v.successors.any (fun next => prior.contains next.1) then keep := keep.insert k.1
  return (← plan? g true none true keep).1

end Decompiler.High.Flow.ReturnPlan
