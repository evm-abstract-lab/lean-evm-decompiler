import Decompiler.Graph.Flow
import Decompiler.High.Flow.Arithmetic

namespace Decompiler.High.Flow.Context
open EvmSemantics EVM

/-- Assumed bytecode targets and incoming stack layouts propose syntax only.
    Every accepted edge and value is checked again by the region producer. -/
abbrev Key := Nat × List Nat
abbrev Words := List (Option UInt256)

structure Cursor where
  pc : Nat
  stack : Words
  deriving Inhabited

def words (slots : List Arg) : Words :=
  slots.map fun a => match a with | .literal v => some v | .local _ | .signed .. => none

def operands (stack : Words) : List Arg :=
  stack.map (fun a => a.elim (.local 0) Arg.literal)

def key (targets : IR.Targets) (c : Cursor) : Key :=
  (c.pc,c.stack.map (fun v => (v.filter (fun w => targets.accepts w.toNat)).elim 0 (fun w => w.toNat+1)))

/-- Evaluate one instruction in the analysis domain. PUSH, DUP, SWAP and
    arithmetic propagate constants. All world-dependent results are unknown. -/
def next (src : ByteArray) (targets : IR.Targets) (c : Cursor) (op : Operation)
    (imm : DecompilerBase.Formal.Imm) : List Cursor := Id.run do
  let stk := c.stack
  if op.popArity > stk.length then return []
  let pc := c.pc+1+pushWidth (src[c.pc]?.getD 0)
  let remaining := stk.drop op.popArity
  match op with
  | .Push p =>
    let value := if p.width.val = 0 then some 0 else imm.map Prod.fst
    return [⟨pc,value::stk⟩]
  | .Dup k =>
    let some value := stk[k.idx.val]? | return []
    return [⟨pc,value::stk⟩]
  | .Swap k =>
    let some swapped := stk.exchange 0 (k.idx.val+1) | return []
    return [⟨pc,swapped⟩]
  | .StackMemFlow .JUMP | .StackMemFlow .JUMPI =>
    let cond := if op == .JUMP then some (1 : UInt256) else (stk[1]?).join
    let mut edges := []
    if cond != some 0 then
      if let some dst := stk.head?.join then
        if targets.accepts dst.toNat then edges := [⟨dst.toNat,remaining⟩]
    if op == .JUMPI && (cond.isNone || cond == some 0) then
      edges := ⟨pc,remaining⟩::edges
    return edges
  | .STOP | .RETURN | .REVERT | .INVALID | .SELFDESTRUCT => return []
  | _ =>
    let result := if op == .PC then some (UInt256.ofNat c.pc)
      else if op == .CODESIZE then some (UInt256.ofNat src.size)
      else do
        let algebra ← operator? op
        let values ← (stk.take op.popArity).mapM id
        return algebra.value values
    return [⟨pc,if op.pushArity == 0 then remaining else result::remaining⟩]

private structure Edges where
  next : List Cursor
  branch : Option Key := none
  failure : Bool := false
  deriving Inhabited

/-- A flag is consumed by a second conditional at this label. The other
    incoming edge installs the decoded success flag just before the label. -/
def retests (src : ByteArray) (dest : Nat) : Bool := Id.run do
  unless dest ≥ 3 && src[dest-3]? == some 0x5b && src[dest-2]? == some 0x60 &&
      src[dest-1]? == some 1 do return false
  let testPC := if src[dest+1]? == some 0x15 then dest+2 else dest+1
  let some (.Push _,some (_,next)) := DecompilerBase.Formal.decode src testPC | return false
  return src[testPC+1+next]? == some 0x57

/-- Recognize a helper that calls a lower address with a negated word
    and resumes at the instruction following the call. This only proposes
    a sign split. The region proof checks the branch and every arm. -/
def negatedReturn? (src : ByteArray) (jump : Nat) : Option UInt256 := do
  let (.Push _,some (dest,w)) ← DecompilerBase.Formal.decode src (jump+1) | none
  let dup := jump+2+w
  guard (src[dup]? == some 0x82)
  let (.Push _,some (z,width)) ← DecompilerBase.Formal.decode src (dup+1) | none
  let sub := dup+2+width
  guard (z == 0 && src[sub]? == some 0x03)
  let (.Push _,some (back,k)) ← DecompilerBase.Formal.decode src (sub+1) | none
  guard (back.toNat < jump && src[sub+2+k]? == some 0x56 && dest.toNat == sub+3+k)
  return dest

private def block (src : ByteArray) (targets : IR.Targets) (start : Cursor) : Edges := Id.run do
  let mut c := start
  let mut duplicated := false
  let mut zeroTest := false
  let mut kept := false
  for _ in [:512] do
    if c.pc ≥ src.size then return ⟨[],none,false⟩
    if c.pc != start.pc && src[c.pc]? == some 0x5b then return ⟨[c],none,false⟩
    let some (op,imm) := DecompilerBase.Formal.decode src c.pc | return ⟨[],none,true⟩
    let branches := next src targets c op imm
    if op == .JUMPI then
      -- Re-entering the same sign test with a pending negation return
      -- should not create an unbounded chain of proposed call contexts.
      let nested := c.stack[4]?.join.any fun ret => negatedReturn? src c.pc == some ret
      let branches := if nested then branches.filter (·.pc != c.pc+1) else branches
      let branches := if kept && src[c.pc+1]? == some 0x50 then branches.map fun edge =>
        if edge.pc != c.pc+1 && retests src edge.pc then {edge with stack := some 0 :: edge.stack.tail} else edge
        else branches
      return ⟨branches,some (key targets c),false⟩
    if op == .JUMP then return ⟨branches,none,false⟩
    let [after] := branches | return ⟨[],none,op == .REVERT || op == .INVALID⟩
    kept := zeroTest && (match op with | .Push _ => true | _ => false)
    zeroTest := duplicated && op == .ISZERO
    duplicated := match op with | .Dup d => d.idx.val == 0 | _ => false
    c := after
  return ⟨[c],none,false⟩

abbrev Plans := Std.HashMap Key Cursor

/-- True proposes that the taken edge continues after a guard. A closed
    region proof must independently justify the other edge. -/
abbrev Guards := Std.HashMap Key Bool

/-- Preorder intervals let all predecessor tests share one traversal of
    the dominator tree. An incomplete tree supplies no backedge evidence. -/
private def intervals (parent : Array Nat) : Array Nat × Array Nat := Id.run do
  let n := parent.size
  let mut children := Array.replicate n []
  for i in [1:n] do
    if let some p := parent[i]? then
      if p < n then children := children.modify p (i :: ·)
  let mut first := Array.replicate n n
  let mut past := Array.replicate n n
  let mut clock := 0
  let mut tasks := [(0,false)]
  for _ in [:2*n] do
    let (node,leave)::rest := tasks | break
    if leave then
      past := past.set! node clock
      tasks := rest
    else
      first := first.set! node clock
      clock := clock+1
      tasks := (node,true)::rest
      for child in children[node]! do tasks := (child,false)::tasks
  return (first,past)

/-- Members of a natural loop are the header and the reverse closure of its
    latches, stopping at the header. Follow normal postdominators past any
    checks inside the loop to recover its first shared continuation. -/
private def loopExits (targets : IR.Targets) (states : Array Cursor)
    (succ pred : Array (List Nat)) (dom normalPost : Array Nat) : Plans := Id.run do
  let (first,past) := intervals dom
  let mut loops := {}
  for h in [:states.size] do
    let latches := (pred[h]?.getD []).filter fun latch =>
      first[h]! ≤ first[latch]! && first[latch]! < past[h]!
    if latches.isEmpty then continue
    let mut members : Std.HashSet Nat := ({} : Std.HashSet Nat).insert h
    let mut pending := latches
    for _ in [:3*states.size+1] do
      let n::tail := pending | break
      pending := tail
      if !members.contains n then
        members := members.insert n
        pending := pred[n]?.getD [] ++ pending
    -- A loop that prepares revert data has no normal postdominator.
    -- Its header may still have just one direct successor outside the loop.
    if normalPost[h]?.getD normalPost.size ≥ normalPost.size then
      if let [depart] := (succ[h]?.getD []).filter (fun i => !members.contains i) then
        if let some after := states[depart]? then
          loops := loops.insert (key targets states[h]!) after
          continue
    let mut node := h
    for _ in [:members.size+1] do
      let some p := normalPost[node]? | break
      let some after := states[p]? | break
      if !members.contains p then
        loops := loops.insert (key targets states[h]!) after
        break
      node := p
  return loops

/-- Build a context-sensitive block graph first. In particular, the same
    Solidity helper called from two return addresses has two successors.
    Compute ordinary and normal immediate postdominators on this graph. -/
def regions (src : ByteArray) (targets : IR.Targets) :
    Plans × Plans × Guards × Std.HashSet Key × Std.HashMap Nat (List Nat) := Id.run do
  let entry : Cursor := ⟨0,[]⟩
  let mut ids : Std.HashMap Key Nat := ({} : Std.HashMap Key Nat).insert (key targets entry) 0
  let mut states := #[entry]
  let mut edges : Array Edges := #[]
  let mut parents : Std.HashMap Nat (List Nat) := {}
  let limit := min 32768 (max 128 (4*src.size))
  for i in [:limit] do
    let some start := states[i]? | break
    -- A checked tuple layout retains jump labels but turns ordinary values
    -- into parameters. Do not prune edges on a concrete first example of
    -- such a parameter. Block-local constants still fold normally.
    let input := if !retests src start.pc then
      {start with stack := start.stack.map fun v => v.filter (fun w => targets.accepts w.toNat)}
      else start
    let facts := block src targets input
    for after in facts.next do
      -- The frame scan needs physical predecessors, not one copy per
      -- caller. Nine parents already disable its finite multi-arm case.
      let ps := parents.getD after.pc []
      if ps.length < 9 && !ps.contains start.pc then
        parents := parents.insert after.pc (start.pc::ps)
      let k := key targets after
      if !ids.contains k then
        -- A recursive helper must not displace every other candidate from
        -- the graph. Unexplored edges lead to the synthetic sink below.
        if states.size ≥ limit || after.stack.length > 160 then continue
        ids := ids.insert k states.size
        states := states.push after
    edges := edges.push facts
  let sink := states.size
  let mut succ := Array.replicate (sink+1) []
  let mut pred := succ
  let mut normal := succ
  let mut normalBack := succ
  for facts in edges, i in [:edges.size] do
    let xs := facts.next.map (fun c => ids.getD (key targets c) sink)
    let out := if xs.isEmpty then [sink] else xs
    succ := succ.set! i out
    for j in out do pred := pred.modify j (i :: ·)
    unless facts.failure do
      normal := normal.set! i out
      for j in out do normalBack := normalBack.modify j (i :: ·)
  let post := Graph.immediateDominators pred succ sink
  let normalPost := Graph.immediateDominators normalBack normal sink
  let mut plans := {}
  let mut guards : Guards := {}
  for facts in edges, i in [:edges.size] do
    let some site := facts.branch | continue
    if facts.next.length < 2 then continue
    -- Context.next orders the fallthrough edge before the taken edge.
    if let [fall,taken] := succ[i]! then
      let fallClosed := decide (normalPost[fall]! > sink)
      let takenClosed := decide (normalPost[taken]! > sink)
      if fallClosed != takenClosed then guards := guards.insert site fallClosed
    let eligible (node : Nat) : Option Cursor := do
      let cursor ← states[node]?
      guard ((pred[node]?.getD []).length > 1)
      return cursor
    let ordinary := post[i]?.bind eligible
    let successful := if succ[i]!.any (fun t => normalPost[t]! > sink) then none
      else normalPost[i]?.bind eligible
    if let some target := ordinary <|> successful then
      if target.pc != site.1 then plans := plans.insert site target
  let dom := Graph.immediateDominators succ pred 0
  let mut returns := {}
  for c in states do
    if c.pc > 0 && src[c.pc-1]? == some 0x56 then returns := returns.insert (key targets c)
  return (plans,loopExits targets states succ pred dom normalPost,guards,returns,parents)

end Decompiler.High.Flow.Context
