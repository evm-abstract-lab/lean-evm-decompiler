import Decompiler.High.Flow.FrameCall
import Decompiler.High.Flow.Candidates
import Decompiler.High.Flow.Routes

/-!
Discover candidate interfaces for code that saves return addresses in
fixed memory words. This worklist is untrusted. Every arm is rebuilt,
including all transfers, from an arbitrary buffer satisfying just the
facts declared by that arm.
-/
namespace Decompiler.High.Flow.FramePlan
open EvmSemantics EVM

structure Policy where
  returns : Std.HashSet Nat := {}
  cursors : Std.HashSet Nat := {}
  inlineAt : Std.HashSet (Nat × Nat) := {}

def Policy.keep (policy : Policy) (targets : IR.Targets) (p value : Arg) : Bool :=
  match p,value with
  | .literal q,.literal x =>
    policy.cursors.contains q.toNat || (policy.returns.contains q.toNat && targets.accepts x.toNat)
  | _,_ => false

/-- Read addresses used as jump targets, plus the cursor and extent
    words read together in any block containing an indirect memory
    access. Other literal cells may be counters in unrelated loops.
    Tracking those would unnecessarily unroll the loop. -/
def policy? (src : ByteArray) (lost : Nat) (extents := false) : Option Policy := do
  guard (lost > 0 && src[lost-1]? == some 0x51)
  let mut pc := 0
  let mut last := none
  let mut policy : Policy := {}
  let mut found := false
  let mut reads := []
  let mut groupReads : List (List Nat) := []
  for _ in [:src.size] do
    let some b := src[pc]? | break
    if b == 0x51 then
      if let some q := last then
        reads := q::reads
        match (src[pc+1]? : Option UInt8) with
        | some 0x56 =>
          policy := {policy with returns := policy.returns.insert q}
          if pc+1 == lost then found := true
        | some 0x51 | some 0x52 | some 0x53 =>
          policy := {policy with cursors := policy.cursors.insert q}
        | _ => pure ()
    if b == 0 || b == 0x56 || b == 0x57 || b == 0x5b || b == 0xf3 || b ≥ 0xfd then
      if extents && !reads.isEmpty then groupReads := reads::groupReads
      reads := []
    last := none
    if b == 0x5f then last := some 0
    else if pushWidth b > 0 then
      if let some (.Push _,some (v,_)) := Fetch.decode src pc then last := some v.toNat
    pc := pc+1+pushWidth b
  let seeds := policy.cursors
  for block in groupReads do
    if block.any seeds.contains then
      for q in block do policy := {policy with cursors := policy.cursors.insert q}
  for q in policy.returns do policy := {policy with cursors := policy.cursors.erase q}
  guard (found && policy.returns.size + policy.cursors.size ≤ 32)
  return policy

/-- A fixed array initialized along different branches can be read
    repeatedly with an exact loop index. Adjacent literals only nominate
    offsets to track. A different source, a missing cell, or an alias
    still has to pass the checked memory and transfer rules. -/
private def fixedTable? (src : ByteArray) (targets : IR.Targets) (lost : Nat) : Option Policy := do
  guard (lost > 0 && (src[lost-1]? == some 0x51 || src[lost-1]? == some 0x16))
  let mut pc := 0
  let mut previous := none
  let mut stores := ({} : Std.HashSet Nat)
  let mut read := false
  for _ in [:src.size] do
    let some byte := src[pc]? | break
    let next := pc+1+pushWidth byte
    if byte == 0x51 then
      if next == lost then read := true
      if let some push := src[next]? then
        let mask := next+1+pushWidth push
        if pushWidth push > 0 && src[mask]? == some 0x16 && mask+1 == lost then read := true
    if 0x5f ≤ byte && byte ≤ 0x7f then
      let some (.Push _,some (x,_)) := Fetch.decode src pc | none
      if src[next]? == some 0x52 && previous.any targets.accepts then
        stores := stores.insert x.toNat
        guard (stores.size ≤ 32)
      previous := some x.toNat
    else previous := none
    pc := next
  guard (read && !stores.isEmpty)
  return {returns := stores}

structure Plan where
  policy : Policy
  entries : List Route
  edges : Std.HashMap Nat (List Nat)
  held : Std.HashMap Nat Nat
  width : Nat
  anchors : Std.HashSet (Nat × Nat)

private def key (r : Route) := (r.pc.toNat,r.fixed.length)

/-- Single-predecessor labels along a linear chain do not need another
    transfer. Retain joins, loop headers, and branch targets. A skipped
    label is still an instruction in the checked walk, with its own fee. -/
def Plan.bundle (p : Plan) : Plan := Id.run do
  let arr := p.entries.toArray
  let mut anchors := p.anchors
  for r in p.entries do
    let children := p.edges.getD r.tag.toNat []
    if children.length < 2 then continue
    for id in children do
      if let some child := arr[id]? then anchors := anchors.insert (key child)
  let mut inlineAt := {}
  let mut edges := p.edges
  let mut held := p.held
  let mut entries : List Route := []
  let mut width := 0
  for r in p.entries.reverse do
    let id := r.tag.toNat
    if let [next] := p.edges.getD id [] then
      if let some child := arr[next]? then
        if !anchors.contains (key child) then
          edges := edges.insert id (edges.getD next [])
          held := held.insert id (min (held.getD id 0) (held.getD next 0))
    if anchors.contains (key r) then
      entries := r::entries
      width := max width (Route.arity r.fixed)
    else
      inlineAt := inlineAt.insert (key r)
  let padded := entries.map fun r => {r with padding := width-Route.arity r.fixed}
  return {p with policy := {p.policy with inlineAt},edges,held,width,entries := padded}

private def word : Option UInt256 → Arg
  | none => .local 0
  | some v => .literal v

private def parameter : Option UInt256 → Parameter
  | none => .any
  | some v => .exactWord v

private structure Request where
  c : Context.Cursor
  cells : Cells
  parent : Option Nat
  kept : Nat

private def effects (policy : Policy) (targets : IR.Targets) (op : Operation)
    (xs : Context.Words) (cells : Cells) : Cells :=
  match op with
  | .StackMemFlow .MSTORE => match xs with
    | p::v::_ => FrameWords.update (policy.keep targets (word p) (word v)) cells (word p) (word v)
    | _ => []
  | .StackMemFlow .MSTORE8 => FrameCall.narrow cells (word (xs.head?.join))
  | .System .CALL | .System .CALLCODE | .System .STATICCALL | .System .DELEGATECALL =>
    match FrameCall.output? ((xs.take op.popArity).map word) with
    | some window => FrameCall.retain cells window
    | none => []
  | .StackMemFlow .MCOPY
  | .Env .CODECOPY | .Env .RETURNDATACOPY | .Env .CALLDATACOPY | .Env .EXTCODECOPY
  | .System _ => []
  | _ => cells

private def successors (src : ByteArray) (targets : IR.Targets) (c : Context.Cursor)
    (cells after : Cells) (op : Operation) (imm : DecompilerBase.Formal.Imm) : List Context.Cursor :=
  match op,c.stack with
  | .StackMemFlow .MLOAD,some p::rest => [⟨c.pc+1,cells.lookup p::rest⟩]
  | _,_ =>
    if !after.isEmpty && (Message.ofOp op).isSome then
      let rest := c.stack.drop op.popArity
      [⟨c.pc+1,some 0::rest⟩,⟨c.pc+1,some 1::rest⟩]
    else Context.next src targets c op imm

/-- A local guard that jumps past the latch suggests a loop. For blocks
    without memory obligations, propose a wide parameter for changing
    ordinary operands. Return labels and unchanged words remain exact. -/
private def guarded (src : ByteArray) (dest latch : Nat) : Bool := Id.run do
  if dest ≥ latch then return false
  let mut pos := dest+1
  for _ in [:32] do
    let some b := src[pos]? | return false
    if b == 0x56 || b == 0x57 || b == 0x5b then return false
    let next := pos+1+pushWidth b
    if src[next]? == some 0x57 then
      let some (.Push _,some (off,_)) := Fetch.decode src pos | return false
      return off.toNat > latch
    pos := next
  return false

private def widen (targets : IR.Targets) (prior incoming : Context.Words) : Context.Words :=
  if incoming.length != prior.length then incoming
  else List.zipWith (fun x y =>
    if x == y || x.any (fun v => targets.accepts v.toNat) then x else none) incoming prior

/-- Avoid dispatching through a padded tuple to a very short terminal
    block. The ordinary builder still verifies the terminal and all
    preceding operations at every occurrence. -/
def shortExit (src : ByteArray) (dest : Nat) : Bool := Id.run do
  let mut pc := dest+1
  for _ in [:4] do
    let some b := src[pc]? | return false
    if b == 0 || b == 0xfd || b == 0xfe then return true
    unless b == 0x50 || (0x5f ≤ b && b ≤ 0x8f) do return false
    pc := pc+1+pushWidth b
  return false

/-- Registers are numbered from the bottom, omitting literal arguments.
    An untouched suffix of the source stack proposes a common prefix of
    the register bank. Every retained name is checked by forwardCells?. -/
private def retained (op : Operation) (xs : Context.Words) (keep : Nat) : Nat :=
  if keep == 0 || op.popArity == 0 then keep
  else match op with
  | .Dup _ => keep
  | _ => min keep ((xs.drop op.popArity).countP Option.isNone)

/-- Keep distinct callers and cursor positions separate. An unresolved
    transfer, an oversized frontier or a repeated growth of the stack
    abandons this proposal. No queue property is used in the proof. -/
def propose (src : ByteArray) (targets : IR.Targets) (policy : Policy) : Option Plan := do
  let mut pending : List Request := [⟨⟨0,[]⟩,[],none,0⟩]
  let mut ids : Std.HashMap (Nat × Context.Words × Cells) Nat := {}
  let mut edges : Std.HashMap Nat (List Nat) := {}
  let mut held : Std.HashMap Nat Nat := {}
  let mut entries := []
  let mut width := 0
  let mut latest : Std.HashMap Nat Context.Words := {}
  let mut anchors : Std.HashSet (Nat × Nat) := {}
  for _ in [:131072] do
    let req::more := pending | break
    pending := more
    let c := req.c
    if c.pc ≥ src.size then continue
    guard (c.stack.length ≤ 96)
    let mut owner := req.parent
    let mut kept := req.kept
    if targets.accepts c.pc then
      if shortExit src c.pc then continue
      let key := (c.pc,c.stack,req.cells)
      if req.cells.isEmpty then latest := latest.insert c.pc c.stack
      let id := ids.getD key ids.size
      if let some fromId := owner then
        held := held.insert fromId (min (held.getD fromId kept) kept)
        let dests := edges.getD fromId []
        if !dests.contains id then edges := edges.insert fromId (id::dests)
      if owner.isNone || id < ids.size then
        anchors := anchors.insert (c.pc,c.stack.length)
      if id < ids.size then continue
      guard (id < 1536)
      let fixed := c.stack.map parameter
      kept := Route.arity fixed
      width := max width kept
      entries := (⟨.ofNat c.pc,.ofNat id,fixed,0,req.cells⟩ : Route)::entries
      ids := ids.insert key id
      owner := some id
    let some (op,imm) := Fetch.decode src c.pc | continue
    if op == .JUMP then guard (c.stack.head?.join.isSome)
    kept := retained op c.stack kept
    let after := effects policy targets op c.stack req.cells
    for next in successors src targets c req.cells after op imm do
      if after.isEmpty && op == .JUMP && guarded src next.pc c.pc then
        let wide := {next with stack := widen targets (latest.getD next.pc []) next.stack}
        pending := ⟨wide,after,owner,0⟩::pending
      else
        pending := ⟨next,after,owner,kept⟩::pending
  guard pending.isEmpty
  let padded := entries.reverse.map fun r => {r with padding := width-Route.arity r.fixed}
  return ⟨policy,padded,edges,held,width,anchors⟩

def Plan.group? (plan : Plan) : Option Routes.Group :=
  if good : plan.entries ≠ [] ∧ ∀ r ∈ plan.entries,
      Route.arity r.fixed + r.padding = plan.width ∧ r.fixed.length ≤ 1024 then
    some ⟨plan.width,plan.entries,good.1,good.2⟩
  else none

/-- First keep just jump and cursor words. If another literal (such
    as a byte count) is needed, also try their co-read fields. Each
    candidate is independently constrained by the same limits. -/
def discover (src : ByteArray) (targets : IR.Targets) (lost : Nat) : Option Plan := do
  let some basic := policy? src lost |
    return ← propose src targets (← fixedTable? src targets lost)
  if let some p := propose src targets basic then return p
  let extra ← policy? src lost true
  guard (extra.cursors.size > basic.cursors.size)
  propose src targets extra

end Decompiler.High.Flow.FramePlan
