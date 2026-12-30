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

/-- Proposed entry points and continuation shapes, never a bound on
    actual jump destinations. The dispatch proof checks every arm. -/
structure ByBytes where
  start : Std.HashSet Nat
  jump : Nat
  labels : List Nat

structure Policy where
  returns : Std.HashSet Nat := {}
  cursors : Std.HashSet Nat := {}
  /-- Counters also used by long loops need not be tracked at every initializer. -/
  skipStore : Std.HashSet Nat := {}
  /-- Short revert guards and replayed copy headers continue the same arm. -/
  guards : Std.HashSet Nat := {}
  inlineAt : Std.HashSet (Nat × Nat) := {}
  /-- Headers and exits of candidate straight-line frame copies. In this
      policy only the loops themselves need the cursor words. -/
  sweeps : Std.HashMap Nat Nat := {}
  /-- A separate, checked terminal region must cover these instructions.
      The ordinary plans keep this set empty. -/
  guardedCursors : Std.HashSet Nat := {}
  byBytes : Option ByBytes := none

def Policy.keep (policy : Policy) (targets : IR.Targets) (pc : Nat) (p value : Arg) : Bool :=
  match p,value with
  | .literal q,.literal x =>
    (policy.cursors.contains q.toNat && !policy.skipStore.contains pc) ||
      (policy.returns.contains q.toNat && targets.accepts x.toNat)
  | _,_ => false

/-- An expired cursor can distinguish otherwise identical callers. Start
    shared arms with just the return words in the sweep policy. -/
def Policy.entryCells (policy : Policy) (cells : Cells) : Cells :=
  if policy.sweeps.isEmpty then cells
  else cells.filter fun (p,_) => policy.returns.contains p.toNat

/-- Project the actual incoming facts for a checked transfer. The code
    still has to meet every obligation in the chosen arm's interface. -/
def Policy.fromEntry {src pc args port} (policy : Policy) (cells : Cells)
    (t : FrameWords.Code src pc args port (policy.entryCells cells)) :
    FrameWords.Code src pc args port cells :=
  FrameWords.asCode {
    body := t.body
    closes := by
      intro d s env ks vs ready vals facts
      apply (FrameWords.framed t).closes d s env ks vs ready vals
      intro p v mem
      apply facts p v
      unfold entryCells at mem
      split at mem
      · exact mem
      · exact (List.mem_filter.mp mem).1 }

private def pushed (src : ByteArray) (pc : Nat) : Option (Nat × Nat) := do
  let (.Push _,some (v,w)) ← Fetch.decode src pc | none
  return (v.toNat,pc+1+w)

/-- Nominate a word save or restore with a direct backedge and one exit.
    PUSH widths, slots, bounds and labels are read from the image. A match
    alone never authorizes an iteration or predicts the final cursor. -/
private def sweep? (src : ByteArray) (head : Nat) : Option (Nat × Nat) := do
  let (q,load) ← pushed src (head+1)
  let copy ← src[load+1]?
  guard (src[load]? == some 0x51 && (copy == 0x51 || copy == 0x52))
  let save := copy == 0x51
  let (stride,pos) ← pushed src (load+2)
  let (read,get) ← pushed src pos
  guard (stride == 32 && read == q && src[get]? == some 0x51 &&
    src[get+1]? == some (if save then 0x01 else 0x03))
  let (write,put) ← pushed src (get+2)
  guard (write == q && src[put]? == some 0x52)
  let (_,test) ← pushed src (put+1)
  let (again,cmp) ← pushed src test
  guard (again == q && src[cmp]? == some 0x51 && src[cmp+1]? == some 0x10 &&
    src[cmp+2]? == some 0x15 && (save || src[cmp+3]? == some 0x15))
  let (exit,branch) ← pushed src (cmp + if save then 3 else 4)
  let (back,jump) ← pushed src (branch+1)
  guard (src[branch]? == some 0x57 && back == head && src[jump]? == some 0x56 &&
    exit == jump+1 && src[exit]? == some 0x5b)
  return (q,exit)

/-- A short constant payload may be copied by a message. After storing
    its length and the following data word, the builder pushes the base
    and length again. Retain the length cell as a candidate through the
    copy. No particular destination account or call outcome is assumed. -/
private def payloadLength (src : ByteArray) (store base len : Nat) : Bool := Id.run do
  if len == 0 || len > 32 then return false
  let some (_,pos) := pushed src (store+1) | return false
  let some (word,write) := pushed src pos | return false
  unless word == base+32 && src[write]? == some 0x52 do return false
  let some (addr,amount) := pushed src (write+1) | return false
  let some (size,dup) := pushed src amount | return false
  return addr == base && size == len && src[dup]? == some 0x80

/-- Read addresses used as jump targets, plus the cursor and extent
    words read together in any block containing an indirect memory
    access. Without co-read fields, look for a stored positive size
    also read with a word-sized offset. This avoids unrolling unrelated
    loops just because their counters are read at literal addresses. -/
private def policies (src : ByteArray) (lost : Nat) (extents : Bool) : Option (List Policy) := do
  guard (lost > 0 && src[lost-1]? == some 0x51)
  let mut pc := 0
  let mut last := none
  let mut policy : Policy := {}
  let mut found := false
  let mut reads := []
  let mut groupReads : List (List Nat) := []
  let mut lengths : Std.HashSet Nat := {}
  let mut initialized : Std.HashSet Nat := {}
  let mut payloads : Std.HashSet Nat := {}
  let mut indices : Std.HashSet Nat := {}
  let mut copies := []
  let mut sweeps : Std.HashMap Nat Nat := {}
  let mut slots : Std.HashSet Nat := {}
  for _ in [:src.size] do
    let some b := src[pc]? | break
    if extents && b == 0x5b then
      if let some (q,exit) := sweep? src pc then
        sweeps := sweeps.insert pc exit
        slots := slots.insert q
    -- PUSH count, DUP2, DUP4, MSTORE, ADD initializes a memory
    -- counter and keeps its bound on the stack. A forgotten store
    -- still invalidates every word it can overlap.
    if extents && b == 0x81 && last.any (· > 32) && src[pc+1]? == some 0x83 &&
        src[pc+2]? == some 0x52 && src[pc+3]? == some 0x01 then
      policy := {policy with skipStore := policy.skipStore.insert (pc+2)}
    -- The success target often follows PUSH1 0, DUP1, REVERT.
    -- Avoid reserving a menu entry before bundling for every check.
    if extents && b == 0x57 && last == some (pc+5) && src[pc+1]? == some 0x60 &&
        src[pc+2]? == some 0 && src[pc+3]? == some 0x80 && src[pc+4]? == some 0xfd then
      policy := {policy with guards := policy.guards.insert (pc+5)}
    if extents && (b == 0x51 || b == 0x80) then
      if let some q := last then
        let load := if b == 0x80 then pc+1 else pc
        if src[load]? == some 0x51 && src[load+1]? == some 0x60 && src[load+2]? == some 32 then
          lengths := lengths.insert q
    if b == 0x51 then
      if let some q := last then
        reads := q::reads
        if extents then
          if let some (.Push _,some (d,w)) := Fetch.decode src (pc+1) then
            let next := pc+2+w
            if src[next]? == some 0x52 && src[next+1]? == some 0x5b then
              copies := (q,d.toNat)::copies
            -- A literal bound followed by DUP2, LT suggests an array index.
            if src[next]? == some 0x81 && src[next+1]? == some 0x10 then
              indices := indices.insert q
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
    let value := last
    last := none
    if b == 0x5f then last := some 0
    else if pushWidth b > 0 then
      if let some (.Push _,some (v,_)) := Fetch.decode src pc then last := some v.toNat
    pc := pc+1+pushWidth b
    if extents && src[pc]? == some 0x52 then
      if let (some n, some q) := (value,last) then
        if 0 < n && n ≤ src.size then initialized := initialized.insert q
        if payloadLength src pc q n then payloads := payloads.insert q
  let seeds := policy.cursors
  for block in groupReads do
    if block.any seeds.contains then
      for q in block do policy := {policy with cursors := policy.cursors.insert q}
  guard found
  let ordinary : Policy := {returns := policy.returns,cursors := policy.cursors}
  if policy.cursors.size == seeds.size then
    for q in lengths do
      if initialized.contains q then policy := {policy with cursors := policy.cursors.insert q}
  else
    -- A loop may receive its extent from outside the co-read group.
    -- For that layout prefer the copied extent and array indices over
    -- every unrelated field in the same block.
    let fields := policy.cursors
    let mut linked := seeds
    for (q,d) in copies do
      if fields.contains d && !fields.contains q then linked := (linked.insert q).insert d
    if linked.size > seeds.size then
      for q in indices do
        if fields.contains q then linked := linked.insert q
      policy := {policy with cursors := linked}
  -- A copied extent may be mentioned only by unreachable code. Keep
  -- the original co-read group as an independent candidate, even if
  -- the more selective interface can be proposed but cannot be built.
  let finish (p : Policy) : Policy :=
    {p with cursors := p.returns.fold (fun kept q => kept.erase q) p.cursors}
  let first := finish ordinary
  let second := finish policy
  let alternatives := if second.guards.isEmpty && second.skipStore.isEmpty &&
      second.cursors.size == first.cursors.size && second.cursors.all first.cursors.contains then
    [first] else [first,second]
  let alternatives := if sweeps.isEmpty then alternatives else
    alternatives ++ [finish {policy with sweeps,cursors := slots}]
  -- A duplicated length may be loaded through a stack alias. Keep its
  -- word, the direct cursor reads and both ends of copies into a loop
  -- header. This optional plan comes after all existing proposals.
  let alternatives := if payloads.isEmpty && copies.isEmpty then alternatives else
    let selected := payloads.fold (fun keep q => keep.insert q) seeds
    let linked := copies.foldl (fun keep (q,d) => (keep.insert q).insert d) selected
    alternatives ++ [finish {returns := policy.returns, cursors := linked, guards := policy.guards}]
  return alternatives.filter (fun p => p.returns.size+p.cursors.size ≤ 32)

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
  -- A single remaining terminal entry needs no dispatch register or
  -- loop. Let the checked walker rebuild it in the caller's scope.
  if let [last] := entries then
    if (edges.getD last.tag.toNat []).isEmpty then
      inlineAt := inlineAt.insert (key last)
      return {p with policy := {p.policy with inlineAt}, edges, held, width := 0, entries := []}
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
  /-- Net growth from completed saves and restores on this path. -/
  saved : Nat
  inside : Bool := false

private def effects (policy : Policy) (targets : IR.Targets) (pc : Nat) (op : Operation)
    (xs : Context.Words) (cells : Cells) : Cells :=
  match op with
  | .StackMemFlow .MSTORE => match xs with
    | p::v::_ => FrameWords.update (policy.keep targets pc (word p) (word v)) cells (word p) (word v)
    | _ => []
  | .StackMemFlow .MSTORE8 => FrameCall.narrow cells (word (xs.head?.join))
  | .System .CALL | .System .CALLCODE | .System .STATICCALL | .System .DELEGATECALL =>
    FrameCall.callCells cells ((xs.take op.popArity).map word)
  | .StackMemFlow .MCOPY
  | .Env .CODECOPY | .Env .RETURNDATACOPY | .Env .CALLDATACOPY | .Env .EXTCODECOPY =>
    FrameCall.copyCells cells op ((xs.take op.popArity).map word)
  | .System _ => []
  | _ => cells

/-- Both walks use one numeric reply when literal flags would duplicate
    the same continuation. Bit zero marks the stack top. Follow copies and
    scalar results until all marks disappear. Effects take ordinary word
    operands and their results are already dynamic. Keep the two literal
    cases for unresolved uses, including frame addresses and jumps.
    This hint never skips an instruction in either walk. -/
def splitReply (src : ByteArray) (call : Nat) (saved : Cells) : Bool := Id.run do
  if saved.isEmpty then return false
  let mut pc := call+1
  let mut live : Nat := 1
  for _ in [:32] do
    let some (op,_) := Fetch.decode src pc | return true
    match op with
    | .STOP | .RETURN | .REVERT | .INVALID | .SELFDESTRUCT => return false
    | .StackMemFlow .JUMP | .StackMemFlow .JUMPI => return true
    | .Dup k => live := (live <<< 1) ||| (live.testBit k.idx.val).toNat
    | .Swap k =>
      let i := k.idx.val+1
      if live.testBit 0 != live.testBit i then live := live ^^^ (1 + (1 <<< i))
    | _ =>
      let used := live &&& ((1 <<< op.popArity)-1)
      live := (live >>> op.popArity) <<< op.pushArity
      if used != 0 then
        match op with
        | .StopArith _ | .CompBit _ => live := live ||| 1
        | .StackMemFlow .POP => pure ()
        | _ =>
          if (Message.ofOp op).isSome then
            -- Only the last two operands select the output window in callCells.
            if used >>> (op.popArity-2) != 0 then return true
          else if (Effect.ofOp op).isNone then return true
    if live == 0 then return false
    pc := pc+1+pushWidth (src[pc]?.getD 0)
  return true

private def successors (src : ByteArray) (targets : IR.Targets) (c : Context.Cursor)
    (cells after : Cells) (op : Operation) (imm : DecompilerBase.Formal.Imm) : List Context.Cursor :=
  match op,c.stack with
  | .StackMemFlow .MLOAD,some p::rest => [⟨c.pc+1,cells.lookup p::rest⟩]
  | _,_ =>
    if (Message.ofOp op).isSome && splitReply src c.pc after then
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
    block. Falling off the end is an implicit STOP. The ordinary builder
    checks the terminal and all preceding operations at each occurrence. -/
def shortExit (src : ByteArray) (dest : Nat) : Bool := Id.run do
  let mut pc := dest+1
  for _ in [:4] do
    let some b := src[pc]? | return true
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

/-- Each test must still have a literal condition after applying the
    actual memory effects, including any overlapping restore stores. -/
private def sweepStep (src : ByteArray) (targets : IR.Targets) (policy : Policy)
    (r : Request) : Option Request := do
  let c := r.c
  let (op,imm) ← Fetch.decode src c.pc
  guard (c.stack.length ≤ 1024)
  if op == .JUMPI then guard (c.stack[1]?.join.isSome)
  let after := effects policy targets c.pc op c.stack r.cells
  let [next] := successors src targets c r.cells after op imm | none
  return {r with c := next,cells := after,kept := retained op c.stack r.kept}

private def replay (step : Request → Option Request) (start : Request) : Nat → Option Request
  | 0 => some start
  | n+1 => (replay step start n).bind step

/-- Only compress a run that reaches the designated exit by a finite
    sequence of unique steps. The length is charged to the same worklist
    budget. This certifies a proposal trace only. The builder replays the
    original instructions and proves the actual memory and branch facts. -/
private def sweep (step : Request → Option Request) (start : Request) (exit fuel : Nat) :
    Option {t : Request × Nat // replay step start t.2 = some t.1 ∧
      t.1.c.pc = exit ∧ 0 < t.2 ∧ t.2 ≤ fuel} := do
  let mut run : {t : Request × Nat // replay step start t.2 = some t.1} := ⟨(start,0),rfl⟩
  for _ in [:fuel] do
    match h : step run.val.1 with
    | none => return ← none
    | some next =>
      have valid : replay step start (run.val.2+1) = some next := by
        rw [replay,run.property]
        exact h
      let n := run.val.2+1
      if done : next.c.pc = exit ∧ 0 < n ∧ n ≤ fuel then
        return ⟨(next,n),valid,done⟩
      run := ⟨(next,n),valid⟩
  none

/-- Keep distinct callers and cursor positions separate. An unresolved
    transfer, an oversized frontier or a repeated growth of the stack
    abandons this proposal. No queue property is used in the proof. -/
def propose (src : ByteArray) (targets : IR.Targets) (policy : Policy) : Option Plan := do
  let mut pending : List Request := [⟨⟨0,[]⟩,[],none,0,0,false⟩]
  let mut ids : Std.HashMap (Nat × Context.Words × Cells) Nat := {}
  let mut edges : Std.HashMap Nat (List Nat) := {}
  let mut held : Std.HashMap Nat Nat := {}
  let mut entries := []
  let mut width := 0
  let mut latest : Std.HashMap Nat Context.Words := {}
  let mut anchors : Std.HashSet (Nat × Nat) := {}
  let mut guards := policy.guards
  let budget := 131072
  let mut extra := 0
  for i in [:budget] do
    let req::more := pending | break
    pending := more
    let c := req.c
    guard (i+extra < budget)
    if c.pc ≥ src.size then continue
    if !policy.guardedCursors.isEmpty && policy.guardedCursors.contains c.pc then continue
    guard (c.stack.length ≤ min 1024 (96+req.saved))
    let label := targets.accepts c.pc
    if label && !policy.sweeps.isEmpty then
      if let some exit := policy.sweeps[c.pc]? then
        let run ← sweep (sweepStep src targets policy) req exit (budget-i-extra)
        let (out,cost) := run.val
        -- The header already cost one worklist iteration. Keep the exit as
        -- a boundary so bundling cannot concatenate a series of long copies.
        extra := extra + (cost-1)
        guards := guards.insert c.pc
        anchors := anchors.insert (exit,out.c.stack.length)
        let saved := req.saved + out.c.stack.length - c.stack.length
        pending := {out with saved}::pending
        continue
    let mut owner := req.parent
    let mut kept := req.kept
    let mut cells := req.cells
    if !req.inside && label && !policy.guards.contains c.pc then
      if shortExit src c.pc then continue
      cells := policy.entryCells cells
      let key := (c.pc,c.stack,cells)
      if cells.isEmpty then latest := latest.insert c.pc c.stack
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
      entries := (⟨.ofNat c.pc,.ofNat id,fixed,0,cells⟩ : Route)::entries
      ids := ids.insert key id
      owner := some id
    let some (op,imm) := Fetch.decode src c.pc | continue
    let indirect := op == .JUMP && c.stack.head?.join.isNone
    let start := policy.byBytes.any (fun b => b.start.contains c.pc)
    kept := retained op c.stack kept
    let after := effects policy targets c.pc op c.stack cells
    let outgoing ← if indirect then do
        let some b := policy.byBytes | none
        guard (req.inside && c.pc == b.jump)
        pure (b.labels.map fun dest => (⟨dest,c.stack.drop 1⟩ : Context.Cursor))
      else pure (successors src targets c cells after op imm)
    for next in outgoing do
      let inside := !indirect && (op != .JUMPI || next.pc == c.pc+1) && (req.inside || start)
      if after.isEmpty && op == .JUMP && guarded src next.pc c.pc then
        let wide := {next with stack := widen targets (latest.getD next.pc []) next.stack}
        pending := ⟨wide,after,owner,0,req.saved,inside⟩::pending
      else
        pending := ⟨next,after,owner,kept,req.saved,inside⟩::pending
  guard (pending.isEmpty && (policy.sweeps.isEmpty || extra > 0))
  let padded := entries.reverse.map fun r => {r with padding := width-Route.arity r.fixed}
  return ⟨{policy with guards},padded,edges,held,width,anchors⟩

def Plan.group? (plan : Plan) : Option Routes.Group :=
  if good : plan.entries ≠ [] ∧ ∀ r ∈ plan.entries,
      Route.arity r.fixed + r.padding = plan.width ∧ r.fixed.length ≤ 1024 then
    some ⟨plan.width,plan.entries,good.1,good.2⟩
  else none

/-- A proposed interface must pass the real builder. Failing to
    reconstruct a block can invalidate just that proposal. -/
def discover {α : Type} (src : ByteArray) (targets : IR.Targets) (lost : Nat)
    (check : Plan → Option α) : Option α := do
  let attempt (p : Policy) := propose src targets p >>= check
  let some (basic::_) := policies src lost false |
    return ← attempt (← fixedTable? src targets lost)
  if let some result := attempt basic then return result
  for extra in ← policies src lost true do
    if !extra.sweeps.isEmpty || extra.cursors.size > basic.cursors.size then
      if let some result := attempt extra then return result
  none

/-- A header store and a rounded reply size nominate a small family of
    relative allocations. Neither the constants nor any proposed address
    can justify a load. The checked builder must replay every access. -/
def relative? (src : ByteArray) (lost : Nat) : Option Policy := do
  guard (lost > 0 && src[lost]? == some 0x56 &&
    (src[lost-1]? == some 0x51 || src[lost-1]? == some 0x16))
  let (base,next) ← pushed src 0
  let (slot,put) ← pushed src next
  guard (src[put]? == some 0x52 && slot+32 ≤ base && base ≤ 2^254)
  let mut pc := put+1
  let mut guardedCursors : Std.HashSet Nat := {}
  for _ in [:src.size] do
    let some b := src[pc]? | break
    if b == 0x3d then
      if let some (n,pos) := pushed src (pc+1) then
        if n == 31 && src[pos]? == some 0x19 then guardedCursors := guardedCursors.insert pc
    pc := pc+1+pushWidth b
  guard (!guardedCursors.isEmpty)
  let returns := ({} : Std.HashSet Nat).insertMany ((List.range 31).map fun i => base+32*i)
  return {returns,cursors:={slot},guardedCursors}

/-- A label saved through a stack copy may survive several allocating
    calls. Leave its short continuation inline up to a conditional or
    masked transfer. Missing contacts are discovered by the checker. -/
def masked? (src : ByteArray) (targets : IR.Targets) (lost : Nat) : Option Policy := do
  guard (lost ≥ 7 && src[lost-7]? == some 0x51 && src[lost-1]? == some 0x16 &&
    src[lost]? == some 0x56)
  let (mask,pos) ← pushed src (lost-6)
  guard (mask == 0xffffffff && pos+1 == lost)
  let mut start : Std.HashSet Nat := {}
  let mut labels : List Nat := []
  -- Do not displace an ordinary return when the masked load has no
  -- preceding cursor increment and pair of payload writes.
  let mut stores : Option Nat := none
  let mut added := false
  let mut packet := false
  let mut pc := 0
  for _ in [:src.size] do
    let some byte := src[pc]? | break
    let next := pc+1+pushWidth byte
    if byte == 0x51 then
      if pc+7 == lost then packet := added && stores == some 3
      added := false
      stores := some 0
    else if byte == 0x52 then stores := stores.map Nat.succ
    else if byte == 0x01 && stores == some 0 then added := true
    let copy := src[next]?.getD 0
    if 0x80 ≤ copy && copy ≤ 0x8f && src[next+1]? == some 0x52 then
      if let some (x,_) := pushed src pc then
        if targets.accepts x then
          unless labels.contains x do labels := x::labels
          guard (labels.length ≤ 32)
          let last := src[next+2]?.getD 0
          if 0x90 ≤ last && last ≤ 0x9f then start := start.insert (next+1)
    pc := next
  guard (packet && !start.isEmpty)
  return {byBytes:=some ⟨start,lost,labels⟩}

end Decompiler.High.Flow.FramePlan
