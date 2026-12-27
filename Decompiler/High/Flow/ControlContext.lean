import Decompiler.High.Flow.Fetch
import Std.Data.HashMap.Lemmas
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

@[inline] private def word? : Arg → Option UInt256
  | .literal v => some v
  | .local _ | .signed .. | .bounded .. | .fragment .. | .choices .. => none

def words (slots : List Arg) : Words := slots.map word?

def operands (stack : Words) : List Arg :=
  stack.map (fun a => a.elim (.local 0) Arg.literal)

@[inline] private def label (targets : IR.Targets) (v : Option UInt256) : Nat :=
  (v.filter (fun w => targets.accepts w.toNat)).elim 0 (fun w => w.toNat+1)

def key (targets : IR.Targets) (c : Cursor) : Key :=
  (c.pc,c.stack.map (label targets))

/-- Build the graph key directly from the live operands. A suspended
    caller can have many words, so do not allocate an intermediate stack. -/
def slotKey (targets : IR.Targets) (pc : Nat) (slots : List Arg) : Key :=
  (pc,slots.map (label targets ∘ word?))

theorem slotKey_eq (targets : IR.Targets) (pc : Nat) (slots : List Arg) :
    slotKey targets pc slots = key targets ⟨pc,words slots⟩ := by
  simp only [slotKey, key, words, List.map_map]

/-- Evaluate one instruction in the analysis domain. PUSH, DUP, SWAP and
    arithmetic propagate constants. All world-dependent results are unknown. -/
def next (src : ByteArray) (targets : IR.Targets) (c : Cursor) (op : Operation)
    (imm : DecompilerBase.Formal.Imm) : List Cursor := Id.run do
  let stk := c.stack
  -- Most operations pop at most two values. Do not scan through every
  -- suspended caller just to check the top of a deep stack.
  if op.popArity != 0 && stk[op.popArity-1]?.isNone then return []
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
  | .StopArith .EXP =>
    let result := do
      let some x::some y::_ := stk | none
      return x.expFast y
    return [⟨pc,result::remaining⟩]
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
  untouched : Nat := 0
  status : Option Nat := none
  deriving Inhabited

/-- A flag is consumed by a second conditional at this label. The other
    incoming edge installs the decoded success flag just before the label. -/
def retests (src : ByteArray) (dest : Nat) : Bool := Id.run do
  -- The success arm may contain a complete decoder or loop before
  -- PUSH1 1. Only the retest itself matters to the checked zero arm.
  unless dest ≥ 2 && src[dest-2]? == some 0x60 && src[dest-1]? == some 1 do return false
  -- JUMPI / POP / PUSH1 1 merely normalizes a word to a flag.
  -- Both heights coincide, so preserve their common continuation.
  if dest ≥ 4 && src[dest-4]? == some 0x57 && src[dest-3]? == some 0x50 then return false
  let testPC := if src[dest+1]? == some 0x15 then dest+2 else dest+1
  let some (.Push _,some (_,next)) := Fetch.decode src testPC | return false
  return src[testPC+1+next]? == some 0x57

/-- A decoder can replace a retained zero flag with one after
    consuming the old result. CREATE also uses a shorter form which
    leaves the new address below a separately pushed success bit. -/
def splitStatus (src : ByteArray) (jump dest : Nat) : Bool :=
  (src[jump+1]? == some 0x50 || dest == jump+3) && retests src dest

/-- Negation can transfer to a forward checked-subtraction helper
    before returning to the sign test. Follow one direct fallthrough
    guarding that backedge. The producer verifies both sides of the
    check, including the signed-minimum case, in their original order. -/
private def guardedBackedge (src : ByteArray) (jump dest : Nat) : Bool := Id.run do
  if dest < jump then return true
  unless src[dest]? == some 0x5b do return false
  let mut pc := dest+1
  for _ in [:16] do
    let some b := src[pc]? | return false
    if b == 0x57 then
      let some (.Push _,some (back,width)) := Fetch.decode src (pc+1) | return false
      return back.toNat < jump && src[pc+2+width]? == some 0x56
    unless (0x5f ≤ b && b ≤ 0x9f) || (1 ≤ b && b ≤ 0x1e) do return false
    pc := pc+1+pushWidth b
  return false

private def literalAt (src : ByteArray) (pc : Nat) : Option (Nat × Nat) := do
  let (.Push _,some (n,w)) ← Fetch.decode src pc | none
  return (n.toNat,pc+1+w)

private def negatedCall? (src : ByteArray) (jump dest dup : Nat) (move : UInt8) : Option UInt256 := do
  guard (src[dup]? == some move)
  let (z,sub) ← literalAt src (dup+1)
  guard (z == 0 && src[sub]? == some 0x03)
  let (back,call) ← literalAt src (sub+1)
  guard (src[call]? == some 0x56 && dest == call+1 && guardedBackedge src jump back)
  return UInt256.ofNat dest

/-- Check the shape of a direct internal call at a PUSH. This does
    not establish that the callee returns or that it computes a particular
    value. The region producer checks each instruction on both paths. -/
private def callsBack (src : ByteArray) (pc resume : Nat) : Bool := Id.run do
  let some (callee,jump) := literalAt src pc | return false
  return src[callee]? == some 0x5b && src[jump]? == some 0x56 &&
    resume == jump+1 && src[resume]? == some 0x5b

/-- A checked unary negation can be an internal call rather than
    inline arithmetic. Both the continuation of the checked helper
    and that of the outer call must follow their respective jumps.
    This hint never supplies a value. The ordinary signed branch
    proves all cases, including a possible signed-minimum failure. -/
private def nestedNegation? (src : ByteArray) (jump after inner : Nat) : Option UInt256 := do
  let (resume,dup) ← literalAt src inner
  guard (src[dup]? == some 0x83 && callsBack src (dup+1) resume)
  let (back,tail) ← literalAt src (resume+1)
  guard (src[tail]? == some 0x56 && after == tail+1 && src[after]? == some 0x5b &&
    src[back]? == some 0x5b && guardedBackedge src jump back)
  return UInt256.ofNat after

/-- Some signed helpers first reject a very negative argument with a
    lower-bound check. A constant may be encoded as PUSH or PUSH/NOT.
    Recognize the subsequent call without assuming that the check passed. -/
def negatedReturn? (src : ByteArray) (jump : Nat) : Option UInt256 := do
  let (after,pos) ← literalAt src (jump+1)
  negatedCall? src jump after pos 0x82 <|> nestedNegation? src jump after pos <|> do
    let dup := if src[pos]? == some 0x19 then pos+1 else pos
    guard (src[dup]? == some 0x82 && src[dup+1]? == some 0x12 && src[dup+2]? == some 0x15)
    let (target,branch) ← literalAt src (dup+3)
    guard (src[branch]? == some 0x57 && src[target]? == some 0x5b)
    let (dest,move) ← literalAt src (target+1)
    negatedCall? src jump dest move 0x82

/-- A direct negative test can also branch to a SWAP1/negate call. -/
def takenNegation? (src : ByteArray) (jump target : Nat) : Option UInt256 := do
  guard (src[target]? == some 0x5b)
  let (dest,move) ← literalAt src (target+1)
  negatedCall? src jump dest move 0x90

/-- Detect a small-input case which divides a constant by the argument
    and calls the same helper again. The value range and division, including
    the denominator check, are established independently by the producer. -/
structure Reciprocal where
  jump : Nat
  label : Nat
  taken : Bool

/-- A checked square followed by a checked quotient. Both internal
    calls return to the instruction just after their JUMP. Keep the
    original argument for the division and look for a tail call there.
    No arithmetic result, divisor bound or non-wrapping fact is assumed. -/
private def squareQuotient? (src : ByteArray) (start : Nat) : Option Nat := do
  let (afterMul,first) ← literalAt src start
  let (_,dup) ← literalAt src first
  guard (src[dup]? == some 0x80 && callsBack src (dup+1) afterMul)
  let (afterDiv,swap) ← literalAt src (afterMul+1)
  guard (src[swap]? == some 0x91 && src[swap+1]? == some 0x90 &&
    callsBack src (swap+2) afterDiv)
  return afterDiv+1

/-- A constant or shifted constant, followed by DUP2, a zero check
    and an inline SDIV. The returned position starts the tail call. -/
private def inlineQuotient? (src : ByteArray) (start : Nat) : Option Nat := do
  let (_,after) ← literalAt src start
  let dup ← if src[after]? == some 0x81 then pure after else do
    let (_,shift) ← literalAt src after
    guard (src[shift]? == some 0x1b)
    pure (shift+1)
  guard (src[dup]? == some 0x81)
  let (skip,check) ← literalAt src (dup+1)
  guard (src[check]? == some 0x57 && src[skip]? == some 0x5b && src[skip+1]? == some 0x05)
  return skip+2

private def reciprocal? (src : ByteArray) (pc : Nat) : Option Reciprocal := do
  let invert := src[pc+1]? == some 0x15
  let (dest,jump) ← literalAt src (if invert then pc+2 else pc+1)
  guard (src[jump]? == some 0x57 && src[dest]? == some 0x5b)
  let (first,atArg) ← literalAt src (if invert then jump+1 else dest+1)
  let (label,atCall) ← if invert then do
      guard (src[atArg]? == some 0x82)
      let call ← inlineQuotient? src (atArg+1) <|> squareQuotient? src (atArg+1)
      pure (first,call)
    else do
      -- A separate division helper returns to a tail call.
      let (label,swap) ← literalAt src atArg
      guard (src[swap]? == some 0x91 && src[first]? == some 0x5b)
      let (_,call) ← literalAt src (swap+1)
      guard (src[call]? == some 0x56 && call+1 == first)
      pure (label,first+1)
  let (back,call) ← literalAt src atCall
  guard (back < pc && src[call]? == some 0x56 && call+1 == label && src[label]? == some 0x5b)
  return ⟨jump,label,!invert⟩

structure Divisions where
  tests : Std.HashSet Nat := {}
  branches : Std.HashMap Nat Reciprocal := {}

/-- Share the existing instruction walk with a cheap return-slot
    scheduling hint. Two direct word reloads may justify trying a
    memory-sensitive plan before constructing a stack-only graph. -/
def hints (src : ByteArray) : Divisions × Option Nat := Id.run do
  let mut hints : Divisions := {}
  let mut first := none
  let mut multiple := false
  let mut previous : UInt8 := 0
  let mut pc := 0
  for _ in [:src.size] do
    let some byte := src[pc]? | break
    if byte == 0x12 then
      if let some plan := reciprocal? src pc then
        hints := ⟨hints.tests.insert pc,hints.branches.insert plan.jump plan⟩
    if byte == 0x51 && 0x5f ≤ previous && previous ≤ 0x7f && src[pc+1]? == some 0x56 then
      if first.isSome then multiple := true else first := some (pc+1)
    previous := byte
    pc := pc + 1 + pushWidth byte
  return (hints,if multiple then first else none)

def divisions (src : ByteArray) : Divisions := (hints src).1

private def zeroLoad? (src : ByteArray) (push : Nat) : Option Nat := do
  let (.Push p,imm) ← Fetch.decode src push | none
  guard (p.width.val == 0 || imm.any (fun (v,_) => v == 0))
  let load := push+1+p.width.val
  guard (src[load]? == some 0x51)
  return load

/-- A small index feeds a multiply or a shift, followed by CODECOPY and
    a word read. This is only a scheduling hint for the checked cases. -/
def indexed (src : ByteArray) (pc : Nat) : Bool := Id.run do
  let mut pos := pc+2
  unless src[pc+1]? == some 0x02 do
    unless src[pc+1]? == some 0x60 && src[pc+2]? == some 1 && src[pc+3]? == some 0x1b do
      return false
    pos := pc+4
  for _ in [:12] do
    let some byte := src[pos]? | return false
    if byte == 0x39 then
      let push := if src[pos+1]? == some 0x50 then pos+2 else pos+1
      return (zeroLoad? src push).isSome
    unless (0x5f ≤ byte && byte ≤ 0x9f) || [0x01,0x16,0x1c].contains byte do return false
    pos := pos+1+pushWidth byte
  return false

def indexLimit := 256

/-- Discover dispatch arms for planning the regions after an indexed
    table lookup. This bounded traversal starts in the entry block, fans
    out at bounded indices, and stops at each direct or resolved jump.
    It uses only the copied suffix as a representative word. The separate
    producer retains the unknown prefix, proves each bit extraction, and
    checks every transfer. No hint is used to omit a dispatch arm. -/
private def dispatchHints (src : ByteArray) (targets : IR.Targets) (initial : Cursor) :
    List Cursor := Id.run do
  let mut pending := [(initial,128)]
  let mut selected := []
  let mut seen : Std.HashSet Key := {}
  for _ in [:16384] do
    let (c,remaining)::rest := pending | break
    pending := rest
    if remaining == 0 || c.stack.length > 160 then continue
    let some (op,imm) := Fetch.decode src c.pc | continue
    if (op == .MOD || op == .AND) && indexed src c.pc then
      if let a::b::tail := c.stack then
        let bound := if op == .MOD then b.map (·.toNat) else (b <|> a).map (·.toNat+1)
        if let some n := bound then
          if 1 < n && n ≤ indexLimit then
            for i in [:n] do
              let next : Cursor := ⟨c.pc+1,some (.ofNat i)::tail⟩
              pending := (next,remaining-1)::pending
            continue
    if op == .CODECOPY then
      if let some dst::some off::some len::tail := c.stack then
        let pop := src[c.pc+1]? == some 0x50
        let push := if pop then c.pc+2 else c.pc+1
        if dst.toNat+len.toNat == 32 then
          if let some load := zeroLoad? src push then
            let bytes := MachineState.readPadded src off.toNat len.toNat
            let n := UInt256.ofNat (Data.Bytes.bytesToBigEndianNat bytes)
            let next : Cursor := ⟨load+1,some n::(if pop then tail.tail else tail)⟩
            pending := (next,remaining-1)::pending
            continue
    for child in next src targets c op imm do
      if op == .JUMP then
        let k := key targets child
        if !seen.contains k then
          selected := child::selected
          seen := seen.insert k
      else pending := (child,remaining-1)::pending
  return selected

/-- Also return the depth of the suffix that the block never inspected.
    This is separate from the count preserved across each outgoing edge:
    a DUP can read one of those preserved operands. -/
private def block (src : ByteArray) (targets : IR.Targets) (ratios : Divisions) (start : Cursor) : Edges × Nat := Id.run do
  let mut c := start
  let mut height := start.stack.length
  let mut untouched := height
  let mut hidden := height
  let mut writes := 0
  let mut selectorWord := false
  let mut copiedReply := false
  let mut duplicated := false
  let mut zeroTest := false
  let mut kept := false
  for _ in [:512] do
    if c.pc ≥ src.size then return (⟨[],none,false,untouched,none⟩,hidden)
    if c.pc != start.pc && src[c.pc]? == some 0x5b then return (⟨[c],none,false,untouched,none⟩,hidden)
    let some (op,imm) := Fetch.decode src c.pc | return (⟨[],none,true,untouched,none⟩,hidden)
    if start.pc == 0 && (op == .MOD || op == .AND) && indexed src c.pc then
      let entries := dispatchHints src targets c
      if !entries.isEmpty then return (⟨entries,none,false,0,none⟩,0)
    if op == .MSTORE || op == .MSTORE8 then writes := writes+1
    if op == .MSTORE then
      if let some tag := c.stack[1]?.join then
        -- A left-aligned selector stored as a word followed by an
        -- argument and REVERT is a common terminal error path.
        if tag.toNat ≥ 2^224 && tag.toNat % 2^224 == 0 then selectorWord := true
    if op == .RETURNDATACOPY then copiedReply := true
    let branches := next src targets c op imm
    let pops := op.popArity
    -- JUMPI hints can inspect a retained status or pending return label.
    -- DUP is a read even though its input stays at the same position.
    hidden := min hidden (height - if op == .JUMPI then 5 else pops)
    -- A DUP reads through the stack but does not replace its source.
    unless (match op with | .Dup _ => true | _ => false) do
      untouched := min untouched (height - pops)
    height := height - pops + op.pushArity
    if op == .JUMPI then
      -- Re-entering the same sign test with a pending negation return
      -- should not create an unbounded chain of proposed call contexts.
      let nested := c.stack[4]?.join.any fun ret => negatedReturn? src c.pc == some ret
      let takenNested := c.stack[3]?.join.any fun ret =>
        c.stack.head?.join.any fun addr => takenNegation? src c.pc addr.toNat == some ret
      let branches := if nested then branches.filter (·.pc != c.pc+1)
        else if takenNested then branches.filter (·.pc == c.pc+1) else branches
      let branches := match ratios.branches[c.pc]? with
        | none => branches
        | some plan =>
          let old := c.stack[if plan.taken then 3 else 4]?.join
          if old.any (·.toNat == plan.label) then
            branches.filter (fun edge => (edge.pc == c.pc+1) == plan.taken)
          else branches
      let status := if kept then
          (branches.find? fun edge => edge.pc != c.pc+1 && splitStatus src c.pc edge.pc).map (·.pc)
        else none
      let branches := if let some dest := status then branches.map fun edge =>
          if edge.pc == dest then {edge with stack := some 0 :: edge.stack.tail} else edge
        else branches
      return (⟨branches,some (key targets c),false,untouched,status⟩,hidden)
    if op == .JUMP then return (⟨branches,none,false,untouched,none⟩,hidden)
    let [after] := branches | do
      -- A dynamically sized revert can be a query result. In particular
      -- the encoder may DUP2 the start address or finish a series of
      -- word writes with the range already below them. A lone selector
      -- write, fixed panic or forwarded reply is still a failure edge.
      -- This changes only sharing proposals. The source still reverts.
      let prev := src[c.pc-1]?.getD 0
      let encoded := (prev == 0x81 && writes > 0) || (prev == 0x52 && writes > 1 && !selectorWord)
      let payload := encoded && !copiedReply && c.stack[1]?.join.isNone
      return (⟨[],none,(op == .REVERT && !payload) || op == .INVALID,untouched,none⟩,hidden)
    kept := zeroTest && (match op with | .Push _ => true | _ => false)
    zeroTest := duplicated && op == .ISZERO
    duplicated := match op with | .Dup d => d.idx.val == 0 | _ => false
    c := after
  return (⟨[c],none,false,untouched,none⟩,hidden)

/-- Memoize the part of an abstract block above its caller's stack
    suffix. All proposals, including cached ones, still go through the
    same region checks with the actual live operands. -/
private structure Cached where
  inputs : Words
  output : Edges

private def trim {α : Type} (hidden : Nat) (ws : List α) := ws.take (ws.length-hidden)

private def Cached.make (words : Words) (e : Edges) (hidden : Nat) : Cached :=
  ⟨trim hidden words,{e with
    next := e.next.map (fun c => {c with stack := trim hidden c.stack})
    branch := e.branch.map (fun (pc,ns) => (pc,trim hidden ns))
    untouched := e.untouched-hidden}⟩

private def stripInputs : Words → Words → Option Words
  | [],ws => some ws
  | x::xs,y::ys => if x == y then stripInputs xs ys else none
  | _,_ => none

private theorem stripInputs_spec (args ws tail : Words) :
    stripInputs args ws = some tail ↔ ws = args ++ tail := by
  induction args generalizing ws with
  | nil => simp [stripInputs]
  | cons x xs ih =>
    cases ws with
    | nil => simp [stripInputs]
    | cons y ys =>
      by_cases h : x = y
      · subst y; simp [stripInputs,ih]
      · simp [stripInputs,beq_eq_false_iff_ne.mpr h,Ne.symm h]

private def Edges.restore (e : Edges) (targets : IR.Targets) (suffix : Words) : Edges :=
  {e with
    next := e.next.map (fun c => {c with stack := c.stack ++ suffix})
    branch := e.branch.map (fun (pc,ns) => (pc,ns ++ suffix.map (label targets)))
    untouched := e.untouched+suffix.length}

private def Cached.apply? (entry : Cached) (targets : IR.Targets) (stack : Words) :
    Option Edges :=
  (stripInputs entry.inputs stack).map (entry.output.restore targets)

/-- A cache hit requires equality of the entire inspected prefix. The
    current suffix supplies every suspended caller, including its branch
    labels. A cached caller's suffix is never used in its place. -/
private theorem Cached.hit_iff (entry : Cached) (targets : IR.Targets) (stack : Words) (e : Edges) :
    entry.apply? targets stack = some e ↔
      ∃ tail, stack = entry.inputs ++ tail ∧ entry.output.restore targets tail = e := by
  simp only [Cached.apply?,Option.map_eq_some_iff,stripInputs_spec]

private theorem trim_append {α : Type} (a b : List α) : trim b.length (a ++ b) = a := by
  simp [trim]

/-- Recovering a summary from a transfer that leaves the caller's
    suffix alone is lossless. Replacing that suffix preserves the local
    successor words, branch, guard status and failure classification. -/
private theorem Cached.restore_suffix (targets : IR.Targets) (e : Edges) (args old new : Words) :
    (Cached.make (args ++ old) (e.restore targets old) old.length).apply? targets (args ++ new) =
      some (e.restore targets new) := by
  have eq : Cached.make (args ++ old) (e.restore targets old) old.length = ⟨args,e⟩ := by
    have branch : ∀ ns, trim old.length (ns ++ old.map (label targets)) = ns := by
      intro ns
      simpa only [List.length_map] using trim_append ns (old.map (label targets))
    cases e with
    | mk next site failure untouched status =>
      cases site <;> simp [Cached.make,Edges.restore,List.map_map,Function.comp_def,trim_append,branch]
  rw [eq,Cached.hit_iff]
  exact ⟨new,rfl,rfl⟩

/-- A saved arithmetic constant can itself be the offset of a JUMPDEST.
    The graph only knew an ordinary parameter at that position. Keep the
    precise key first. On a miss, a less specific proposal must agree on
    *every* known destination and have the same PC and stack height.
    Limit the secondary scan in heavily shared helpers. -/
structure Index (α : Type) where
  exactKeys : Std.HashMap Key α := {}
  shapes : Std.HashMap (Nat × Nat) (List (List Nat × α)) := {}
  covered : ∀ k ∈ exactKeys, (k.1,k.2.length) ∈ shapes

variable {α : Type}

instance : EmptyCollection (Index α) := ⟨⟨{}, {}, by simp⟩⟩

def Index.isEmpty (idx : Index α) := idx.exactKeys.isEmpty

def Index.insert (idx : Index α) (k : Key) (item : α) : Index α :=
  let shape := (k.1,k.2.length)
  let bucket := idx.shapes.getD shape []
  let shapes := if bucket.length ≥ 8 then idx.shapes
    else idx.shapes.insert shape ((k.2,item)::bucket)
  ⟨idx.exactKeys.insert k item,shapes,by
    intro q mem
    rcases Std.HashMap.mem_insert.mp mem with new|old
    · have same := eq_of_beq new
      subst q
      dsimp only [shapes]
      split
      · rename_i full
        by_contra missing
        have empty : bucket = [] := Std.HashMap.getD_eq_fallback missing
        simp [empty] at full
      · exact Std.HashMap.mem_insert_self
    · dsimp only [shapes]
      split
      · exact idx.covered q old
      · exact Std.HashMap.mem_insert.mpr (.inr (idx.covered q old))⟩

private def specializes : List Nat → List Nat → Bool
  | [],[] => true
  | a::as,b::bs => (a == b || b == 0) && specializes as bs
  | _,_ => false

def Index.lookup (idx : Index α) (k : Key) : Option α :=
  idx.exactKeys[k]? <|> do
    let bucket ← idx.shapes[(k.1,k.2.length)]?
    let (_,result) ← bucket.find? (fun (known,_) => specializes k.2 known)
    return result

/-- Most JUMPDESTs have no loop proposal at this height. In that
    case neither the exact key nor a more general shape can match. -/
def Index.lookupSlots (idx : Index α) (targets : IR.Targets) (pc : Nat) (slots : List Arg) :
    Option α :=
  if idx.shapes.contains (pc,slots.length) then idx.lookup (slotKey targets pc slots)
  else none

theorem Index.lookupSlots_eq (idx : Index α) (targets : IR.Targets) (pc : Nat) (slots : List Arg) :
    idx.lookupSlots targets pc slots = idx.lookup (key targets ⟨pc,words slots⟩) := by
  unfold lookupSlots
  rw [slotKey_eq]
  split
  · rfl
  · rename_i missing
    let k := key targets ⟨pc,words slots⟩
    have absent : (k.1,k.2.length) ∉ idx.shapes := by
      intro seen
      exact missing (Std.HashMap.mem_iff_contains.mp (by simpa [k,key,words] using seen))
    have absentKey : k ∉ idx.exactKeys := fun present => absent (idx.covered k present)
    change none = idx.lookup k
    rw [lookup, Std.HashMap.getElem?_eq_none absentKey, Std.HashMap.getElem?_eq_none absent]
    rfl

abbrev Plans := Index (Cursor × Nat)

/-- Estimate a common stack suffix on the way to a join. A large or
    incomplete subgraph gets the ordinary full layout. These heights
    are scheduling hints only. Each arrival checks the actual operands. -/
private def untouchedSuffix (edges : Array Edges) (succ : Array (List Nat))
    (start target : Nat) (height : Nat) : Nat := Id.run do
  let mut pending := succ[start]?.getD []
  let mut seen : Std.HashSet Nat := {}
  let mut kept := height
  for _ in [:64] do
    let i::rest := pending | return kept
    pending := rest
    if i == target || seen.contains i then continue
    let some edge := edges[i]? | continue
    if edge.failure then continue
    kept := min kept edge.untouched
    if kept == 0 then return 0
    seen := seen.insert i
    pending := (succ[i]?.getD []) ++ pending
  return 0

/-- True proposes that the taken edge continues after a guard. A closed
    region proof must independently justify the other edge. -/
abbrev Guards := Index Bool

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
private def loopExits (targets : IR.Targets) (states : Array Cursor) (edges : Array Edges)
    (succ pred : Array (List Nat)) (dom normalPost : Array Nat) : Plans := Id.run do
  let (first,past) := intervals dom
  let mut loops : Plans := {}
  for h in [:states.size] do
    let latches := (pred[h]?.getD []).filter fun latch =>
      first[h]! ≤ first[latch]! && first[latch]! < past[h]!
    if latches.isEmpty then continue
    let hint (target : Nat) (after : Cursor) :=
      let bound := min (edges[h]?.map Edges.untouched |>.getD 0) after.stack.length
      (after,untouchedSuffix edges succ h target bound)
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
          loops := loops.insert (key targets states[h]!) (hint depart after)
          continue
    let mut node := h
    for _ in [:members.size+1] do
      let some p := normalPost[node]? | break
      let some after := states[p]? | break
      if !members.contains p then
        loops := loops.insert (key targets states[h]!) (hint p after)
        break
      node := p
  return loops

/-- The search already computes each stack height while admitting new
    context keys. Retain it beside the cursor so a later route proposal
    need not walk every suspended caller again. -/
structure Points where
  states : Array Cursor
  predecessors : Array (List Nat)
  successors : Array (List Nat)
  heights : Array Nat
  aligned : heights = states.map (fun c => c.stack.length)

private def Points.push (g : Points) (c : Cursor) (height : Nat) (h : height = c.stack.length) :
    Points :=
  {g with
    states := g.states.push c
    heights := g.heights.push height
    aligned := by rw [Array.map_push, g.aligned, h]}

def Points.height (g : Points) (i : Nat) : Nat := g.heights[i]?.getD 0

theorem Points.height_eq (g : Points) (i : Nat) :
    g.height i = (g.states[i]?.map (fun c => c.stack.length)).getD 0 := by
  rw [height,g.aligned,Array.getElem?_map]

def Points.within (g : Points) (limit : Nat) : Bool :=
  g.heights.all (· ≤ limit)

/-- The cached check accepts exactly the former depth test, including
    a stack of exactly the allowed height. -/
theorem Points.within_eq (g : Points) (limit : Nat) :
    g.within limit = (g.states.all fun c => c.stack[limit]?.isNone) := by
  rw [Bool.eq_iff_iff]
  simp [within,g.aligned]

def graphLimit (src : ByteArray) := min 32768 (max 128 (4*src.size))

/-- Rebuild the prefix through the last filtered literal. The untouched
    suffix already consists of labels and unknowns and can be shared
    with the caller. Return none when the entire list can be reused. -/
private def changedWords (targets : IR.Targets) : Words → Option Words
  | [] => none
  | w::ws =>
    let rest := changedWords targets ws
    if w.any (fun v => !targets.accepts v.toNat) then some (none::rest.getD ws)
    else rest.map (w::·)

private def labelWords (targets : IR.Targets) (ws : Words) : Words :=
  (changedWords targets ws).getD ws

private theorem labelWords_eq (targets : IR.Targets) (ws : Words) :
    labelWords targets ws = ws.map (fun v => v.filter (fun w => targets.accepts w.toNat)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,← ih]
    unfold labelWords
    rw [changedWords]
    cases w with
    | none => cases changedWords targets ws <;> rfl
    | some v =>
      cases ok : targets.accepts v.toNat <;> cases changedWords targets ws <;> simp [ok,Option.filter]

/-- Build a context-sensitive block graph first. In particular, the same
    Solidity helper called from two return addresses has two successors.
    Compute ordinary and normal immediate postdominators on this graph. -/
def regions (src : ByteArray) (targets : IR.Targets) (ratios : Divisions) :
    Plans × Plans × Guards × Std.HashSet Key × Std.HashMap Nat (List Nat) × Points := Id.run do
  let entry : Cursor := ⟨0,[]⟩
  let mut ids : Std.HashMap Key Nat := ({} : Std.HashMap Key Nat).insert (key targets entry) 0
  let mut points : Points := ⟨#[entry],#[],#[],#[0],by simp [entry]⟩
  let mut edges : Array Edges := #[]
  let mut neighborIds : Array (List Nat) := #[]
  let mut statusSites : Std.HashSet Nat := {}
  let mut memo : Array (Option Cached) := #[]
  let mut returns : Std.HashSet Key := {}
  let mut parents : Std.HashMap Nat (List Nat) := {}
  let limit := graphLimit src
  for i in [:limit] do
    let some start := points.states[i]? | break
    -- A checked tuple layout retains jump labels but turns ordinary values
    -- into parameters. Do not prune edges on a concrete first example of
    -- such a parameter. Block-local constants still fold normally.
    -- A PUSH1 1 before a label does not imply a retained call flag.
    -- Only a recognized incoming zero test can propose retaining that
    -- flag, and this exception never extends to the rest of the stack.
    let stack := match start.stack with
      | v::tail =>
        if statusSites.contains start.pc then v::labelWords targets tail else labelWords targets start.stack
      | [] => []
    -- Avoid the dense table altogether for small context graphs.
    -- At most one summary survives per physical start address.
    if i == 512 then memo := Array.replicate (min 32768 src.size) none
    let hit := memo[start.pc]?.join.bind (fun prior => prior.apply? targets stack)
    let facts ← match hit with
      | some facts => pure facts
      | none => do
        let (facts,hidden) := block src targets ratios {start with stack}
        if hidden > 0 && start.pc > 0 && start.pc < memo.size then
          memo := memo.set! start.pc (some (Cached.make stack facts hidden))
        pure facts
    if let some pc := facts.status then statusSites := statusSites.insert pc
    let mut neighbors := []
    for after in facts.next do
      -- The frame scan needs physical predecessors, not one copy per
      -- caller. Nine parents already disable its finite multi-arm case.
      let ps := parents.getD after.pc []
      if ps.length < 9 && !ps.contains start.pc then
        parents := parents.insert after.pc (start.pc::ps)
      let k := key targets after
      -- Assign the edge now, while its context key is still available.
      -- The cap is a sentinel only for ineligible new states. Such a key
      -- cannot later enter the graph, since its height is part of the key.
      let height := k.2.length
      if points.states.size ≥ limit || height > 160 then
        neighbors := ids.getD k limit :: neighbors
      else
        let (prior,more) := ids.getThenInsertIfNew? k points.states.size
        ids := more
        neighbors := prior.getD points.states.size :: neighbors
        if prior.isNone then
          points := points.push after height (by simp [height,k,key])
          if after.pc > 0 && src[after.pc-1]? == some 0x56 then
            returns := returns.insert k
    edges := edges.push {facts with next := []}
    neighborIds := neighborIds.push neighbors.reverse
  let states := points.states
  let sink := states.size
  let mut succ := Array.replicate (sink+1) []
  let mut pred := succ
  let mut normal := succ
  let mut normalBack := succ
  for facts in edges, i in [:edges.size] do
    let xs := neighborIds[i]!.map (min sink)
    let out := if xs.isEmpty then [sink] else xs
    succ := succ.set! i out
    for j in out do pred := pred.modify j (i :: ·)
    unless facts.failure do
      normal := normal.set! i out
      for j in out do normalBack := normalBack.modify j (i :: ·)
  let post := Graph.immediateDominators pred succ sink
  let normalPost := Graph.immediateDominators normalBack normal sink
  let mut plans : Plans := {}
  let mut guards : Guards := {}
  for facts in edges, i in [:edges.size] do
    let some site := facts.branch | continue
    if succ[i]!.length < 2 then continue
    -- Context.next orders the fallthrough edge before the taken edge.
    if let [fall,taken] := succ[i]! then
      let fallClosed := decide (normalPost[fall]! > sink)
      let takenClosed := decide (normalPost[taken]! > sink)
      if fallClosed != takenClosed then guards := guards.insert site fallClosed
    let eligible (node : Nat) : Option (Nat × Cursor) := do
      let cursor ← states[node]?
      guard ((pred[node]?.getD []).length > 1)
      return (node,cursor)
    let ordinary := post[i]?.bind eligible
    let successful := if succ[i]!.any (fun t => normalPost[t]! > sink) then none
      else normalPost[i]?.bind eligible
    if let some (node,target) := ordinary <|> successful then
      if target.pc != site.1 then
        let saved := untouchedSuffix edges succ i node (min (site.2.length-2) (points.height node))
        plans := plans.insert site (target,saved)
  let dom := Graph.immediateDominators succ pred 0
  return (plans,loopExits targets states edges succ pred dom normalPost,guards,returns,parents,
    {points with predecessors := pred, successors := succ})

end Decompiler.High.Flow.Context
