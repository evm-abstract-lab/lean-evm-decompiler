import Decompiler.IR.ValueTransfer
import Std.Data.HashMap

namespace Decompiler.MemoryValue
open EvmSemantics IR Flow

abbrev Point := Nat × Shape

def branchTargets (branch : Branch) (labels : Targets) (target condition : Option Nat) : List Nat :=
  let taken := match target with
    | none => labels.pcs
    | some t => if labels.accepts t then [t] else []
  if branch.conditional then match condition with
    | none => branch.fallthrough :: taken
    | some 0 => [branch.fallthrough]
    | some (_+1) => taken
  else taken

/-- Every legal successor of the successful instruction is considered.
    Faulting transfers have no normal continuation. -/
def destinations (b : Body) (pc : Nat) (s : Shape) (i : Instruction) : List Nat := Id.run do
  if s.stack.length < i.required || s.stack.length + i.produced > 1024+i.required then return []
  let fall := ((UInt256.ofNat pc)+UInt256.ofNat i.span).toNat
  match i.action with
  | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT
  | .system .SELFDESTRUCT | .system .INVALID => return []
  | .branch cond =>
    let number := fun (index : Nat) => (s.stack[index]?.bind Word.number).map UInt256.toNat
    return branchTargets ⟨cond,fall⟩ b.image.targets (number 0) (number 1)
  | _ => return [fall]

def outgoing (b : Body) (q : Point) : List Point := Id.run do
  let (pc,s) := q
  let i := b.atPC (UInt256.ofNat pc)
  let after := s.transfer i () ()
  return (destinations b pc s i).filterMap fun dst =>
    if dst < b.statements.size then some (dst,after.edge b.image.targets pc dst (fun _ => ())) else none

private def common (off : Nat) (a b : Operand) := if a == b then a else .argument off

private def Rule.join (a b : Rule) (load : Bool) : Rule := Id.run do
  let offset := if a.offset == b.offset then a.offset else none
  let size := if a.size == b.size then a.size else none
  let word := if a.word == b.word then a.word else (do
    guard load
    return common (← offset) (← a.word) (← b.word))
  let bytes := do
    let p ← offset
    let _ ← size
    let x ← a.bytes
    let y ← b.bytes
    guard (x.length = y.length)
    return (x.zip y).zipIdx.map fun ((l,r),k) => common (p+32*k) l r
  return {word,bytes,offset,size,stored := if a.stored == b.stored then a.stored else none}

private def readsImage (i : Instruction) (rule : Rule) : Bool :=
  match i.action with
  | .state .memoryLoad => rule.word.isNone
  | .hash | .log _ | .system .RETURN | .system .REVERT => rule.bytes.isNone
  | .state .memorySize | .state .memoryCopy | .system .CALL | .system .CALLCODE | .system .STATICCALL
  | .system .DELEGATECALL | .system .CREATE | .system .CREATE2 => true
  | _ => false

/-- A named scalar also needs a visible definition on each incoming path.
    A single store template may write two different known addresses in two
    contexts. Such a writer cannot unconditionally define either printed name. -/
private def namedAt (b : Body) (rows : Array (Option Rule)) (parents : Array (List Nat))
    (start offset : Nat) : Bool := Id.run do
  let mut work := [start]
  let mut seen := ({} : Std.HashSet Nat).insert start
  for _ in [:min 512 parents.size] do
    let pc :: rest := work | return true
    work := rest
    if pc == 0 then return false
    for pred in parents[pc]! do
      let i := b.atPC (UInt256.ofNat pred)
      match i.action with
      | .state .memoryStore =>
        let some p := (rows[pred]!.getD {}).offset | return false
        if p == offset then continue
        if p < offset+32 && offset < p+32 then return false
      | .state .memoryByte | .state .memoryCopy | .environment .CALLDATACOPY | .environment .CODECOPY
      | .environment .EXTCODECOPY | .environment .RETURNDATACOPY | .system _ => return false
      | _ => pure ()
      unless seen.contains pred do
        seen := seen.insert pred
        work := pred :: work
  return work.isEmpty

/-- The executable always retains stores and metering. Omit a store from the
    reading view only if no successor can observe its bytes through a residual
    consumer. Scalar arguments remain explicit on their producing edges. -/
private def presentation (b : Body) (contexts : List Point) (rows : Array (Option Rule)) : Array Rule := Id.run do
  let n := rows.size
  let mut parents := Array.replicate n ([] : List Nat)
  for (pc,s) in contexts do
    let i := b.atPC (UInt256.ofNat pc)
    for dst in destinations b pc s i do
      if dst < n && !(parents[dst]!.contains pc) then parents := parents.modify dst (pc :: ·)
  let rows := rows.mapIdx fun pc claim => claim.map fun r =>
    let visible := fun op => match op with
      | .argument p => namedAt b rows parents pc p
      | _ => true
    {r with word := r.word.filter visible, bytes := r.bytes.filter (·.all visible)}
  let mut todo := []
  let mut live := ({} : Std.HashSet Nat)
  let mut needs := Array.replicate n ([] : List Nat)
  let mut arguments := []
  for pc in [:n] do
    let some rule := rows[pc]! | continue
    let i := b.atPC (UInt256.ofNat pc)
    if readsImage i rule && !live.contains pc then
      live := live.insert pc
      todo := pc :: todo
    for operand in rule.word.toList ++ rule.bytes.getD [] do
      if let .argument off := operand then
        unless needs[pc]!.contains off do
          needs := needs.modify pc (off :: ·)
          arguments := (pc,off) :: arguments
  for _ in [:n] do
    let x :: tail := todo | break
    todo := tail
    for pred in parents[x]! do
      unless live.contains pred do
        live := live.insert pred
        todo := pred :: todo
  let mut bound := ({} : Std.HashSet Nat)
  for _ in [:min (32*n+1) 100000] do
    let (x,off) :: tail := arguments | break
    arguments := tail
    for pred in parents[x]! do
      let r := rows[pred]!.getD {}
      if (b.atPC (UInt256.ofNat pred)).action == .state .memoryStore && r.offset == some off then
        bound := bound.insert pred
      else unless needs[pred]!.contains off do
        needs := needs.modify pred (off :: ·)
        arguments := (pred,off) :: arguments
  if !arguments.isEmpty then return #[]
  return rows.mapIdx fun pc r =>
    let r := r.getD {}
    {r with
      parameters := needs[pc]!.mergeSort
      internalStore := rows[pc]!.isSome && (b.atPC (UInt256.ofNat pc)).action == .state .memoryStore &&
        !live.contains pc && !bound.contains pc}

/-- An omitted rule makes no claim. An incoming scalar argument requires a
    complete reaching definition in *every* context, including unknown values. -/
def permits (i : Instruction) (s : Shape) (published : Rule) : Bool := Id.run do
  let actual := s.rule i
  if let some p := published.offset then unless actual.offset == some p do return false
  if let some n := published.size then unless actual.size == some n do return false
  if let some v := published.stored then unless actual.stored == some v do return false
  if let some out := published.word then
    let some local_ := actual.word | return false
    if out != local_ then
      unless i.action == .state .memoryLoad && actual.offset.any (fun p => out == .argument p) do return false
  if let some out := published.bytes then
    let some local_ := actual.bytes | return false
    let some start := actual.offset | return false
    unless admitsWords start out local_ do return false
  return true

/-- Independently validate the entry, every successor (including unknown
    jumps), and each operand that the consumer publishes without a residual. -/
def validates (b : Body) (rows : Array Rule) (states : Std.HashSet Point) : Bool :=
  rows.size == b.statements.size && states.contains (0,{}) && states.toList.all fun q =>
    q.1 < rows.size && (outgoing b q).all states.contains &&
    permits (b.atPC (UInt256.ofNat q.1)) q.2 (rows[q.1]?.getD {})

def Certified (b : Body) (rows : Array Rule) : Prop :=
  rows = #[] ∨ ∃ states, validates b rows states = true

/-- Enumerate type signatures, never calldata or storage contents. An
    incomplete search publishes no unconditional results. -/
def compile (b : Body) (fuel : Nat) : {rows : Array Rule // Certified b rows} := Id.run do
  let none_ : {rows : Array Rule // Certified b rows} := ⟨#[],Or.inl rfl⟩
  if b.statements.isEmpty then return none_
  let mut pending : List Point := [(0,{})]
  let mut seen := ({} : Std.HashSet Point).insert (0,{})
  let mut visitedPC := ({} : Std.HashSet Nat)
  for _ in [:fuel] do
    let q :: rest := pending | break
    pending := rest
    let (pc,s) := q
    let i := b.atPC (UInt256.ofNat pc)
    unless visitedPC.contains pc do
      if i != Instruction.lower b.fork (b.image.operationAt (UInt256.ofNat pc) b.fork) then return none_
      visitedPC := visitedPC.insert pc
    if s.stack.length > 96 then return none_
    if i.action matches .branch _ then
      if (s.stack[0]?.bind Word.number).isNone && b.image.targets.pcs.length > 128 then return none_
    for dst in outgoing b q do
      unless seen.contains dst do
        if seen.size ≥ fuel then return none_
        seen := seen.insert dst
        pending := dst :: pending
  if !pending.isEmpty then return none_
  let contexts := seen.toList
  let mut claims : Array (Option Rule) := Array.replicate b.statements.size none
  for (pc,s) in contexts do
    let i := b.atPC (UInt256.ofNat pc)
    let row := s.rule i
    claims := claims.modify pc fun prior => some ((prior.map (fun old =>
      Rule.join old row (i.action == .state .memoryLoad))).getD row)
  let rows := presentation b contexts claims
  if checked : validates b rows seen then return ⟨rows,Or.inr ⟨seen,checked⟩⟩
  return none_

structure Plan where
  source : ByteArray
  fork : Fork
  statements : Array Instruction
  rows : Array Rule
  checked : Certified ⟨Code.compile source,fork,statements⟩ rows
  deriving DecidableEq

instance : BEq Plan := ⟨fun a b => decide (a = b)⟩
instance : Repr Plan where reprPrec p n := reprPrec p.rows n

def Plan.build (b : Body) : Plan :=
  let checked := compile ⟨Code.compile b.image.source,b.fork,b.statements⟩ (min 48000 (12*b.statements.size+128))
  ⟨b.image.source,b.fork,b.statements,checked.val,checked.property⟩

def Plan.matchesBody (p : Plan) (b : Body) :=
  p.source == b.image.source && p.fork == b.fork && p.statements == b.statements

end Decompiler.MemoryValue
