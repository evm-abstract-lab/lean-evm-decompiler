import Decompiler.Analysis.ParallelAll
import Decompiler.Memory.Range
import Decompiler.IR.Body
import Std.Data.HashMap

namespace Decompiler.MemoryRangeFlow
open EvmSemantics IR MemoryRange

/-- A byte window records bounds for its start and length. Window ends use
    natural arithmetic: a memory access does not wrap at the word modulus. -/
structure Window where
  start : Range := Range.top
  size : Range := Range.top
  deriving BEq, DecidableEq, Repr, Inhabited

def Window.disjoint (a b : Window) : Bool :=
  a.start.disjoint a.size.hi b.start b.size.hi

/-- The public per-instruction summary is a must-summary over all admitted
    contexts. An empty source list means no unconditional forwarding claim. -/
structure Row where
  offset : Option Nat := none
  size : Option Nat := none
  range : Range := Range.top
  storedRange : Range := Range.top
  sources : List Nat := []
  reads : List Window := []
  writes : List Window := []
  deriving BEq, DecidableEq, Repr, Inhabited

inductive TestKind where
  | less | equal
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

structure Test where
  kind : TestKind
  left : Option Nat
  right : Option Nat
  leftRange : Range
  rightRange : Range
  negated : Bool := false
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

/-- Identities name equal live values within one abstract state, not source
    PCs. Every produced value gets a fresh identity. Successor states rename
    existing identity classes by their first live position, so loop phi slots
    keep a usable identity even when their incoming producers differ.
    Equal numeric ranges alone never establish an identity. -/
structure Value where
  range : Range := Range.top
  origin : Option Nat := none
  test : Option Test := none
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

structure Cell where
  offset : Nat
  value : Value
  sources : List Nat
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

structure State where
  stack : List Value := []
  cells : List Cell := []
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

private def exact? (r : Range) : Option Nat := if r.lo == r.hi then some r.lo else none
private def valueAt (s : State) (i : Nat) := s.stack[i]?.getD {}
private def rangeAt (s : State) (i : Nat) := (valueAt s i).range
private def cellAt (s : State) (p : Nat) := s.cells.find? (·.offset == p)

/-- Rename proven equality classes simultaneously. Unknown values receive
    distinct names, even when their numeric ranges are equal. Predicate sides
    that have no surviving value lose their identity; they must never attach
    to a newly produced value that happens to occupy the same stack position.
    Cells participate only through an already established value identity. -/
def State.normalize (s : State) : State := Id.run do
  let values := s.stack ++ s.cells.map (·.value)
  let mut names : Std.HashMap Nat Nat := {}
  for (v,k) in values.zipIdx do
    if let some old := v.origin then
      unless names.contains old do names := names.insert old k
  let rename := fun (v : Value) (k : Nat) =>
    {v with
      origin := some ((v.origin.bind (names[·]?)).getD k)
      test := v.test.map fun t =>
        {t with left := t.left.bind (names[·]?), right := t.right.bind (names[·]?)}}
  return {
    stack := s.stack.zipIdx.map fun (v,k) => rename v k
    cells := s.cells.zipIdx.map fun (c,k) =>
      {c with value := rename c.value (s.stack.length+k)}}

/-- Straight-line code needs no alpha-renaming, but a consumed operand must
    stop being a live equality target. Skip all rebuilding when no predicates
    survive; otherwise prune only their references, preserving value names. -/
private def State.prune (s : State) : State := Id.run do
  if !(s.stack.any (·.test.isSome)) && !(s.cells.any (·.value.test.isSome)) then return s
  let add := fun (set : Std.HashSet Nat) (v : Value) =>
    v.origin.map (set.insert ·) |>.getD set
  let live := s.cells.foldl (fun set c => add set c.value) (s.stack.foldl add {})
  let prune := fun (v : Value) => {v with test := v.test.map fun t =>
    {t with left := t.left.filter live.contains, right := t.right.filter live.contains}}
  return {stack := s.stack.map prune, cells := s.cells.map fun c => {c with value := prune c.value}}

/-- Freshness includes saved predicate sides. Normally normalization has
    already removed dead sides, but transfer itself does not require that
    precondition and must remain safe for independently supplied states. -/
private def State.fresh (s : State) : Nat :=
  let bound := fun (n : Nat) (v : Value) =>
    let n := max n (v.origin.getD 0)
    v.test.map (fun t => max n (max (t.left.getD 0) (t.right.getD 0))) |>.getD n
  1 + s.cells.foldl (fun n c => bound n c.value) (s.stack.foldl bound 0)

private def scalarRange (f : Scalar) (args : List Value) : Range := Id.run do
  let values := args.map (·.range)
  if let some ns := values.mapM exact? then
    let xs := ns.map UInt256.ofNat
    match f,xs with
    | .unary op,[a] => return Range.exact (op.apply a).toNat
    | .binary op,[a,b] => return Range.exact (op.apply a b).toNat
    | .ternary op,[a,b,c] => return Range.exact (op.apply a b c).toNat
    | _,_ => pure ()
  match f,values with
  | .binary .add,[a,b] => return a.add b
  | .binary .sub,[a,b] => return a.sub b
  | .binary .mul,[a,b] => return a.mul b
  | .binary .div,[a,b] => return a.div b
  | .binary .lt,[a,b] => return a.lt b
  | .binary .gt,[a,b] => return b.lt a
  | .binary .eq,[a,b] => return a.eq b
  | .binary .and,[a,b] => return a.land b
  | .binary .byte,_ => return ⟨0,255⟩
  | .binary .slt,_ | .binary .sgt,_ => return Range.boolean
  | .unary .isZero,[a] => return a.isZero
  | .unary .leadingZeros,_ => return ⟨0,256⟩
  | _,_ => return Range.top

private def comparison (f : Scalar) (args : List Value) : Option Test :=
  match f,args with
  | .binary .lt,[a,b] => some ⟨.less,a.origin,b.origin,a.range,b.range,false⟩
  | .binary .gt,[a,b] => some ⟨.less,b.origin,a.origin,b.range,a.range,false⟩
  | .binary .eq,[a,b] => some ⟨.equal,a.origin,b.origin,a.range,b.range,false⟩
  | .unary .isZero,[a] =>
    if let some t := a.test then some {t with negated := !t.negated}
    else some ⟨.equal,a.origin,none,a.range,Range.exact 0,false⟩
  | _,_ => none

private def result (b : Body) (pc : Nat) (s : State) (i : Instruction) : Value :=
  let args := s.stack.take i.required
  let basic : Value := {origin := some s.fresh}
  match i.action with
  | .constant n => {basic with range := Range.exact n.toNat}
  | .expression f => {basic with range := scalarRange f args, test := comparison f args}
  | .state .memoryLoad =>
    match (exact? (rangeAt s 0)).bind (cellAt s) with
    | some c => {basic with range := c.value.range}
    | none => basic
  | .state .sourcePC => {basic with range := Range.exact (UInt256.ofNat pc).toNat}
  | .environment .CODESIZE => {basic with range := Range.exact (UInt256.ofNat b.image.source.size).toNat}
  | _ => basic

private def window (s : State) (start length : Nat) : Window := ⟨rangeAt s start,rangeAt s length⟩
private def fixedWindow (s : State) (start width : Nat) : Window := ⟨rangeAt s start,Range.exact width⟩

/-- Effects include all byte consumers, not only MLOAD. An unknown length
    remains an arbitrary word length, never a guessed finite candidate. -/
def observe (s : State) (i : Instruction) : Row := Id.run do
  let mut reads := []
  let mut writes := []
  match i.action with
  | .state .memoryLoad => reads := [fixedWindow s 0 32]
  | .state .memoryStore => writes := [fixedWindow s 0 32]
  | .state .memoryByte => writes := [fixedWindow s 0 1]
  | .state .memoryCopy => reads := [window s 1 2]; writes := [window s 0 2]
  | .hash | .log _ | .system .RETURN | .system .REVERT => reads := [window s 0 1]
  | .environment .CALLDATACOPY | .environment .CODECOPY | .environment .RETURNDATACOPY =>
    writes := [window s 0 2]
  | .environment .EXTCODECOPY => writes := [window s 1 3]
  | .system .CALL | .system .CALLCODE => reads := [window s 3 4]; writes := [window s 5 6]
  | .system .DELEGATECALL | .system .STATICCALL => reads := [window s 2 3]; writes := [window s 4 5]
  | .system .CREATE | .system .CREATE2 => reads := [window s 1 2]
  | .state .memorySize =>
    -- A word offset plus a word length can extend beyond the word modulus.
    -- MSIZE observes that extent too, not just byte addresses below 2^256.
    reads := [⟨Range.exact 0,Range.exact (2*UInt256.size+32)⟩]
  | _ => pure ()
  let range := (reads.head? <|> writes.head?).map (·.start) |>.getD Range.top
  let size := (reads.head? <|> writes.head?).bind (fun w => exact? w.size)
  let sources := if i.action == .state .memoryLoad then
    ((exact? (rangeAt s 0)).bind (cellAt s)).map (·.sources) |>.getD [] else []
  return {offset := exact? range, size, range, storedRange := rangeAt s 1, sources, reads, writes}

/-- Cell invalidation only observes a write window. In particular, arithmetic
    and stack instructions keep the original list without visiting the cells. -/
private def writeWindow (s : State) : Action → Option Window
  | .state .memoryStore => some (fixedWindow s 0 32)
  | .state .memoryByte => some (fixedWindow s 0 1)
  | .state .memoryCopy | .environment .CALLDATACOPY | .environment .CODECOPY
  | .environment .RETURNDATACOPY => some (window s 0 2)
  | .environment .EXTCODECOPY => some (window s 1 3)
  | .system .CALL | .system .CALLCODE => some (window s 5 6)
  | .system .DELEGATECALL | .system .STATICCALL => some (window s 4 5)
  | _ => none

private theorem writeWindow_eq (s : State) (i : Instruction) :
    (writeWindow s i.action).toList = (observe s i).writes := by
  cases act : i.action <;> simp only [observe,act,writeWindow] <;> try rfl
  case state op => cases op <;> rfl
  case environment op => cases op <;> rfl
  case system op => cases op <;> rfl

private def retainedCells (s : State) (i : Instruction) : List Cell :=
  match writeWindow s i.action with
  | none => s.cells
  | some w => s.cells.filter fun c => w.disjoint ⟨Range.exact c.offset,Range.exact 32⟩

private theorem retainedCells_eq (s : State) (i : Instruction) :
    retainedCells s i = s.cells.filter fun c =>
      (observe s i).writes.all fun w => w.disjoint ⟨Range.exact c.offset,Range.exact 32⟩ := by
  rw [← writeWindow_eq]
  cases h : writeWindow s i.action <;> simp [retainedCells,h]
  exact (List.filter_eq_self.mpr (by simp)).symm

private def nextCells (s : State) (pc : Nat) (i : Instruction) : List Cell := Id.run do
  let mut kept := retainedCells s i
  if i.action == .state .memoryStore then
    -- A repeated writing PC gives a new dynamic definition. Do not offer an
    -- older cell under the same printed source name at another address.
    kept := kept.filter fun c => !c.sources.contains pc
    if let some p := exact? (rangeAt s 0) then
      kept := (⟨p,{valueAt s 1 with test := none},[pc]⟩ :: kept).take 32
  return kept

/-- The production transfer keeps exactly the old ordered cells and source
    lists, including repeated offsets and repeated stores at the same PC. -/
theorem nextCells_eq_reference (s : State) (pc : Nat) (i : Instruction) :
    nextCells s pc i = (Id.run do
      let effects := observe s i
      let mut kept := s.cells.filter fun c =>
        effects.writes.all fun w => w.disjoint ⟨Range.exact c.offset,Range.exact 32⟩
      if i.action == .state .memoryStore then
        kept := kept.filter fun c => !c.sources.contains pc
        if let some p := exact? (rangeAt s 0) then
          kept := (⟨p,{valueAt s 1 with test := none},[pc]⟩ :: kept).take 32
      return kept) := by
  simp only [nextCells,retainedCells_eq]

def transfer (b : Body) (pc : Nat) (s : State) : State :=
  let i := b.atPC (UInt256.ofNat pc)
  let port := i.specialize s.stack
  let cells := nextCells s pc i
  match i.action with
  | .checkpoint _ => ⟨port.parallel.getD [],cells⟩
  | _ =>
    let state : State := ⟨port.remaining,cells⟩
    if i.produced == 1 then
      {state with stack := result b pc s i :: state.stack}
    else state

private def refineValue (id : Option Nat) (bound : Range) (v : Value) : Value :=
  if id.isSome && v.origin == id then {v with range := v.range.meet bound} else v

private def State.refine (s : State) (id : Option Nat) (bound : Range) : State :=
  {stack := s.stack.map (refineValue id bound)
   cells := s.cells.map fun c => {c with value := refineValue id bound c.value}}

private def assume (s : State) (condition : Value) (yes : Bool) : Option State := do
  if yes then guard (condition.range.hi != 0) else guard (condition.range.accepts 0)
  let mut state := s
  if let some t := condition.test then
    let taken := yes != t.negated
    let (left,right) := match t.kind with
      | .less => if taken then t.leftRange.refineLt t.rightRange else
        let (r,l) := t.rightRange.refineLe t.leftRange
        (l,r)
      | .equal => if taken then
          let both := t.leftRange.meet t.rightRange
          (both,both)
        else (t.leftRange,t.rightRange)
    guard (!left.isEmpty && !right.isEmpty)
    state := (state.refine t.left left).refine t.right right
  guard (state.stack.all (fun v => !v.range.isEmpty))
  return state

abbrev Point := Nat × State

/-- Successful local control successors. Unknown jumps cover every legal
    destination; gas and exceptional execution can only remove successors. -/
def outgoing (b : Body) (q : Point) : List Point := Id.run do
  let (pc,s) := q
  let i := b.atPC (UInt256.ofNat pc)
  if s.stack.length < i.required || s.stack.length-i.required+i.produced > 1024 then return []
  let next := ((UInt256.ofNat pc)+UInt256.ofNat i.span).toNat
  let after := transfer b pc s
  let inside := fun (p : Nat) (state : State) =>
    if p < b.statements.size then
      -- Only control-entry points need stable phi names. Renaming every
      -- straight-line successor adds allocation without strengthening facts.
      [(p,if b.image.targets.accepts p then state.normalize else state.prune)]
    else []
  match i.action with
  | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT
  | .system .SELFDESTRUCT | .system .INVALID => return []
  | .branch conditional =>
    let targets := match exact? (rangeAt s 0) with
      | some n => if b.image.targets.accepts n then [n] else []
      | none => b.image.targets.pcs
    if !conditional then return targets.flatMap (fun p => inside p after)
    let cond := valueAt s 1
    let falls := (assume after cond false).map (inside next) |>.getD []
    let taken := (assume after cond true).map (fun st => targets.flatMap (fun p => inside p st)) |>.getD []
    return falls ++ taken
  | _ => return inside next after

private def mergeSources (a b : List Nat) : List Nat :=
  if a.isEmpty || b.isEmpty then [] else
  let all := (a++b).eraseDups.mergeSort
  if all.length ≤ 8 then all else []

/-- A merged equality class is an intersection: two output positions are
    equal only if their incoming values are equal on both paths. Looking only
    at one path, or treating two absent identities as equal, is unsound. -/
private abbrev JointNames := Std.HashMap (Nat × Nat) Nat

private def jointName (names : JointNames) (a b : Option Nat) : Option Nat := do
  let x ← a
  let y ← b
  names[(x,y)]?

private def Test.join (names : JointNames) (a b : Test) (wide : Bool)
    (thresholds : List Nat) : Option Test :=
  if a.kind == b.kind && a.negated == b.negated then
    -- Predicates retain captured numeric facts too. Widen these on the same
    -- back edge as ordinary values, otherwise an ascending chain can bypass
    -- widening through a saved test and be reintroduced by branch refinement.
    some {a with
      left := jointName names a.left b.left
      right := jointName names a.right b.right
      leftRange := if wide then a.leftRange.widen thresholds b.leftRange else a.leftRange.join b.leftRange
      rightRange := if wide then a.rightRange.widen thresholds b.rightRange else a.rightRange.join b.rightRange}
  else none

private def Value.join (names : JointNames) (index : Nat) (a b : Value)
    (wide : Bool) (thresholds : List Nat) : Value :=
  {range := if wide then a.range.widen thresholds b.range else a.range.join b.range
   origin := some ((jointName names a.origin b.origin).getD index)
   test := do (← a.test).join names (← b.test) wide thresholds}

/-- Range joins preserve a stable name for each phi value. Names are local:
    alias classes and saved predicates are rebuilt from both incoming states,
    never inherited merely because a numeric name happens to match. -/
def State.join (a b : State) (wide : Bool) (thresholds : List Nat) : State := Id.run do
  let stack := a.stack.zip b.stack
  let cells := a.cells.filterMap fun x => do
    let y ← b.cells.find? (·.offset == x.offset)
    return (x,y)
  let values := stack ++ cells.map fun (x,y) => (x.value,y.value)
  let mut names : JointNames := {}
  for ((x,y),k) in values.zipIdx do
    if let (some i,some j) := (x.origin,y.origin) then
      unless names.contains (i,j) do names := names.insert (i,j) k
  return {
    stack := stack.zipIdx.map fun ((x,y),k) => x.join names k y wide thresholds
    cells := cells.zipIdx.map fun ((x,y),k) =>
      ⟨x.offset,x.value.join names (stack.length+k) y.value wide thresholds,mergeSources x.sources y.sources⟩}

private def Test.subset (rename : Std.HashMap Nat Nat) (a b : Test) : Bool :=
  a.kind == b.kind && a.negated == b.negated &&
    b.left.all (fun n => a.left == rename[n]?) &&
    b.right.all (fun n => a.right == rename[n]?) &&
    a.leftRange.subset b.leftRange && a.rightRange.subset b.rightRange

private def Value.subset (rename : Std.HashMap Nat Nat) (a b : Value) : Bool :=
  a.range.subset b.range &&
    (b.test.isNone || a.test.any (fun x => b.test.any (x.subset rename ·)))

/-- The common straight-line case keeps exactly the same identity names.
    This sufficient check avoids building an alpha-renaming map for every
    unchanged successor during scheduling and independent closure checking. -/
private def Value.sameNamesSubset (a b : Value) : Bool :=
  (b.origin.isNone || a.origin == b.origin) && a.range.subset b.range &&
    (b.test.isNone || a.test.any fun x => b.test.any fun y =>
      x.kind == y.kind && x.negated == y.negated &&
      (y.left.isNone || x.left == y.left) && (y.right.isNone || x.right == y.right) &&
      x.leftRange.subset y.leftRange && x.rightRange.subset y.rightRange)

private def sameStack : List Value → List Value → Bool
  | [],[] => true
  | a::as,b::bs => a.sameNamesSubset b && sameStack as bs
  | _,_ => false

private def State.sameNamesSubset (a b : State) : Bool :=
  sameStack a.stack b.stack && b.cells.all fun y =>
    (a.cells.find? (·.offset == y.offset)).any fun x =>
      x.value.sameNamesSubset y.value &&
      (y.sources.isEmpty || (!x.sources.isEmpty && x.sources.all y.sources.contains))

/-- Identity numbers are alpha-renamable. Every equality required by the
    target must hold in the incoming state, but extra incoming equalities are
    allowed. Requiring equal numeric names would lose a phi's identity when
    an alias present on one incoming path is absent on another.
    Missing cells remain unknown; reaching sources still cover every path. -/
def State.subset (a b : State) : Bool := Id.run do
  if a.sameNamesSubset b then return true
  if a.stack.length != b.stack.length then return false
  let mut cellValues := []
  for y in b.cells do
    let some x := a.cells.find? (·.offset == y.offset) | return false
    unless y.sources.isEmpty || (!x.sources.isEmpty && x.sources.all y.sources.contains) do
      return false
    cellValues := (x.value,y.value) :: cellValues
  let values := a.stack.zip b.stack ++ cellValues
  let mut rename : Std.HashMap Nat Nat := {}
  for (x,y) in values do
    if let some target := y.origin then
      let some incoming := x.origin | return false
      if let some prior := rename[target]? then
        if prior != incoming then return false
      else rename := rename.insert target incoming
  return values.all fun (x,y) => x.subset rename y

structure Context where
  height : Nat
  continuations : List (Nat × Nat)
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

abbrev Key := Nat × Context

@[inline] private def continuationAt (b : Body) (v : Value) (depth : Nat) : Option (Nat × Nat) := do
  let pc ← exact? v.range
  guard (b.image.targets.accepts pc)
  return (depth,pc)

/-- The depth carried to the end is the full height. Only continuation
    occurrences enter the accumulator, including repeated target values. -/
private def scanContext (b : Body) : List Value → Nat → List (Nat × Nat) → Context
  | [],depth,found => ⟨depth,found.reverse⟩
  | v::rest,depth,found =>
    let next := match continuationAt b v depth with
      | some target => target :: found
      | none => found
    scanContext b rest (depth+1) next

private theorem scanContext_eq (b : Body) (stack : List Value) (depth : Nat) (found : List (Nat × Nat)) :
    scanContext b stack depth found =
      ⟨depth+stack.length,found.reverse ++ (stack.zipIdx depth).filterMap fun (v,k) => continuationAt b v k⟩ := by
  induction stack generalizing depth found with
  | nil => simp [scanContext]
  | cons v rest ih =>
    cases h : continuationAt b v depth <;>
      simp [scanContext,h,ih,List.append_assoc,Nat.add_left_comm,Nat.add_comm]

def key (b : Body) (q : Point) : Key := (q.1,scanContext b q.2.stack 0 [])

/-- Both the complete height and the ordered (depth, target) pairs match the
    historical key for arbitrary stacks, including unnormalized states. -/
theorem key_eq_reference (b : Body) (q : Point) :
    key b q = (q.1,⟨q.2.stack.length,q.2.stack.zipIdx.filterMap fun (v,k) => do
      let p ← exact? v.range
      guard (b.image.targets.accepts p)
      return (k,p)⟩) := by
  simp [key,scanContext_eq,continuationAt]

abbrev Certificate := Std.HashMap Key State

private def validRange (r : Range) : Bool := r.lo ≤ r.hi && r.hi < UInt256.size

private def validValue (size : Nat) (v : Value) : Bool :=
  validRange v.range && (v.origin.all (· < size)) && v.test.all fun t =>
    validRange t.leftRange && validRange t.rightRange &&
    t.left.all (· < size) && t.right.all (· < size)

private def validState (b : Body) (s : State) : Bool :=
  -- A simple path between JUMPDESTs produces at most one fresh value per
  -- source byte. Entry normalization and joins use at most 128 live names.
  let identities := b.statements.size+128
  s.stack.all (validValue identities) && s.cells.all fun c =>
    c.offset < UInt256.size && validValue identities c.value &&
    c.sources.all (fun pc => pc < b.statements.size &&
      (b.atPC (UInt256.ofNat pc)).action == .state .memoryStore)

/-- Recheck the whole fixed point independently of scheduling and widening.
    No claims are exposed for a partial search or an unclosed successor. -/
def validateWith (check : List (Key × State) → ((Key × State) → Bool) → Bool)
    (b : Body) (states : Certificate) : Bool :=
  b.statements == (Body.compile b.image b.fork).statements &&
  (states[key b (0,{})]?).any (fun s => ({} : State).subset s) &&
  check states.toList fun (k,s) =>
    k.1 < b.statements.size && k.1 < UInt256.size && validState b s &&
    key b (k.1,s) == k && s.stack.length ≤ 96 &&
    (outgoing b (k.1,s)).all fun q => (states[key b q]?).any (q.2.subset ·)

def validates := validateWith List.all

private theorem parallel_validates (b : Body) (states : Certificate) :
    validateWith Analysis.ParallelAll.all b states = validates b states := by
  simp [validates,validateWith]

inductive Visit (b : Body) : Point → Prop
  | entry : Visit b (0,{})
  | step {q d} : Visit b q → d ∈ outgoing b q → Visit b d

private def Window.join (a b : Window) : Window := ⟨a.start.join b.start,a.size.join b.size⟩

private def Row.join (a b : Row) : Row :=
  {offset := if a.offset == b.offset then a.offset else none
   size := if a.size == b.size then a.size else none
   range := a.range.join b.range
   storedRange := a.storedRange.join b.storedRange
   sources := mergeSources a.sources b.sources
   reads := (a.reads.zip b.reads).map fun (x,y) => x.join y
   writes := (a.writes.zip b.writes).map fun (x,y) => x.join y}

def summaries (b : Body) (states : Certificate) : Array Row × Array (List Nat) := Id.run do
  let mut rows : Array (Option Row) := Array.replicate b.statements.size none
  let mut edges := Array.replicate b.statements.size ([] : List Nat)
  for (k,s) in states.toList do
    let pc := k.1
    let row := observe s (b.atPC (UInt256.ofNat pc))
    rows := rows.setIfInBounds pc (some ((rows[pc]?.join).map (·.join row) |>.getD row))
    let destinations := (outgoing b (pc,s)).map Prod.fst
    edges := edges.modify pc fun old => ((old ++ destinations).eraseDups).mergeSort
  return (rows.map (·.getD {}),edges)

structure Plan where
  source : ByteArray
  fork : Fork
  statements : Array Instruction
  states : Certificate
  checked : validates ⟨Code.compile source,fork,statements⟩ states = true
  /-- The checked fixed point is summarized once. The equality prevents a
      cached row from describing a different set of admitted states. -/
  summary : Array Row × Array (List Nat)
  summarized : summary = summaries ⟨Code.compile source,fork,statements⟩ states

def Plan.matchesBody (p : Plan) (b : Body) : Bool :=
  p.source == b.image.source && p.fork == b.fork && p.statements == b.statements

def Plan.body (p : Plan) : Body := ⟨Code.compile p.source,p.fork,p.statements⟩

/-- These are certificate-closure statements. They deliberately do not claim
    that the final printed strings have an independently defined semantics. -/
theorem Plan.entry (p : Plan) :
    ∃ s, p.states[key p.body (0,{})]? = some s ∧ ({} : State).subset s = true := by
  have valid := p.checked
  simp only [validates,validateWith,Bool.and_eq_true,List.all_eq_true] at valid
  have h := valid.1.2
  change (p.states[key p.body (0,{})]?).any (fun s => ({} : State).subset s) = true at h
  cases hs : p.states[key p.body (0,{})]? with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s,rfl,?_⟩
    simpa only [hs,Option.any_some] using h

theorem Plan.closed (p : Plan) {k : Key} {s : State}
    (member : (k,s) ∈ p.states.toList) {q : Point} (edge : q ∈ outgoing p.body (k.1,s)) :
    ∃ next, p.states[key p.body q]? = some next ∧ q.2.subset next = true := by
  have valid := p.checked
  simp only [validates,validateWith,Bool.and_eq_true,List.all_eq_true] at valid
  have h := (valid.2 (k,s) member).2 q edge
  change (p.states[key p.body q]?).any (q.2.subset ·) = true at h
  cases hs : p.states[key p.body q]? with
  | none => simp [hs] at h
  | some next =>
    refine ⟨next,rfl,?_⟩
    simpa only [hs,Option.any_some] using h

def Plan.rows (p : Plan) : Array Row := p.summary.1
def Plan.edges (p : Plan) : Array (List Nat) := p.summary.2

/-- Source-bound produced range before joining different contexts. This
    uses the same transfer result as the public joined range table. -/
def resultRangeAt (body : Body) (pc : Nat) (state : State) : Option Range := do
  let instruction := body.atPC (UInt256.ofNat pc)
  guard (instruction.produced == 1 && state.stack.length ≥ instruction.required)
  return (result body pc state instruction).range

/-- Export bounds for actual produced words. Equality-class `origin` numbers
    are deliberately not exported: normalization renames them at control
    entries. Joining every admitted context makes a source result bound usable
    by the cooperating byte domain, including repeated executions of a PC.
    This is a projection of this certificate; it does not replace its original
    transfer equations or silently strengthen `Plan.closed`. -/
def Plan.resultRanges (p : Plan) : Std.HashMap Nat Range := Id.run do
  -- `body` rebuilds the decoded source index. It is immutable for this
  -- certificate, so construct it once rather than once per admitted state.
  let body := p.body
  let mut results := {}
  for (key,state) in p.states.toList do
    let pc := key.1
    let instruction := body.atPC (UInt256.ofNat pc)
    if instruction.produced != 1 || state.stack.length < instruction.required then continue
    let range := (result body pc state instruction).range
    results := results.insert pc ((results[pc]?).map (·.join range) |>.getD range)
  return results

/-- Sharing the immutable decoded body changes neither the admitted source
    states nor the joined range at any produced word. The right side is the
    original per-state projection; their equality is definitional. -/
theorem Plan.resultRanges_eq_sourceProjection (p : Plan) :
    p.resultRanges = (Id.run do
      let mut results := {}
      for (key,state) in p.states.toList do
        let pc := key.1
        let instruction := p.body.atPC (UInt256.ofNat pc)
        if instruction.produced != 1 || state.stack.length < instruction.required then continue
        let range := (result p.body pc state instruction).range
        results := results.insert pc ((results[pc]?).map (·.join range) |>.getD range)
      return results) := by
  rfl

inductive Status where
  | complete | budget | stackLimit | rejected
  deriving BEq, DecidableEq, Repr, Inhabited

structure Report where
  status : Status
  visits : Nat
  contexts : Nat
  /-- MLOAD sites with complete reaching-write information. This is a
      reading-analysis count, not a count of eliminated runtime loads. -/
  linkedLoads : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Widening landmarks are local to one control context and fixed when its
    first changing back edge is joined. A loop may use its saved interval or
    comparison bound, including a nearby word boundary. Unrelated exact
    stack values (return labels, selectors, addresses) are not landmarks:
    they otherwise turn a growing pointer into a walk through the contract.

    Do not resample this table on later visits: adding each new induction
    value would defeat widening. The endpoints are scheduling hints only;
    `Range.widen_contains` covers both inputs for every choice of landmarks. -/
private def thresholds (s : State) : List Nat := Id.run do
  let mut bounds := [0,1,32,UInt256.size-1]
  let values := s.stack ++ s.cells.map (·.value)
  for v in values do
    let ranges := v.range :: (v.test.toList.flatMap fun t => [t.leftRange,t.rightRange])
    for r in ranges do
      if r.lo == r.hi && v.test.isNone then continue
      for n in [r.lo,r.hi] do
        bounds := n :: bounds
        -- A 32-byte copy advances past the last admissible start. Retaining
        -- that boundary avoids widening a bounded allocator to word-top.
        if n+32 < UInt256.size then bounds := (n+32) :: bounds
  return (Std.HashSet.ofList bounds).toList.mergeSort

def analyze (b : Body) (budget : Nat := 200000) : Option Plan × Report := Id.run do
  let fixed : Body := ⟨Code.compile b.image.source,b.fork,b.statements⟩
  if fixed.statements.isEmpty then return (none,⟨.complete,0,0,0⟩)
  if fixed.statements != (Body.compile fixed.image fixed.fork).statements then
    return (none,⟨.rejected,0,0,0⟩)
  let first := key fixed (0,{})
  let mut states : Certificate := ({} : Certificate).insert first {}
  let mut pending := [first]
  let mut queued := ({} : Std.HashSet Key).insert first
  let mut landmarks : Std.HashMap Key (List Nat) := {}
  let mut visits := 0
  for _ in [:budget] do
    let k :: rest := pending | break
    pending := rest
    queued := queued.erase k
    let s := states[k]!
    visits := visits+1
    if s.stack.length > 96 then return (none,⟨.stackLimit,visits,states.size,0⟩)
    for q in outgoing fixed (k.1,s) do
      let dest := key fixed q
      let mut joined := q.2
      if let some prior := states[dest]? then
        -- Covered incoming states add no constraint. Avoid rebuilding the
        -- same stack, cells and source lists at unchanged merge points.
        if q.2.subset prior then continue
        let wide := q.1 ≤ k.1
        -- Straight-line points need no widening table. Freeze the table
        -- only when a changing back edge first needs it, then reuse it.
        if wide && !(landmarks.contains dest) then
          landmarks := landmarks.insert dest (thresholds prior)
        joined := prior.join q.2 wide (landmarks.getD dest [])
      if states[dest]? != some joined then
        states := states.insert dest joined
        unless queued.contains dest do
          pending := dest :: pending
          queued := queued.insert dest
  if !pending.isEmpty then return (none,⟨.budget,visits,states.size,0⟩)
  if valid : validateWith Analysis.ParallelAll.all fixed states then
    have h : validates fixed states = true := (parallel_validates fixed states).symm.trans valid
    let summary := summaries fixed states
    let plan : Plan := ⟨b.image.source,b.fork,b.statements,states,h,summary,rfl⟩
    let linked := plan.rows.foldl (fun n r => n + (!r.sources.isEmpty).toNat) 0
    return (some plan,⟨.complete,visits,states.size,linked⟩)
  return (none,⟨.rejected,visits,states.size,0⟩)

end Decompiler.MemoryRangeFlow
