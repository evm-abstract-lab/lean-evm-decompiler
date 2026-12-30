import Decompiler.Analysis.ParallelAll
import Decompiler.Proof.ValueSummary
import Decompiler.IR.MemorySources
import Std.Data.HashSet.Lemmas

namespace Decompiler.MemoryValue
open EvmSemantics IR Flow

private def common (off : Nat) (a b : Operand) := if a == b then a else .argument off

private def Window.join (a b : Window) : Window :=
  ⟨if a.offset == b.offset then a.offset else none, if a.size == b.size then a.size else none⟩

private def Window.permits (actual claim : Window) : Bool :=
  (claim.offset.isNone || claim.offset == actual.offset) && (claim.size.isNone || claim.size == actual.size)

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
  let call := do
    let l ← a.call
    let r ← b.call
    return ⟨Window.join l.input r.input,Window.join l.output r.output⟩
  return {word,bytes,offset,size,call,stored := if a.stored == b.stored then a.stored else none}

/-- Residual byte consumers keep their input live. MSIZE observes the extent
    of every write. A call reads only its input, including an empty window. -/
private def readWindow (i : Instruction) (rule : Rule) : Option Window :=
  match i.action with
  | .state .memoryLoad => if rule.word.isSome then none else some {}
  | .hash | .log _ | .system .RETURN | .system .REVERT => if rule.bytes.isSome then none else some {}
  | .system .CALL | .system .CALLCODE | .system .STATICCALL | .system .DELEGATECALL =>
    let w := (rule.call.map (·.input)).getD {}
    if w.size == some 0 then none else some (if w.offset.isSome then w else {})
  | .state .memorySize | .state .memoryCopy | .system .CREATE | .system .CREATE2 => some {}
  | _ => none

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
      | .environment .EXTCODECOPY | .environment .RETURNDATACOPY => return false
      | .system _ => unless (rows[pred]!.getD {}).call.any (fun w => w.output.disjoint offset 32) do return false
      | _ => pure ()
      unless seen.contains pred do
        seen := seen.insert pred
        work := pred :: work
  return work.isEmpty

/-- The executable always retains stores and metering. Omit a store from the
    reading view only if no successor can observe its bytes through a residual
    consumer. Scalar arguments remain explicit on their producing edges. -/
private def presentation (b : Body) (parents : Array (List Nat)) (rows : Array (Option Rule)) :
    Except Nat (Array Rule) := Id.run do
  let n := rows.size
  let sources := storeUses b (fun pc => rows[pc]?.join.getD {})
  let rows := rows.mapIdx fun pc claim => claim.map fun r =>
    let local_ := sources[pc]!
    let visible := fun op (site : Option Nat) => match op with
      | .argument p => site.isSome || namedAt b rows parents pc p
      | _ => true
    let word := r.word.filter (visible · local_.word)
    let bytes := r.bytes.filter fun ops => ops.zipIdx.all fun (op,k) => visible op (local_.bytes[k]?.join)
    {r with
      word, bytes, wordSource := word.bind (fun _ => local_.word)
      byteSources := if bytes.isSome then local_.bytes else []}
  let mut todo := []
  let mut live : Array (Option Window) := Array.replicate n none
  let mut needs := Array.replicate n ([] : List Nat)
  let mut arguments := []
  for pc in [:n] do
    let some rule := rows[pc]! | continue
    let i := b.atPC (UInt256.ofNat pc)
    if let some w := readWindow i rule then
      live := live.set! pc (some w)
      todo := pc :: todo
    let params := (rule.word.filter (fun _ => rule.wordSource.isNone)).toList ++
      ((rule.bytes.getD []).zipIdx.filterMap fun (op,k) => if (rule.byteSources[k]?.join).isNone then some op else none)
    for operand in params do
      if let .argument off := operand then
        unless needs[pc]!.contains off do
          needs := needs.modify pc (off :: ·)
          arguments := (pc,off) :: arguments
  -- Each PC is enqueued at most twice: one window, then all bytes if
  -- distinct demands meet. Unknown calls retain the original byte semantics.
  for _ in [:2*n] do
    let x :: tail := todo | break
    todo := tail
    let w := live[x]!
    for pred in parents[x]! do
      let old := live[pred]!
      if old != w && old != some {} then
        live := live.set! pred (if old.isNone then w else some {})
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
  if !arguments.isEmpty then return .error arguments.length
  return .ok <| rows.mapIdx fun pc r =>
    let r := r.getD {}
    let observed := live[pc]!.any (fun w => !(r.offset.any (fun p => w.disjoint p 32)))
    {r with
      parameters := needs[pc]!.mergeSort
      internalStore := rows[pc]!.isSome && (b.atPC (UInt256.ofNat pc)).action == .state .memoryStore &&
        !observed && !bound.contains pc}

/-- An omitted rule makes no claim. An incoming scalar argument requires a
    complete reaching definition in *every* context, including unknown values. -/
def permits (i : Instruction) (s : Shape) (published : Rule) : Bool := Id.run do
  if published.word.isNone && published.bytes.isNone && published.offset.isNone &&
      published.size.isNone && published.stored.isNone && published.call.isNone then return true
  let actual := s.rule i
  if let some p := published.offset then unless actual.offset == some p do return false
  if let some n := published.size then unless actual.size == some n do return false
  if let some c := published.call then
    let some windows := actual.call | return false
    unless Window.permits windows.input c.input && Window.permits windows.output c.output do return false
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
def validateWith (check : List Point → (Point → Bool) → Bool)
    (b : Body) (rows : Array Rule) (states : Std.HashSet Point) : Bool :=
  (rows.size == b.statements.size && validStoreUses b rows) && states.contains (0,{}) && check states.toList fun entry =>
    let span := walk b entry spanFuel
    (span.points.all fun q => q.1 < rows.size &&
      permits (b.atPC (UInt256.ofNat q.1)) q.2 (rows[q.1]?.getD {})) &&
    (outgoing b span.last).all states.contains

def validates := validateWith List.all

/-- Replay directly into the existing row and successor checks. Holding the
    entire span alive would retain each intermediate frame and reconstruct
    its point list on every uncached validation. -/
private def replay (b : Body) (rows : Array Rule) (states : Std.HashSet Point)
    (entry : Point) (fuel : Nat) : Bool :=
  (entry.1 < rows.size && permits (b.atPC (UInt256.ofNat entry.1)) entry.2
    (rows[entry.1]?.getD {})) &&
  match fuel with
  | 0 => (outgoing b entry).all states.contains
  | n+1 => match linearNext b entry with
    | none => (outgoing b entry).all states.contains
    | some d => replay b rows states d n

private theorem replay_eq (b : Body) (rows : Array Rule) (states : Std.HashSet Point)
    (entry : Point) (fuel : Nat) :
    replay b rows states entry fuel =
      let span := walk b entry fuel
      (span.points.all fun q => q.1 < rows.size &&
        permits (b.atPC (UInt256.ofNat q.1)) q.2 (rows[q.1]?.getD {})) &&
      (outgoing b span.last).all states.contains := by
  induction fuel generalizing entry with
  | zero => simp only [replay,walk,Span.points,List.nil_append,List.all_cons,List.all_nil,Bool.and_true]
  | succ n ih =>
    cases found : linearNext b entry <;>
      simp only [replay,walk,found,Span.points,List.nil_append,List.cons_append,List.all_cons,
        List.all_nil,Bool.and_true,ih,Bool.and_assoc]

private def rowsOK (b : Body) (rows : Array Rule) (span : Span) : Bool :=
  span.points.all fun q => q.1 < rows.size &&
    permits (b.atPC (UInt256.ofNat q.1)) q.2 (rows[q.1]?.getD {})

private def entryOK (b : Body) (rows : Array Rule) (states : Std.HashSet Point)
    (entry : Point) : Bool :=
  let span := walk b entry spanFuel
  rowsOK b rows span && (outgoing b span.last).all states.contains

private theorem rowsOK_tail (b : Body) (rows : Array Rule) (q : Point) (tail : List Atom)
    (independent : (walk b q spanFuel tail.length).independent b) :
    rowsOK b rows (walk b (attach q tail) spanFuel) =
      rowsOK b rows (walk b q spanFuel tail.length) := by
  rw [Proof.ValueSummary.walk_tail b q tail spanFuel independent]
  let span := walk b q spanFuel tail.length
  have points :
      (Span.mk (span.interior.map (attach · tail)) (attach span.last tail)).points =
        span.points.map (attach · tail) := by simp [Span.points]
  change rowsOK b rows ⟨span.interior.map (attach · tail),attach span.last tail⟩ = rowsOK b rows span
  unfold rowsOK
  rw [points,List.all_map,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro inside
  have depth := of_decide_eq_true (List.all_eq_true.mp independent p inside)
  have equal : (attach p tail).2.rule (b.atPC (UInt256.ofNat p.1)) =
      p.2.rule (b.atPC (UInt256.ofNat p.1)) :=
    Proof.ValueSummary.rule_tail _ p.2 tail depth
  simp only [Function.comp_def,attach] at equal ⊢
  simp only [permits,equal]

/-- Validation owns its table. A proof about collection would not justify a
    lookup here. The body, the published rules, the entire demanded prefix,
    cells, entry PC and exact residual height index each checked result. -/
private structure CheckedSpan (b : Body) (rows : Array Rule) (key : Point × Nat) where
  accepted : Bool
  terminal : Nat
  exits : List Point
  correct : ∀ tail : List Atom, tail.length = key.2 → ∀ states : Std.HashSet Point,
    (accepted && exits.all fun dst =>
      states.contains (attach dst (edgeTail b terminal dst.1 tail))) =
        entryOK b rows states (attach key.1 tail)

@[inline] private def checkSpan (b : Body) (rows : Array Rule) (q : Point) (n : Nat)
    (ok : (walk b q spanFuel n).independent b) : CheckedSpan b rows (q,n) :=
  let span := walk b q spanFuel n
  ⟨rowsOK b rows span,span.last.1,outgoing b span.last n,by
    intro tail len states
    change tail.length = n at len
    subst n
    simp only [entryOK,rowsOK_tail b rows q tail ok,
      Proof.ValueSummary.exits_exact b q tail spanFuel ok,List.all_map,Function.comp_def]
    rfl⟩

private structure ReplayMemo (b : Body) (rows : Array Rule) where
  depths : Std.HashMap Nat Nat := {}
  checked : Std.DHashMap (Point × Nat) (CheckedSpan b rows) := {}

/-- Check every full incoming frame. The speculative prefix is reusable only
    when every instruction reads within it. On a miss, verify the prefix
    independently and replay the full frame if the prefix depends on the tail.
    Each hit checks every successor with this caller's own words, including the
    ordinary back-edge widening proved by ValueSummary.exits_exact. -/
private def checkEntry (b : Body) (rows : Array Rule) (states : Std.HashSet Point)
    (entry : Point) (memo : ReplayMemo b rows) :
    {v : Bool // v = entryOK b rows states entry} × ReplayMemo b rows :=
  let (depth,memo) := match memo.depths[entry.1]? with
    | some d => (d,memo)
    | none =>
      let d := spanDemand b entry.1
      (d,{memo with depths := memo.depths.insert entry.1 d})
  let tail := entry.2.stack.drop depth
  let full : Unit → {v : Bool // v = entryOK b rows states entry} × ReplayMemo b rows := fun _ =>
    (⟨replay b rows states entry spanFuel,replay_eq b rows states entry spanFuel⟩,memo)
  if tail.isEmpty then full () else
  let q : Point := (entry.1,{entry.2 with stack := entry.2.stack.take depth})
  let key := (q,tail.length)
  let use := fun (summary : CheckedSpan b rows key) =>
    (⟨summary.accepted && summary.exits.all fun dst =>
        states.contains (attach dst (edgeTail b summary.terminal dst.1 tail)),by
      have same : attach q tail = entry := by simp [q,tail,attach]
      exact (summary.correct tail rfl states).trans (congrArg (entryOK b rows states) same)⟩ :
      {v : Bool // v = entryOK b rows states entry})
  match memo.checked.get? key with
  | some summary => (use summary,memo)
  | none =>
    if ok : (walk b q spanFuel tail.length).independent b then
      let summary := checkSpan b rows q tail.length ok
      -- Large indirect fan-outs must still pass all checks. Retain at
      -- most the two exits of an ordinary conditional per cached span.
      if summary.exits matches _ :: _ :: _ :: _ then (use summary,memo) else
        let checked := if memo.checked.size ≥ 16384 then {} else memo.checked
        (use summary,{memo with checked := checked.insert key summary})
    else full ()

private def checkEntries (b : Body) (rows : Array Rule) (states : Std.HashSet Point)
    (memo : ReplayMemo b rows) : List Point → Bool
  | [] => true
  | entry :: rest =>
    let (answer,next) := checkEntry b rows states entry memo
    answer.val && checkEntries b rows states next rest

private theorem checkEntries_eq (b : Body) (rows : Array Rule) (states : Std.HashSet Point)
    (memo : ReplayMemo b rows) (entries : List Point) :
    checkEntries b rows states memo entries = entries.all (entryOK b rows states) := by
  induction entries generalizing memo with
  | nil => rfl
  | cons entry rest ih =>
    simp only [checkEntries,List.all_cons,ih,(checkEntry b rows states entry memo).1.property]

/-- Collection supplies only a scheduling hint. With little prefix sharing,
    use parallel, streaming checks. With heavy sharing, use a single local
    validation table. Neither path trusts the collection cache. -/
private def validateSelected (b : Body) (rows : Array Rule) (states : Std.HashSet Point)
    (hits : Nat) : Bool :=
  (rows.size == b.statements.size && validStoreUses b rows) && states.contains (0,{}) &&
    if 2*hits ≤ states.size then
      Analysis.ParallelAll.all states.toList (fun entry => replay b rows states entry spanFuel)
    else checkEntries b rows states {} states.toList

/-- Exact agreement with the independent validator, even for a wrong
    scheduling hint and arbitrary candidate tables and incoming frames. -/
theorem validateSelected_eq (b : Body) (rows : Array Rule) (states : Std.HashSet Point)
    (hits : Nat) : validateSelected b rows states hits = validates b rows states := by
  unfold validateSelected
  split <;> simp only [validates,validateWith,Analysis.ParallelAll.all_eq,
    checkEntries_eq,replay_eq] <;> rfl

def Certified (b : Body) (rows : Array Rule) : Prop :=
  rows = #[] ∨ ∃ states, validates b rows states = true

inductive Status where
  | complete
  | contextLimit (pc : Nat)
  | stackLimit (pc height limit : Nat)
  | targetLimit (pc targets limit : Nat)
  | argumentLimit (remaining : Nat)
  | templateMismatch (pc : Nat)
  | certificateRejected
  deriving DecidableEq, Repr, Inhabited

/-- Worklist counts refer to exact span entries. Visits counts point-local
    evaluations during collection. The independent verifier replays the spans. -/
structure Report where
  status : Status
  processed : Nat
  discovered : Nat
  sites : Nat
  budget : Nat
  visits : Nat
  summaryHits : Nat
  deriving DecidableEq, Repr, Inhabited

structure Analysis (b : Body) where
  table : {rows : Array Rule // Certified b rows}
  report : Report

private def noRules (b : Body) (report : Report) : Analysis b := ⟨⟨#[],Or.inl rfl⟩,report⟩

private def addParent (parents : Array (List Nat)) (src dst : Nat) : Array (List Nat) :=
  if parents[dst]!.contains src then parents else parents.modify dst (src :: ·)

private def canClaim (i : Instruction) : Bool :=
  i.action matches .expression _ | .state .memoryLoad | .state .memoryStore |
    .hash | .log _ | .system .RETURN | .system .REVERT | .system .CALL | .system .CALLCODE |
    .system .DELEGATECALL | .system .STATICCALL

def defaultBudget (b : Body) := min 384000 (20*b.statements.size+128)

/-- Delay the large allocation until boundary contexts outnumber physical
    statement slots. The original budget remains the sole admission limit. -/
private def reserveSeen (b : Body) (budget : Nat) (seen : Std.HashSet Point) : Std.HashSet Point :=
  if seen.size == b.statements.size+1 && seen.size < min budget (defaultBudget b) then
    (Std.HashSet.emptyWithCapacity (min budget (defaultBudget b))).insertMany seen.toList
  else seen

private theorem reserveSeen_equiv (b : Body) (budget : Nat) (seen : Std.HashSet Point) :
    Std.HashSet.Equiv (reserveSeen b budget seen) seen := by
  unfold reserveSeen
  split
  · apply Std.HashSet.equiv_iff_forall_mem_iff.mpr
    intro q
    simp [Std.HashSet.mem_insertMany_list]
  · exact .refl _

/-- Rehashing preserves every complete frame, the reported state count and
    the independent validator, irrespective of hash bucket enumeration. -/
theorem reserveSeen_exact (b : Body) (budget : Nat) (seen : Std.HashSet Point) (rows : Array Rule) :
    (reserveSeen b budget seen).size = seen.size ∧
    (∀ q, (reserveSeen b budget seen).contains q = seen.contains q) ∧
    validates b rows (reserveSeen b budget seen) = validates b rows seen := by
  have eq := reserveSeen_equiv b budget seen
  refine ⟨eq.size_eq,fun _ => eq.contains_eq,?_⟩
  have member := Std.HashSet.equiv_iff_forall_mem_iff.mp eq
  rw [Bool.eq_iff_iff]
  simp only [validates,validateWith,Bool.and_eq_true,List.all_eq_true,
    Std.HashSet.mem_toList,Std.HashSet.contains_iff_mem,member]

/-- Expand a linear run at a time. Every exact incoming stack and memory
    signature at a boundary is kept. Rules inside the span are collected too. -/
def analyze (b : Body) (budget : Nat) : Analysis b := Id.run do
  if b.statements.isEmpty then return noRules b ⟨.complete,0,0,0,budget,0,0⟩
  if budget == 0 then return noRules b ⟨.contextLimit 0,0,0,0,budget,0,0⟩
  let mut pending : List Point := [(0,{})]
  let mut seen := ({} : Std.HashSet Point).insert (0,{})
  let n := b.statements.size
  let mut claims : Array (Option Rule) := Array.replicate n none
  let mut parents := Array.replicate n ([] : List Nat)
  let mut sites := 0
  let mut visits := 0
  let mut hits := 0
  let mut cache : SummaryCache := {}
  let maxDepth := 96
  let maxTargets := 128
  let targets := b.image.targets.pcs.length
  for processed in [:budget] do
    let entry :: rest := pending | break
    pending := rest
    let (batch,nextCache) := cache.expand b entry
    cache := nextCache
    if batch.fresh.isEmpty then hits := hits+1
    let mut prev := none
    for (pc,s) in batch.fresh do
      visits := visits+1
      if let some from_ := prev then parents := addParent parents from_ pc
      prev := some pc
      let i := b.atPC (UInt256.ofNat pc)
      let old := claims[pc]!
      if old.isNone then
        sites := sites+1
        if i != Instruction.lower b.fork (b.image.operationAt (UInt256.ofNat pc) b.fork) then
          return noRules b ⟨.templateMismatch pc,processed,seen.size,sites,budget,visits,hits⟩
      let height := s.stack.length + batch.extra
      if height > maxDepth then
        return noRules b ⟨.stackLimit pc height maxDepth,processed,seen.size,sites,budget,visits,hits⟩
      if i.action matches .branch _ then
        if (s.stack[0]?.bind Word.number).isNone && targets > maxTargets then
          return noRules b ⟨.targetLimit pc targets maxTargets,processed,seen.size,sites,budget,visits,hits⟩
      if canClaim i then
        let row := s.rule i
        if let some prior := old then
          if prior != row then claims := claims.set! pc (some (Rule.join prior row (i.action == .state .memoryLoad)))
        else claims := claims.set! pc (some row)
      else if old.isNone then claims := claims.set! pc (some {})
    for dst in outgoing b batch.terminal do
      parents := addParent parents batch.terminal.1 dst.1
      -- At the limit an existing edge is still valid. Never allocate
      -- an additional context just to discover a budget refusal.
      if seen.size ≥ budget then
        if seen.contains dst then continue
        return noRules b ⟨.contextLimit batch.terminal.1,processed,seen.size,sites,budget,visits,hits⟩
      let (known,more) := seen.containsThenInsert dst
      seen := more
      unless known do
        seen := reserveSeen b budget seen
        pending := dst :: pending
  if let (pc,_) :: _ := pending then
    return noRules b ⟨.contextLimit pc,budget,seen.size,sites,budget,visits,hits⟩
  let report : Report := ⟨.complete,seen.size,seen.size,sites,budget,visits,hits⟩
  match presentation b parents claims with
  | .error remaining => return noRules b {report with status := .argumentLimit remaining}
  | .ok rows =>
    if checked : validateSelected b rows seen hits then
      return ⟨⟨rows,Or.inr ⟨seen,(validateSelected_eq b rows seen hits).symm.trans checked⟩⟩,report⟩
    return noRules b {report with status := .certificateRejected}

def compile (b : Body) (fuel : Nat) : {rows : Array Rule // Certified b rows} :=
  (analyze b fuel).table

structure Plan where
  source : ByteArray
  fork : Fork
  statements : Array Instruction
  rows : Array Rule
  checked : Certified ⟨Code.compile source,fork,statements⟩ rows
  deriving DecidableEq

instance : BEq Plan := ⟨fun a b => decide (a = b)⟩
instance : Repr Plan where reprPrec p n := reprPrec p.rows n

def Plan.withReport (b : Body) (contextLimit : Option Nat := none) : Plan × Report :=
  let result := analyze ⟨Code.compile b.image.source,b.fork,b.statements⟩ (contextLimit.getD (defaultBudget b))
  (⟨b.image.source,b.fork,b.statements,result.table.val,result.table.property⟩,result.report)

def Plan.build (b : Body) : Plan := (Plan.withReport b).1

def Plan.matchesBody (p : Plan) (b : Body) :=
  p.source == b.image.source && p.fork == b.fork && p.statements == b.statements

end Decompiler.MemoryValue
