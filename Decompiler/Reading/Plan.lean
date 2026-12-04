import Decompiler.Reading.Contexts
import Decompiler.Reading.Sharing

namespace Decompiler.Reading

structure Policy where
  perContext : Nat := 644
  copies : Nat := 4
  depth : Nat := 768

private structure Join where
  pc : Nat
  ticket : Nat
  context : Option Context
  listen : Bool := true

private structure Work where
  nodes : Array Occurrence := #[]
  visits : Std.HashMap Context Nat := {}
  frequency : Std.HashMap Nat Nat := {}
  covered : Std.HashSet Nat := {}
  completeAt : Std.HashMap Nat Nat := {}
  joins : Std.HashMap Nat KnownStack := {}
  usedLoops : Std.HashSet Nat := {}
  free : Array (List Binding) := #[]
  usedJoins : Std.HashSet Nat := {}
  ticket : Nat := 0
  requested : Std.HashSet Nat := {}
  queue : List Nat := []
  extra : Nat := 0
  contextual : Joins := {}
  suffixes : Std.HashMap (Nat × Option Nat) Nat := {}
  policy : Policy := {}

private def shared (pc : Nat) : StateM Work Route := do
  unless (← get).requested.contains pc do
    modify fun s => {s with requested := s.requested.insert pc, queue := pc::s.queue}
  return .label pc

private def arrive (j : Join) (stack : KnownStack) (local_ : Bool) : StateM Work Route := do
  modify fun s =>
    let common := match s.joins[j.ticket]? with
      | some prev => KnownStack.merge prev stack
      | none => stack
    {s with joins := s.joins.insert j.ticket common}
  if local_ then return .joined
  modify fun s => {s with usedJoins := s.usedJoins.insert j.ticket}
  return .leave j.ticket j.pc

private def place (src : Source) (pc : Nat) (stops : List Join) (path : Std.HashMap Context Nat)
    (known : KnownStack) (caller : Option Nat) (force : Bool) : Nat → StateM Work Route
  | fuel => do
    let stop := stops.head?
    for (j,index) in stops.zipIdx do
      if j.listen && pc == j.pc && j.context.all (· == context src pc known) then
        return ← arrive j known (index == 0)
    if pc == src.endPC then return .eof
    let some piece := src.pieces[pc]? | return ← shared pc
    let i := src.index.getD pc 0
    let endIx := src.index.getD piece.shownEnd i
    let size := endIx-i
    let key := context src pc known
    if let some binder := path[key]? then
      modify fun s => {s with usedLoops := s.usedLoops.insert binder}
      return .back binder pc
    let count := (← get).visits.getD key 0
    let frequency := (← get).frequency.getD pc 0
    let policy := (← get).policy
    if !force && (fuel == 0 || count ≥ policy.perContext ||
        (frequency > 0 && (← get).extra < size)) then return ← shared pc
    modify fun s => {s with
      visits := s.visits.insert key (count+1)
      frequency := s.frequency.insert pc (frequency+1)
      extra := s.extra-(if frequency == 0 then 0 else size)
      covered := Id.run do
        let mut seen := s.covered
        for j in [i:endIx] do seen := seen.insert j
        return seen}
    if let .island exits := piece.exit then
      for dest in exits do
        if src.pieces.contains dest then let _ ← shared dest
    let targets := dynamicCases src piece known caller
    let successors := piece.exit.arms targets
    let outer := stop.map (·.pc)
    let contextual := (← get).contextual
    let after := known.after pc piece.body
    let precise := contextual.normal[key]?
    let suggested := (← get).suffixes[(pc,outer)]?
    let preferred := suggested <|> precise.map Prod.fst <|> contextual.shared[key]?
    let branchJoin := (preferred <|> piece.join).filter fun j =>
      !(piece.exit matches .guard_ ..) && (stop.isNone || suggested.isSome) && successors.length > 1 && j != pc && !(stops.any (·.pc == j)) && src.pieces.contains j
    -- Compiler-generated internal calls push their continuation and jump to a
    -- remote body. End that body at the actual caller continuation before
    -- scheduling the caller again. The callee may halt or escape instead.
    let call := (piece.exit matches .fixed _) && src.labels.contains piece.endPC &&
      after.any (fun v => v.exactly == some piece.endPC) && !(stops.any (·.pc == piece.endPC)) && !successors.contains piece.endPC
    let join := if call then some piece.endPC else branchJoin
    let mut inner := stops
    let mut ticket := none
    if let some j := join then
      let id := (← get).ticket
      modify fun s => {s with ticket := id+1}
      inner := ⟨j,id,if call || suggested.isSome then none else precise.filter (·.1 == j),true⟩ :: stops
      ticket := some id
    let binder := (← get).ticket
    modify fun s => {s with ticket := binder+1}
    let active := path.insert key binder
    let mut arms := #[]
    let mut follow := none
    match _hf : fuel with
    | 0 =>
      for dest in successors do
        if (inner.head?.map (·.pc)) == some dest then arms := arms.push .joined
        else if dest == src.endPC then arms := arms.push .eof
        else arms := arms.push (← shared dest)
      if let some j := join then
        if (inner.head?.map (·.pc)) == some j && successors.contains j then follow := some (j,← shared j)
    | remaining+1 =>
      for (dest,i) in successors.zipIdx do
        let scope := if i == 1 && (piece.exit matches .guard_ ..) then inner.map (fun j => {j with listen := false}) else inner
        let r ← place src dest scope active after (if call then some piece.endPC else caller) false remaining
        arms := arms.push r
      if let some j := join then
        let facts := (← get).joins
        if let some stack := ticket.bind (fun id => facts[id]?) then
          let next ← place src j stops active stack caller false remaining
          follow := some (j,next)
    let id := (← get).nodes.size
    let binds := if (← get).usedLoops.contains binder then some binder else none
    let marked := (← get).usedJoins
    let joinBinder := ticket.filter marked.contains
    let occurrence := ⟨pc,outer,targets,arms.toList,follow,binds,join,joinBinder⟩
    let free := externalScopes occurrence (← get).free
    modify fun s => {s with
      nodes := s.nodes.push occurrence
      free := s.free.push free
      completeAt := if free.isEmpty && stop.isNone && !s.completeAt.contains pc then s.completeAt.insert pc id else s.completeAt}
    return .placed id
termination_by fuel => fuel
decreasing_by all_goals omega

private def construct (src : Source) : StateM Work Layout := do
  let depth := min (← get).policy.depth (src.ordered.size+1)
  let root ← place src src.start [] {} [] none true depth
  if let .placed id := root then modify fun w => {w with completeAt := w.completeAt.insert src.start id}
  let mut entries := #[]
  let mut anchors := #[]
  let mut i := 0
  -- Service referenced entries before creating roots for other legal source
  -- labels. An uncovered non-label span is kept once as actual EVM SSA.
  for _ in [:2*src.ordered.size+2] do
    if let pc::rest := (← get).queue then
      modify fun s => {s with queue := rest}
      if let some id := (← get).completeAt[pc]? then anchors := anchors.push (pc,id)
      else
        let r ← place src pc [] {} [] none true depth
        entries := entries.push (pc,r)
        if let .placed id := r then
          anchors := anchors.push (pc,id)
          modify fun w => {w with completeAt := w.completeAt.insert pc id}
    else
      let some pc := src.ordered[i]? | break
      i := i+1
      if src.labels.contains pc && !(← get).covered.contains (src.index.getD pc 0) then
        let r ← place src pc [] {} [] none true depth
        entries := entries.push (pc,r)
        if let .placed id := r then modify fun w => {w with completeAt := w.completeAt.insert pc id}
  let seen := (← get).covered
  let mut raw := #[]
  let mut begin_ := none
  for pc in src.ordered do
    if !seen.contains (src.index.getD pc 0) then
      if begin_.isNone then begin_ := some pc
    else if let some first := begin_ then
      raw := raw.push (first,pc)
      begin_ := none
  if let some first := begin_ then raw := raw.push (first,src.endPC)
  return ⟨(← get).nodes,root,entries,anchors,raw⟩

private def propose (src : Source) (initial : Work) : Option {l : Layout // l.check src = true} :=
  let plan := (construct src).run' initial
  if h : plan.check src then some ⟨plan,h⟩ else none

def layout? (src : Source) (policy : Policy := {}) : Option {l : Layout // l.check src = true} := do
  let joins := continuationJoins src
  let initial : Work := {extra := policy.copies*src.index.size+64, policy, contextual := joins}
  -- Start with graph reconvergence. Optional factoring must not swap named
  -- transfers for additional cross-scope breaks just to improve a count.
  let base ← propose src {initial with contextual := {normal := joins.normal}}
  let mut best := base
  let mut score := base.val.cost src
  let refinements := [sharedContinuations src base.val,commonBodies src base.val].filter (!·.isEmpty)
  let candidates := if joins.shared.isEmpty then refinements else {} :: refinements
  for suffixes in candidates do
    if let some alternative := propose src {initial with suffixes} then
      let cmp := alternative.val.cost src
      if cmp.improves score then
        best := alternative
        score := cmp
  return best

end Decompiler.Reading
