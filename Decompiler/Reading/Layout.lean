import Decompiler.Reading.Source

namespace Decompiler.Reading

inductive Route where
  | placed (id : Nat)
  | label (pc : Nat)
  | back (binder pc : Nat)
  | leave (binder pc : Nat)
  | joined
  | eof
  deriving BEq, DecidableEq, Inhabited, Repr

structure Occurrence where
  pc : Nat
  pending : Option Nat
  targets : List Nat := []
  arms : List Route := []
  follow : Option (Nat × Route) := none
  binder : Option Nat := none
  scope : Option Nat := none
  joinBinder : Option Nat := none
  deriving Inhabited, Repr

structure Layout where
  nodes : Array Occurrence
  root : Route
  entries : Array (Nat × Route)
  anchors : Array (Nat × Nat)
  raw : Array (Nat × Nat)
  deriving Inhabited

def Exit.arms (targets : List Nat) : Exit → List Nat
  | .halt | .island _ => []
  | .fall pc | .fixed pc => [pc]
  | .branch _ yes no | .guard_ _ yes no _ => [yes,no]
  | .table words defPC => words.toList.map (·.dest) ++ [defPC]
  | .openJump _ cond no _ => targets ++ (if cond then [no] else [])

/-- Actual successful source destination. Invalid taken operands are still
    checked by the ordinary EVM transfer; the no-branch arm never checks one. -/
def Exit.destination (test : Bool) (operand : Nat) : Exit → Option Nat
  | .halt => none
  | .island _ => some operand
  | .fall pc | .fixed pc => some pc
  | .branch _ yes no => some (if test then yes else no)
  | .guard_ _ yes no k => some (if test then (if k matches .literal _ then yes else operand) else no)
  | .table cs defPC => some ((selectWord cs.toList operand).getD defPC)
  | .openJump _ conditional no _ => some (if conditional && !test then no else operand)

def Route.address (arena : Array Occurrence) (eof : Nat) (pending : Option Nat) : Route → Option Nat
  | .placed id => arena[id]?.map (·.pc)
  | .label pc | .back _ pc | .leave _ pc => some pc
  | .joined => pending
  | .eof => some eof

def Occurrence.armStop (p : Occurrence) : Option Nat := p.scope <|> p.pending

/-- Check exactly the outgoing arms named by the source fragment, in source
    priority order, including switch defaults and untaken JUMPI edges. -/
def Occurrence.aligned (arena : Array Occurrence) (endPC : Nat) (out : Exit) (p : Occurrence) : Prop :=
  p.arms.map (Route.address arena endPC p.armStop) = (out.arms p.targets).map some

instance (arena : Array Occurrence) (endPC : Nat) (out : Exit) (p : Occurrence) :
    Decidable (p.aligned arena endPC out) := inferInstanceAs (Decidable (_ = _))

private def alignment (src : Source) (arena : Array Occurrence) (p : Occurrence) : Bool :=
  (src.pieces[p.pc]?).any fun s => decide (p.aligned arena src.endPC s.exit)

private def references (arena : Array Occurrence) (labels : Std.HashSet Nat)
    (owner : Nat) (pending : Option Nat) : Route → Bool
  | .placed id => id < owner && arena[id]?.any (·.pending == pending)
  | .label pc => labels.contains pc
  | .back .. | .leave .. => true
  | .joined => pending.isSome
  | .eof => true

private def checkedNode (src : Source) (arena : Array Occurrence) (labels : Std.HashSet Nat)
    (i : Nat) (p : Occurrence) : Bool := Id.run do
  let some s := src.pieces[p.pc]? | return false
  match s.exit with
  | .island exits =>
    if !p.targets.isEmpty || !exits.all (fun pc => !src.pieces.contains pc || labels.contains pc) then return false
  | .openJump .. => if !p.targets.all src.labels.contains then return false
  | _ => if !p.targets.isEmpty then return false
  if !p.arms.all (references arena labels i p.armStop) then return false
  if let some (dest,route) := p.follow then
    if p.scope != some dest then return false
    if route.address arena src.endPC p.pending != some dest then return false
    if !references arena labels i p.pending route then return false
  return true

inductive Binding where
  | loop (id : Nat)
  | join (id : Nat)
  deriving BEq, Hashable

/-- A join binds only the arms, whereas a loop binds both its arms and follow.
    A transferable source entry cannot depend on either outside its subtree. -/
def externalScopes (p : Occurrence) (previous : Array (List Binding)) : List Binding :=
  let free := fun r => match r with
    | .back binder _ => [Binding.loop binder]
    | .leave binder _ => [Binding.join binder]
    | .placed id => previous[id]?.getD []
    | _ => []
  let arms := p.arms.flatMap free
  let arms := arms.filter (fun k => (p.joinBinder.map Binding.join) != some k)
  let total := arms ++ (p.follow.toList.flatMap fun (_,r) => free r)
  total.eraseDups.filter fun k => (p.binder.map Binding.loop) != some k

def routeReturns (previous : Array Bool) : Route → Bool
  | .joined => true
  | .placed id => previous[id]?.getD true
  | _ => false

def Layout.normalReturns (l : Layout) : Array Bool :=
  l.nodes.foldl (fun done p =>
    let arms := p.arms.any (routeReturns done) || p.joinBinder.isSome
    done.push (arms && p.follow.all (fun (_,r) => routeReturns done r))) #[]

/-- Every inline occurrence has exactly one printed owner. Every named reference
    has a generic entry, and the printed occurrences cover the full source image. -/
private def ownership (src : Source) (l : Layout) : Bool := Id.run do
  let anchors := l.anchors.map (·.1)
  let labels := Std.HashSet.ofList anchors.toList
  if labels.size != anchors.size then return false
  for (pc,id) in l.anchors do
    let some n := l.nodes[id]? | return false
    if n.pc != pc || n.pending.isSome then return false
  let roots := #[(src.start,l.root)] ++ l.entries
  let rootPCs := Std.HashSet.ofList (roots.toList.map Prod.fst)
  if rootPCs.size != roots.size then return false
  let named := Std.HashMap.ofList l.anchors.toList
  let mut owners := Array.replicate l.nodes.size 0
  let mut reach := Array.replicate (src.ordered.size+1) 0
  let positions := Std.HashMap.ofList (src.ordered.toList.zipIdx ++ [(src.endPC,src.ordered.size)])
  for (pc,r) in roots do
    let .placed id := r | return false
    let some n := l.nodes[id]? | return false
    if n.pc != pc || n.pending.isSome || (named[pc]?).any (· != id) then return false
    owners := owners.modify id (·+1)
  let mut binders : Std.HashMap Binding Nat := {}
  let mut free := #[]
  for p in l.nodes do
    if let some binder := p.binder then
      if binders.contains (.loop binder) then return false
      binders := binders.insert (.loop binder) p.pc
    if let some binder := p.joinBinder then
      let some (pc,_) := p.follow | return false
      if binders.contains (.join binder) then return false
      binders := binders.insert (.join binder) pc
    free := free.push (externalScopes p free)
  for id in (l.anchors.map (·.2)) ++ (roots.filterMap (fun (_,r) => match r with | .placed id => some id | _ => none)) do
    if !(free[id]?.any List.isEmpty) then return false
  let mut returns := #[]
  for (p,i) in l.nodes.toList.zipIdx do
    if (src.pieces[p.pc]?).any (fun s => s.exit matches .guard_ ..) then
      if p.arms[1]?.any (routeReturns returns) then return false
    let normal := p.arms.any (routeReturns returns)
    if p.scope.isSome && normal && p.follow.isNone then return false
    let next := p.follow.all (fun (_,r) => routeReturns returns r)
    returns := returns.push ((normal || p.joinBinder.isSome) && next)
    if !checkedNode src l.nodes labels i p then return false
    let some s := src.pieces[p.pc]? | return false
    let some first := positions[p.pc]? | return false
    let some last := positions[s.shownEnd]? | return false
    reach := reach.modify first (max last)
    for r in p.arms ++ p.follow.toList.map (·.2) do
      if let .placed id := r then owners := owners.modify id (·+1)
      if let .back id pc := r then
        if binders[Binding.loop id]? != some pc then return false
      if let .leave id pc := r then
        if binders[Binding.join id]? != some pc then return false
  if !owners.all (· == 1) then return false
  let mut raw := Array.replicate src.ordered.size false
  for (firstPC,endPC) in l.raw do
    let some first := positions[firstPC]? | return false
    let some last := positions[endPC]? | return false
    if first ≥ last then return false
    for i in [first:last] do
      if raw[i]! || src.labels.contains src.ordered[i]! then return false
      raw := raw.set! i true
  let mut covered := 0
  for i in [:src.ordered.size] do
    covered := max covered reach[i]!
    if (covered > i) == raw[i]! then return false
  return true

def Layout.check (src : Source) (l : Layout) : Bool :=
  l.nodes.toList.all (alignment src l.nodes) && ownership src l

inductive Choice where
  | halted
  | arm (index : Nat)
  | source (operand : Nat)
  deriving DecidableEq, Repr

private def first (word : Nat) : List Nat → Nat
  | [] => 0
  | key::keys => if key == word then 0 else 1+first word keys

/-- The default of a taken dynamic jump is distinct from the untaken arm, even
    when the operand numerically equals the fallthrough PC in PUSH data or code. -/
def Exit.choose (targets : List Nat) (test : Bool) (word : Nat) : Exit → Choice
  | .halt => .halted
  | .island _ => .source word
  | .fall _ | .fixed _ => .arm 0
  | .branch .. => .arm (if test then 0 else 1)
  | .guard_ _ pass _ k =>
    if !test then .arm 1 else if !(k matches .literal _) && word != pass then .source word else .arm 0
  | .table words _ => .arm (first word (words.toList.map (·.literal.pushedValue)))
  | .openJump _ cond _ _ =>
    if cond && !test then .arm targets.length
    else if targets.contains word then .arm (first word targets) else .source word

/-- Once the physical operand equals this occurrence's one target, only the
    matched arm (or the JUMPI fallthrough) can be selected. -/
theorem Exit.singleton_hit (pc fall d : Nat) (cond test : Bool) (info : DispatchInfo) :
    (Exit.openJump pc cond fall info).choose [d] test d =
      (if cond && !test then .arm 1 else .arm 0) := by
  cases cond <;> cases test <;> simp [Exit.choose,first]

private theorem first_table (cs : List WordCase) (d w : Nat) :
    (cs.map (·.dest) ++ [d])[first w (cs.map (·.literal.pushedValue))]? =
      some ((selectWord cs w).getD d) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c.literal.pushedValue = w <;>
      simp [first,selectWord_cons,h,Nat.one_add,ih]

private theorem first_hit (keys tail : List Nat) (w : Nat) (mem : w ∈ keys) :
    (keys ++ tail)[first w keys]? = some w := by
  induction keys with
  | nil => simp at mem
  | cons a rest ih =>
    by_cases h : a = w
    · simp [first,h]
    · have h' := ih (List.mem_cons.mp mem |>.resolve_left (Ne.symm h))
      simpa [first,h,Nat.one_add] using h'

private def Choice.resolve (arms : List (Option Nat)) : Choice → Option Nat
  | .arm i => arms[i]?.join
  | .source w => some w
  | .halted => none

theorem Exit.choose_sound (out : Exit) (targets : List Nat) (test : Bool) (word : Nat) :
    (out.choose targets test word).resolve ((out.arms targets).map some) = out.destination test word := by
  cases out with
  | halt | island | fall | fixed => rfl
  | branch => cases test <;> rfl
  | guard_ _ yes _ k =>
    cases k <;> cases test <;> by_cases eq : word = yes <;>
      simp [choose,arms,destination,Choice.resolve,eq]
  | table cs d =>
    simp only [choose,arms,destination,Choice.resolve,List.getElem?_map,first_table,Option.map_some,Option.join_some]
  | openJump _ cond no _ =>
    by_cases fall : (cond && !test) = true
    · have hc : cond = true := by cases cond <;> simp_all
      subst cond
      simp [choose,arms,destination,Choice.resolve,fall]
    · by_cases mem : word ∈ targets
      · simp only [choose,ite_eq_right fall, List.contains_iff_mem.mpr mem,ite_true,Choice.resolve,arms,
          List.getElem?_map,first_hit _ _ _ mem,Option.map_some,Option.join_some,destination]
      · simp [choose,destination,Choice.resolve,fall,mem]

def Occurrence.resume (arena : Array Occurrence) (endPC : Nat) (p : Occurrence)
    (out : Exit) (test : Bool) (word : Nat) : Option Nat :=
  (out.choose p.targets test word).resolve (p.arms.map (Route.address arena endPC p.armStop))

theorem Layout.resume_sound {src : Source} {l : Layout} (ok : l.check src = true)
    {p : Occurrence} (placed : p ∈ l.nodes.toList) {s : Piece} (atSource : src.pieces[p.pc]? = some s)
    (test : Bool) (word : Nat) :
    p.resume l.nodes src.endPC s.exit test word = s.exit.destination test word := by
  simp only [Layout.check, Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.1 p placed
  have agree : p.aligned l.nodes src.endPC s.exit := by simpa [alignment,atSource] using h
  unfold Occurrence.resume
  rw [agree]
  exact Exit.choose_sound _ _ _ _

end Decompiler.Reading
