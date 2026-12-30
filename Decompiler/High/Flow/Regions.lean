import Decompiler.High.Flow.Engine
import Decompiler.High.Flow.MultiEntry

namespace Decompiler.High.Flow.Routes
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

def origins {α : Type} (info : α → Sites) : Dispatch α → Sites
  | .body a => info a
  | .branch _ yes no =>
    let s := origins info yes
    let t := origins info no
    ⟨.choice s.tree t.tree,s.count+t.count,s.returns || t.returns,s.breaks || t.breaks,s.grouped+t.grouped⟩

/-- Concatenate sorted groups with one threshold comparison per group.
    At most one group needs its internal equality tests. This bounds
    indentation as well as the number of tests for a distant label. -/
private def gather {α : Type} (tag : α → UInt256) (a : α) (rest : List α) : Dispatch α :=
  match rest with
  | [] => .body a
  | b::tail => .branch (.eq (tag a)) (.body a) (gather tag b tail)
termination_by structural rest

def menu? {α : Type} (tag : α → UInt256) (items : List α) : Option (Dispatch α) := do
  let n := items.length
  let size := if n ≤ 64 then 8 else if n ≤ 256 then 16 else if n ≤ 1024 then 32 else 48
  let mut todo := items.mergeSort (fun a b => tag a ≤ tag b)
  let mut chunks := []
  for _ in [:n] do
    let first::rest := todo | break
    chunks := (tag first,gather tag first (rest.take (size-1)))::chunks
    todo := rest.drop (size-1)
  let (key,last)::before := chunks | none
  let mut root := last
  let mut pivot := key
  for (base,chunk) in before do
    root := .branch (.lt pivot) chunk root
    pivot := base
  return root

/-- Keep the outgoing aliases until all destination layouts have
    stabilized. A block can reach the same destination with different
    values on different paths. All of them constrain what may be kept. -/
structure Sends where
  targets : List Nat := []
  arrivals : List (Nat × List Arg) := []
  deriving Inhabited

def Sends.add (s : Sends) (id : Nat) (args : List Arg) : Sends :=
  ⟨if s.targets.contains id then s.targets else id::s.targets,(id,args)::s.arrivals⟩

private def common {g : Group} (index : Std.HashMap Nat {r : Route // r ∈ g.entries})
    (height : Nat) (s : Sends) : Nat := Id.run do
  let mut count := height
  for (id,args) in s.arrivals do
    if count == 0 then break
    let some r := index[id]? | return 0
    let mut same := 0
    for a in r.val.ordered args do
      if a.binding != some (same+1) then break
      same := same+1
      if same == count then break
    count := same
  return count

/-- A route builder may specialize a local proof. It must still return
    the actual checked block at the requested PC, operands and port. -/
abbrev Walk (src : ByteArray) :=
  (p : Option Port) → (pc : UInt256) → (slots : List Arg) → Nat → Nat →
    Attempt (Block src pc slots p)

def ordinary {src} (graph : SourceInfo src) : Walk src :=
  fun p pc slots fresh left => compileAt graph {} p [] pc slots fresh left

private def branch {src} (walk : Walk src) (g : Group) (r : Route)
    (targets : List {t : Route // t ∈ g.entries}) (keep left : Nat) :
    Attempt (Code src g r × Sites) := do
  let fresh := 2*(g.width+1)
  let via (w : Window g) : Attempt (Option (Code src g r × Sites)) := do
    let t ← walk (some w.port) (r.pc+1) (parameters r) fresh left
    unless t.sites.returns do return none
    -- The expression supplying the local tuple is the first child
    -- of the transfer. The following parallel copy has no source row.
    let info := {t.sites with tree := .shared t.sites.tree .returnedWords}
    return some (.dispatch w (t.region.frame _),info)
  -- A new group may choose a more specific matching route during the
  -- checked walk. On disagreement try the full local transfer.
  if keep > 0 then
    if let some w := Window.select targets keep then
      if let .ok (some arm) ← tried (via w) then return arm
  if let some w := Window.select targets then
    if let some arm ← via w then return arm
  let t ← walk none (r.pc+1) (parameters r) fresh left
  return (.terminal (t.region.frame _),t.sites)

/-- Check the whole family, including entry payments, before using it.
    Every arm incurs work and output cost, also on an exceptional path. -/
def buildWith {src} (walk : Walk src) (g : Group) (neighbors : Array Sends) (budget : Nat) :
    Attempt (Block src 0 []) := do
  let p := some g.port
  let first ← walk p 0 [] 0 budget
  unless first.sites.returns do throw {pc := 0,reason := "no route from entry"}
  let mut left := budget-first.sites.weight
  let mut rev : List (Arm src g × Sites) := []
  let index := g.entries.attach.foldl (fun m r => m.insert r.val.tag.toNat r)
    ({} : Std.HashMap Nat {r : Route // r ∈ g.entries})
  for r in g.entries do
    if site : Dispatcher.Valid src r.pc .JUMPDEST none then
      let sends := neighbors[r.tag.toNat]?.getD {}
      let proposed := sends.targets.reverse.filterMap (fun i => index[i]?)
      let keep := common index (Route.arity r.fixed) sends
      let (code,sites) ← branch walk g r proposed keep left
      let row := sourceRow src r.pc .JUMPDEST
      let kept := match code with | .dispatch w _ => some w.keep | .terminal _ => none
      let info := {sites with
        tree := .routed row r.tag.toNat kept sites.tree
        count := sites.count+1}
      if info.weight > left then throw {pc := r.pc.toNat,reason := "checked region size limit"}
      left := left - info.weight
      rev := (⟨r,site,code⟩,info)::rev
    else throw {pc := r.pc.toNat,reason := "invalid route label"}
  let some tree := menu? (fun pair => pair.1.entry.tag) rev |
    throw {pc := 0,reason := "no reachable interface"}
  let arms := tree.map Prod.fst
  if full : ∀ r ∈ g.entries, (arms.pick r.tag).entry = r then
    let second := origins Prod.snd tree
    let program := connect (Menu.distinct arms full) first.region
    let all := first.sites.shared second
    return ⟨program,{all with tree := .multiEntry first.sites.tree second.tree,returns := false}⟩
  else throw {pc := 0,reason := "incomplete set of regions"}

def build {src} (graph : SourceInfo src) (g : Group) (neighbors : Array Sends) (budget : Nat) :
    Attempt (Block src 0 []) :=
  buildWith (ordinary graph) g neighbors budget

end Decompiler.High.Flow.Routes
