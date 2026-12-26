import Decompiler.High.Flow.Engine
import Decompiler.High.Flow.MultiEntry

namespace Decompiler.High.Flow.Routes
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

private def origins {α : Type} (info : α → Sites) : Dispatch α → Sites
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

private def menu? {α : Type} (tag : α → UInt256) (items : List α) : Option (Dispatch α) := do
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

private def branch {src} (graph : SourceInfo src) (g : Group) (r : Route)
    (targets : List {t : Route // t ∈ g.entries}) (left : Nat) :
    Attempt (Code src g r × Sites) := do
  let fresh := 2*(g.width+1)
  if let some w := Window.select targets then
    let t ← compileAt graph {} (some w.port) [] (r.pc+1) (parameters r) fresh left
    if t.sites.returns then
      -- The expression supplying the local tuple is the first child
      -- of the transfer. The following parallel copy has no source row.
      let info := {t.sites with tree := .shared t.sites.tree .returnedWords}
      return (.dispatch w t.region,info)
  let t ← compileAt graph {} none [] (r.pc+1) (parameters r) fresh left
  return (.terminal t.region,t.sites)

/-- Check the whole family, including entry payments, before using it.
    Every arm incurs work and output cost, also on an exceptional path. -/
def build {src} (graph : SourceInfo src) (g : Group) (neighbors : Array (List Nat)) (budget : Nat) :
    Attempt (Block src 0 []) := do
  let p := some g.port
  let first ← compileAt graph {} p [] 0 [] 0 budget
  unless first.sites.returns do throw {pc := 0,reason := "no route from entry"}
  let mut left := budget-first.sites.weight
  let mut rev : List (Arm src g × Sites) := []
  let index := g.entries.attach.foldl (fun m r => m.insert r.val.tag.toNat r)
    ({} : Std.HashMap Nat {r : Route // r ∈ g.entries})
  for r in g.entries do
    if site : Dispatcher.Valid src r.pc .JUMPDEST none then
      let proposed := (neighbors[r.tag.toNat]?.getD []).filterMap (fun i => index[i]?)
      let (code,sites) ← branch graph g r proposed left
      let row := sourceRow src r.pc .JUMPDEST
      let onward := match code with | .dispatch .. => true | .terminal _ => false
      let info := {sites with
        tree := .routed row r.tag.toNat onward sites.tree
        count := sites.count+1}
      left := left - info.weight
      rev := (⟨r,site,code⟩,info)::rev
    else throw {pc := r.pc.toNat,reason := "invalid route label"}
  let some tree := menu? (fun pair => pair.1.entry.tag) rev |
    throw {pc := 0,reason := "no reachable interface"}
  let arms := tree.map Prod.fst
  if full : ∀ r ∈ g.entries, (arms.pick r.tag).entry = r then
    let second := origins Prod.snd tree
    let program := connect ⟨arms,full⟩ first.region
    let all := first.sites.shared second
    return ⟨program,{all with tree := .multiEntry first.sites.tree second.tree,returns := false}⟩
  else throw {pc := 0,reason := "incomplete set of regions"}

end Decompiler.High.Flow.Routes
