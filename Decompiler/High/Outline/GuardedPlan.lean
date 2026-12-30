import Decompiler.High.Outline.Search
import Decompiler.High.Outline.GuardedShare

/-!
Combine existing choices with the two error families around them.
Require all occurrences of all three declarations to be accounted
for and at least twelve calls per decision. Recheck the full bodies
at every use, with the original plan available on any failure.
-/
namespace Decompiler.High.Outline.Guarded
open EvmLang EvmLang.High Occurrences

private structure Triple where
  first : Use
  selection : Use
  last : Use
  code : Expr × List (Option Nat) × Expr × Expr

private def adjacent? (log : Log) (plan : Plan) (first : Use) : Option Triple := do
  guard (first.first > 0 && first.form == .payload)
  let .message _ (some code) ← (log[first.first]?.join).bind (·.guarded) | none
  let choice ← plan.sites[first.first + first.count]?
  guard (choice.form == .selection && choice.count == 1 && !choice.inputs.isEmpty)
  let last ← plan.sites[choice.first+2]?
  guard (last.form == .payload && last.function != first.function &&
    (log[last.first]?.join).any (·.guardMessageBytes.isSome))
  return ⟨first,choice,last,code⟩

private def typed (f : Func) : Bool :=
  FastCheck.infer {vars := f.params.map fun (n,t) => (n,(t,false))} f.body == some f.result

private def combine? (plan : Plan) (totals : Array Nat) (left right : Nat)
    (triples : List Triple) : Option Plan := do
  let n := triples.length
  guard (n ≥ 24 && totals[left]? == some n && totals[right]? == some n)
  let mut gates : Std.HashMap Nat Nat := {}
  for triple in triples do
    gates := gates.alter triple.selection.function fun count => some (count.getD 0 + 1)
  for (id,count) in gates do
    guard (id != left && id != right && count ≥ 12 && totals[id]? == some count)
  let keep := min left right
  let remove := max left right
  let top := totals.size-1
  let move := fun id : Nat => if id == top then remove else id
  let funcs := plan.functions.toArray
  let last ← funcs[top]?
  let mut table := (funcs.set! remove {last with name := remove}).pop
  let mut sites := plan.sites
  if remove != top then
    for (offset,site) in plan.sites do
      if site.function == top then
        sites := sites.insert offset {site with function := remove}
  let mut errors := none
  let mut seen : Std.HashSet Nat := {}
  for t in triples do
    let id := move t.selection.function
    if !seen.contains id then
      let (a,slots,val,b) := t.code
      let ⟨p,_⟩ ← parse? a slots val b
      let out ← compile p t.selection.inputs
      let f := out.gate id
      let g := out.errors keep
      guard (typed f)
      if let some previous := errors then
        guard (previous == g)
      else
        guard (typed g)
        errors := some g
      table := table.set! id f
      seen := seen.insert id
    let start := t.first.first-1
    let count := 3 + t.first.count + t.last.count
    let offer : Use := ⟨⟨start,count,t.selection.inputs,[],.guarded keep⟩,id⟩
    sites := (((sites.erase t.first.first).erase t.selection.first).erase t.last.first).insert start offer
  let some bytes := errors | none
  guard (sites.size + 2*n == plan.sites.size)
  return ⟨(table.set! keep bytes).toList,sites,plan.saved⟩

/-- Pick at most one complete pair of error families per document.
    Ordinary calls without a three-value decision pay no grouping cost. -/
def merge? (log : Log) (plan : Plan) : Option Plan := do
  guard (plan.sites.size ≥ 72 && plan.functions.any (·.result == [.number,.number,.boolean]))
  let mut groups : Std.HashMap (Nat × Nat) (List Triple) := {}
  let mut totals := Array.replicate plan.functions.length 0
  for (_,site) in plan.sites do
    totals := totals.modify site.function (·+1)
    if let some triple := adjacent? log plan site then
      let key := (site.function,triple.last.function)
      groups := groups.alter key fun prior => some (triple::prior.getD [])
  for ((left,right),triples) in groups do
    if let some merged := combine? plan totals left right triples then return merged
  none

end Decompiler.High.Outline.Guarded
