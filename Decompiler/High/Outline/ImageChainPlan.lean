import Decompiler.High.Outline.Search
import Decompiler.High.Outline.ImageChainShare

/-!
Find matching straight-line runs around an existing image decision.
Merge whole families, so no declaration is left with a single call.
The two existing templates remain available if any checked use fails.
-/
namespace Decompiler.High.Outline.ImageChain
open EvmLang EvmLang.High

private def combined? (log : Occurrences.Log) (plan : Plan) (busy : Array Bool)
    (pick : Use) (width : Nat) : Option (Nat × Use × Func) := do
  guard (pick.first ≥ width)
  let start := pick.first-width
  let step ← log[pick.first]?.join
  let ids@(a::more) ← step.imageChoice | none
  guard (more.length ≤ 1 && !step.line.fees.isEmpty)
  let tail ← plan.sites[pick.first+pick.count]?
  guard (tail.form == .linear && !tail.live.isEmpty && tail.count ≤ 6 &&
    tail.inputs.all ids.contains && step.last < tail.first+tail.count)
  let mut free := []
  let mut bound := []
  let mut front := []
  let mut visible := 0
  for i in [start:pick.first+1] do
    let s ← log[i]?.join
    for n in (if i == start then [] else s.charges) ++ s.operands do
      if !bound.contains n && !free.contains n then free := n::free
    if i == pick.first then break
    guard (!busy[i]?.getD true && s.next && !s.selection && s.last < tail.first+tail.count)
    let some n := s.line.name | none
    bound := n::bound
    front := s.line::front
    if !s.mayInline || s.visible > 1 then visible := visible+1
  -- Keep at least two independent lines' worth of prep and require
  -- the choice to consume a value introduced in the prep itself.
  guard (visible ≥ 2 && step.operands.any bound.contains && free.length ≤ 5)
  let first::head := front.reverse | none
  let raw ← ImageChoice.propose? ids.length step.line.value
  let rest ← (log.extract tail.first (tail.first+tail.count)).toList.mapM (Option.map (·.line))
  let p : Site := ⟨first,head,a,more.head?,step.line.fees,raw,rest⟩
  guard (p.span == width+pick.count+tail.count && !tail.live.contains a)
  let args := free.reverse
  let c ← compile p args
  let results ← tail.live.mapM (fun n => c.join.tail.finalNames.refs.lookup n)
  let body := c.body results
  let params := (Parameters.buffered args).signature
  let f : Func := ⟨pick.function,params,(tail.live.map fun _ => .number) ++ [.bytes],body⟩
  let use : Use := ⟨⟨start,p.span,args,tail.live,.imageChain width⟩,pick.function⟩
  return (tail.function,use,f)

private def family? (log : Occurrences.Log) (plan : Plan) (busy : Array Bool)
    (counts : Array Nat) (picks : List Use) (width : Nat) : Option Plan := do
  let mut calls := []
  let mut chosen := none
  for pick in picks do
    let (id,use,f) ← combined? log plan busy pick width
    if let some (prior,g) := chosen then
      guard (id == prior && f == g)
    else chosen := some (id,f)
    calls := use::calls
  let some (removed,f) := chosen | none
  guard (removed != f.name && counts[removed]? == some picks.length)
  guard (FastCheck.infer {vars := f.params.map fun (n,t) => (n,(t,false))} f.body == some f.result)
  let table := plan.functions.toArray
  let last := table.size-1
  let updated := table.set! f.name f
  let moved ← updated[last]?
  let table := (updated.set! removed {moved with name := removed}).pop
  let mut sites := plan.sites
  for pick in picks do
    sites := (sites.erase pick.first).erase (pick.first+pick.count)
  for use in calls do sites := sites.insert use.first use
  if removed != last then
    for (offset,use) in sites do
      if use.function == last then
        sites := sites.insert offset {use with function := removed}
  guard (sites.size + picks.length == plan.sites.size)
  return ⟨table.toList,sites,plan.saved⟩

/-- Each occurrence consumes a prefix of two to four statements and a
    complete suffix call. The image-choice planner needs four calls,
    giving at least eight sites before the two families are merged. -/
def merge? (log : Occurrences.Log) (plan : Plan) : Option Plan := do
  guard (plan.sites.size ≥ 8 && plan.functions.any fun f =>
    (f.result == [.number,.bytes] || f.result == [.number,.number,.bytes]) && (f.body matches .branch ..))
  let mut groups : Std.HashMap Nat (List Use) := {}
  let mut counts := Array.replicate plan.functions.length 0
  for (_,site) in plan.sites do
    counts := counts.modify site.function (·+1)
    if site.form == .imageChoice && (site.live.length == 1 || site.live.length == 2) then
      groups := groups.alter site.function fun prior => some (site::prior.getD [])
  guard (!groups.isEmpty)
  let mut busy := Array.replicate log.size false
  for (_,site) in plan.sites do
    for i in [site.first:site.first+site.count] do busy := busy.set! i true
  for (id,picks) in groups do
    if picks.length < 4 || counts[id]? != some picks.length then continue
    for width in [4,3,2] do
      if let some next := family? log plan busy counts picks width then return next
  none

end Decompiler.High.Outline.ImageChain
