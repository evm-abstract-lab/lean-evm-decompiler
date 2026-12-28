import Decompiler.High.Outline.Search
import Decompiler.High.Outline.WordFuse

/-!
Look for a copy followed by the same group of image updates.
The predecessor must be the entire producer of the update's free
words. Match the suffix's leading fees too. Unlike a separate call,
the suffix has no caller-side argument on which to pay them.
-/
namespace Decompiler.High.Outline.Fusion
open EvmLang EvmLang.High Occurrences

private structure Pairing where
  second : Nat
  call : Use
  declaration : Func

private def pair? (log : Log) (plan : Plan) (first : Use) : Option Pairing := do
  let step ← log[first.first]?.join
  let j ← step.cursors
  let c ← step.wordLoop
  let last ← plan.sites[first.first+first.count]?
  guard (last.form == .linear && !last.live.isEmpty && step.last < last.first + last.count)
  let lines ← (log.extract last.first (last.first+last.count)).toList.mapM (Option.map Site.line)
  guard (writes lines)
  let p ← WordLoop.parse? step.line.value
  let lowered ← lower (WordLoop.seedNames j p.args) lines
  let ns ← last.live.mapM (fun n => lowered.finalNames.refs.lookup n)
  let result := yieldValues (ns ++ [lowered.finalNames.current])
  let decl := WordLoop.extended first.function c (WordLoop.resultsTy last.live) (block lowered.lines result)
  return ⟨last.function,{first with
    count := first.count + last.count, live := last.live, form := .wordSuffix},decl⟩

private def family? (log : Log) (plan : Plan) (counts : Array Nat) (sites : List Use) :
    Option (Func × Nat × List Use) := do
  let mut selected := none
  let mut out := []
  let mut skipped := 0
  for site in sites do
    let some item := pair? log plan site | do
      skipped := skipped + 1
      if skipped > 2 then return ← none
      continue
    if let some (id,f) := selected then
      guard (item.second == id && item.declaration == f)
    else selected := some (item.second,item.declaration)
    out := item.call::out
  let some (id,f) := selected | none
  guard (counts[id]? == some out.length)
  -- A pair eliminates two caller statements. Leave room for the
  -- extra local binding and a complete loop for each skipped copy.
  if skipped > 0 then guard (2*out.length ≥ 4 + 14*skipped)
  let ty ← FastCheck.infer {vars := f.params.map fun (n,k) => (n,(k,false))} f.body
  guard (ty == f.result)
  return (f,id,out)

/-- All calls to the suffix must be paired. An unpaired copy is
    left intact by removing its proposal. Compact identifiers in their
    original order and recheck the actual syntax and every successor. -/
def merge? (log : Log) (plan : Plan) : Option Plan := do
  guard (plan.functions.any (fun f => f.body matches .bind true [_,_,_,_] _ _))
  let mut counts := Array.replicate plan.functions.length 0
  let mut groups : Std.HashMap Nat (List Use) := {}
  for (_,site) in plan.sites do
    counts := counts.modify site.function (·+1)
    if site.form == .wordLoop then
      groups := groups.alter site.function fun old => some (site::old.getD [])
  let mut table := plan.functions.toArray.map some
  let mut sites := plan.sites
  let mut edited := false
  for (id,family) in groups do
    let some (f,removed,calls) := family? log plan counts family | continue
    table := (table.set! id (some f)).set! removed none
    for site in family do sites := sites.erase site.first
    for call in calls do
      let prior ← plan.sites[call.first]?
      sites := (sites.erase (call.first + prior.count)).insert call.first call
    edited := true
  guard edited
  let mut ids := Array.replicate table.size 0
  let mut functions := #[]
  for item in table do
    let some f := item | continue
    ids := ids.set! f.name functions.size
    functions := functions.push {f with name := functions.size}
  let positions := ids
  return ⟨functions.toList,sites.map (fun _ site =>
    {site with function := positions[site.function]?.getD site.function}),plan.saved⟩

end Decompiler.High.Outline.Fusion
