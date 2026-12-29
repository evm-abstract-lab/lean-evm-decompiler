import Decompiler.High.Outline.NestedShare
import Decompiler.High.Outline.Search

/-!
Replace a family of consumers only when every caller presents the
same producer and the same intermediate charges. The producer keeps
its original identity and definition. The declaration order already
places it before the consumer.
-/
namespace Decompiler.High.Outline.Nested
open EvmLang EvmLang.High

private structure Pairing where
  left : Use
  right : Use
  word : Nat
  offsets : List Nat

private def pair? (plan : Plan) (left : Use) : Option Pairing := do
  guard (left.form == .linear)
  let [word] := left.live | none
  let right ← plan.sites[left.first+left.count]?
  guard (right.form == .linear && left.function < right.function &&
    !right.live.isEmpty && right.inputs.contains word)
  let extra := right.inputs.filter (· != word)
  guard (left.inputs.length + extra.length ≤ 6)
  return ⟨left,right,word,extra⟩

private def Pairing.site? (pair : Pairing) (log : Occurrences.Log) : Option Site := do
  let a := pair.left
  let b := pair.right
  let first::rest ← (log.extract a.first b.first).toList.mapM (Option.map (·.line)) | none
  let tail ← (log.extract b.first (b.first+b.count)).toList.mapM (Option.map (·.line))
  return ⟨first,rest,tail,a.inputs,pair.offsets,pair.word⟩

private def Pairing.combined (pair : Pairing) : Use :=
  let a := pair.left
  let b := pair.right
  ⟨⟨a.first,a.count+b.count,a.inputs++pair.offsets,b.live,
    .nested a.function a.count a.inputs.length pair.word⟩,b.function⟩

private def declaration? (log : Occurrences.Log) (table : Array Func) (pair : Pairing) : Option Func := do
  let prior ← table[pair.left.function]?
  let next ← table[pair.right.function]?
  guard (prior.result == [.number,.bytes] && next.result.getLast? == some .bytes)
  let site ← pair.site? log
  let c ← compile site
  guard (prior == c.producer prior.name)
  let nums ← pair.right.live.mapM (fun n => c.last.finalNames.refs.lookup n)
  let out := nums ++ [c.last.finalNames.current]
  let body := c.body prior.name out
  let params := (Parameters.buffered site.inputs).signature
  let ctx : EvmLang.High.Context := {
    vars := params.map fun (n,t) => (n,(t,false))
    funcs := [(prior.name,(prior.params.map Prod.snd,prior.result))] }
  guard (FastCheck.infer ctx body == some next.result)
  return {next with params,body}

private def uniform (log : Occurrences.Log) (pairs : List Pairing) : Bool := Id.run do
  let first::_ := pairs | return false
  let some sample := log[first.right.first]?.join | return false
  let slot := first.right.inputs.idxOf first.word
  for pair in pairs do
    let a := pair.left
    let b := pair.right
    let some start := log[b.first]?.join | return false
    if start.line.fees != sample.line.fees || b.inputs.idxOf pair.word != slot then return false
    if !(a.inputs.all fun i => !pair.offsets.contains i) then return false
    -- Require the last read, including any price argument, to lie
    -- within the second part of this same call.
    for k in [a.first:b.first] do
      let some row := log[k]?.join | return false
      if row.line.name == some pair.word && row.last ≥ b.first + b.count then return false
  return true

/-- Only a single level of nesting. Once a function is a producer,
    its definition cannot itself be replaced by another combination.
    Count the call written in each declaration once. -/
def merge? (log : Occurrences.Log) (plan : Plan) : Option Plan := do
  guard (plan.sites.size ≥ 9 && plan.functions.any (·.result == [.number,.bytes]))
  let mut table := plan.functions.toArray
  let mut counts := Array.replicate table.size 0
  let mut groups : Std.HashMap (Nat × Nat) (List Pairing) := {}
  for (_,site) in plan.sites do
    counts := counts.modify site.function (·+1)
    if let some pair := pair? plan site then
      let key := (pair.left.function,pair.right.function)
      groups := groups.alter key fun prior => some (pair::prior.getD [])
  let mut used : Std.HashSet Nat := {}
  let mut changed : Std.HashSet Nat := {}
  let mut sites := plan.sites
  for ((a,b),pairs) in groups do
    if changed.contains a || used.contains b then continue
    let pair::_ := pairs | continue
    let n := pairs.length
    if n < 4 || counts[b]? != some n || counts[a]?.getD 0 ≤ n then continue
    unless uniform log pairs do continue
    let some fn := declaration? log table pair | continue
    table := table.set! b fn
    for joint in pairs do
      sites := (sites.erase joint.right.first).insert joint.left.first joint.combined
    counts := counts.modify a (fun k => k-n+1)
    used := used.insert a
    changed := changed.insert b
  guard (!changed.isEmpty)
  return ⟨table.toList,sites,plan.saved⟩

end Decompiler.High.Outline.Nested
