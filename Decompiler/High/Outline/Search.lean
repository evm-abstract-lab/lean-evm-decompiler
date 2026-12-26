import Decompiler.High.Outline.Occurrences
import Decompiler.High.Outline.Verified
import EvmLang.Check

/-!
Bounded repeated-prefix search. The first prices are paid at the call;
the remaining tokens include all static prices. Fingerprints are only
search keys. An independent traversal constructs and checks the entire
function at each selected occurrence.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics Occurrences

structure Proposal where
  first : Nat
  count : Nat
  inputs : List Nat
  live : List Nat
  deriving Inhabited

structure Use extends Proposal where
  function : Nat
  deriving Inhabited

structure Plan where
  functions : List Func := []
  sites : Std.HashMap Nat Use := {}
  saved : Nat := 0

namespace Search

private structure Group where
  starts : List Nat
  count : Nat
  weight : Nat
  score : Nat
  deriving Inhabited

private abbrev Buckets := Std.HashMap UInt64 (List Nat)

private def firstWindows (log : Log) : Buckets := Id.run do
  let mut classes : Buckets := {}
  for back in [:log.size-3] do
    let i := log.size-4-back
    let some a := log[i]?.join | continue
    unless a.next do continue
    let some b := log[i+1]?.join | continue
    unless b.next do continue
    let some c := log[i+2]?.join | continue
    unless c.next do continue
    let some d := log[i+3]?.join | continue
    let key := mixHash (mixHash a.term b.full) (mixHash c.full d.full)
    classes := classes.alter key fun old => some (i::old.getD [])
  return classes

private def expand (log : Log) (starts : List Nat) (count weight : Nat)
    (groups : Array Group) : Nat → Array Group
  | 0 | 1 => groups
  | gas+2 => Id.run do
    unless starts.length ≥ 2 do return groups
    let mut next : Buckets := {}
    if gas > 0 then
      for i in starts do
        let some last := log[i+count-1]?.join | continue
        unless last.next do continue
        let some s := log[i+count]?.join | continue
        next := next.alter s.full fun old => some (i::old.getD [])
    -- A strictly longer region with exactly the same uses subsumes
    -- this one. At a split keep the common part as well.
    let mut covered := false
    let mut result := groups
    for (_,part) in next do
      let j::_::_ := part | continue
      let some step := log[j+count]?.join | continue
      if part.length == starts.length && count % 4 != 0 then covered := true
      result := expand log part.reverse (count+1) (weight+step.weight) result (gas+1)
    if !covered then
      let score := (count + weight) * (starts.length-1)
      if score ≥ 32 then result := result.push ⟨starts,count,weight,score⟩
    return result

private def groups (log : Log) : Array Group := Id.run do
  let mut out := #[]
  for (_,starts) in firstWindows log do
    let i::_::_ := starts | continue
    let mut weight := 0
    for j in [i:i+4] do
      if let some s := log[j]?.join then weight := weight + s.weight
    out := expand log starts 4 weight out 30
  return out.qsort fun a b => a.score > b.score ||
    (a.score == b.score && a.starts.headD 0 < b.starts.headD 0)

/-- Names are numbered by first use for inputs and by statement position
    for internal values. An edge to a fee counts as an ordinary use.
    A value used by the suffix is part of the return tuple. -/
private def candidate (log : Log) (first count : Nat) : Option (UInt64 × Proposal) := do
  let mut key := (0 : UInt64)
  let mut inside : List (Nat × Nat) := []
  let mut free : List (Nat × Nat) := []
  let mut live := []
  let mut dirty := false
  for j in [:count] do
    let s ← log[first+j]?.join
    for name in (if j == 0 then s.operands else s.charges ++ s.operands) do
      if let some index := inside.lookup name then
        key := mixHash key (hash (index*2))
      else
        let n := free.length
        if n > 10 then return ← none
        let arg := (free.lookup name).getD n
        if arg == n then free := (name,n)::free
        key := mixHash key (hash (arg*2+1))
    if let some name := s.line.name then
      inside := (name,j)::inside
      if first+count ≤ s.last then
        key := mixHash key (hash (j+1024))
        live := name::live
    else dirty := true
  guard (!inside.isEmpty && live.length ≤ 6)
  if dirty then guard (live.length < inside.length)
  else guard (!live.isEmpty)
  return (key,⟨first,count,(free.reverse.map Prod.fst),live.reverse⟩)

private def function? (log : Log) (id : Nat) (p : Proposal) : Option Func := do
  let first::rest ← (log.extract p.first (p.first+p.count)).toList.mapM id' | none
  let fn ← lower (initial p.inputs) (stripped first rest)
  let live ← p.live.mapM fun n => fn.finalNames.refs.lookup n
  let outputs := if writes (first::rest) then live ++ [fn.finalNames.current] else live
  let body := block fn.lines (yieldValues outputs)
  let params : List (Nat × Ty) := ((0,.bytes) :: (List.range' 1 p.inputs.length).map fun n => (n,.number))
  let ty ← infer {vars := params.map fun (n,k) => (n,(k,false))} body
  guard (ty.length == outputs.length)
  return ⟨id,params,ty,body⟩
where
  id' : Option Site → Option Line := Option.map Site.line

private def freeAt (busy : Array Bool) (first count : Nat) : Bool := Id.run do
  for i in [first:first+count] do if busy[i]?.getD true then return false
  return true

def collect (log : Log) : Plan := Id.run do
  let mut table := #[]
  let mut sites : Std.HashMap Nat Use := {}
  let mut busy := Array.replicate log.size false
  let mut saved := 0
  for family in groups log do
    if table.size ≥ 128 then break
    let mut choices : Std.HashMap UInt64 (List Proposal) := {}
    let mut last := 0
    for i in family.starts do
      if i < last || !freeAt busy i family.count then continue
      let some (key,p) := candidate log i family.count | continue
      last := i + family.count
      choices := choices.alter key fun old => some (p::old.getD [])
    for (_,occurs) in choices do
      if table.size ≥ 128 then break
      let p::_::_ := occurs | continue
      let n := occurs.length
      -- Allow for the declaration, result tuple and installation of
      -- the final image. A short wrapper used twice often takes more
      -- lines than the original program, especially after joining lets.
      if (p.count-2) * (n-1) < 6 then continue
      let gain := (n-1) * (family.weight + p.count)
      let overhead := (5+p.inputs.length+p.live.length) * n + 8
      if gain ≤ overhead + 6 then continue
      let id := table.size
      let some f := function? log id p | continue
      table := table.push f
      saved := saved + (gain-overhead)
      for offer in occurs do
        sites := sites.insert offer.first ⟨offer,id⟩
        for i in [offer.first:offer.first+offer.count] do busy := busy.set! i true
  return ⟨table.toList,sites,saved⟩

def search (e : Expr) := collect (scan e)

end Search
end Decompiler.High.Outline
