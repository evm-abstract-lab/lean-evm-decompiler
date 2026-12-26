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
  terminal : Bool := false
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
  terminal : Bool := false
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
    if d.frame.isSome || d.packed.isSome then continue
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
        if s.frame.isSome || s.packed.isSome then continue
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
      if score ≥ 32 then result := result.push ⟨starts,count,weight,score,false⟩
    return result

/-- A terminal value can consume every local in a straight-line run.
    Search bounded suffixes, omitting just the leading price from the
    key because that one stays with each invocation. -/
private def terminalGroups (log : Log) (groups : Array Group) : Array Group := Id.run do
  let mut buckets : Std.HashMap (UInt64 × Nat) (Nat × List Nat) := {}
  let mut messages : Std.HashMap (UInt64 × Nat) (List Nat) := {}
  let mut words : Std.HashMap Octets (List Nat) := {}
  for back in [:log.size] do
    let last := log.size-1-back
    let some point := log[last]?.join | continue
    if let some bytes := point.packed then
      words := words.alter bytes fun group => some (last::group.getD [])
      continue
    if let some (size,key) := point.frame then
      messages := messages.alter (key,size) fun group => some (last::group.getD [])
      continue
    let some exit := point.ending | continue
    let mut code := exit.code
    let mut weight := exit.weight
    for i in [:min 24 (last+1)] do
      let first := last-i
      let some step := log[first]?.join | break
      if step.line.name.isNone || (i > 0 && !step.next) then break
      weight := weight+step.weight
      if i ≥ 2 && weight ≥ 15 then
        let key := (mixHash code step.term,i+1)
        buckets := buckets.alter key fun group => some (weight,first::(group.map Prod.snd).getD [])
      code := mixHash code step.full
  let mut result := groups
  -- Defer both one-line forms until after multi-line savings are known.
  for (_,starts) in words do
    if starts.length ≥ 6 then result := result.push ⟨starts,1,8,0,true⟩
  for ((_,count),starts) in messages do
    if starts.length ≥ 16 then
      result := result.push ⟨starts,count,40,0,true⟩
  for ((_,count),(weight,starts)) in buckets do
    let _::_::_ := starts | continue
    let score := (weight+count)*(starts.length-1)
    if score ≥ 48 then result := result.push ⟨starts,count,weight,score,true⟩
  return result

private def groups (log : Log) : Array Group := Id.run do
  let mut out := #[]
  for (_,starts) in firstWindows log do
    let i::_::_ := starts | continue
    let mut weight := 0
    for j in [i:i+4] do
      if let some s := log[j]?.join then weight := weight + s.weight
    out := expand log starts 4 weight out 30
  return (terminalGroups log out).qsort fun a b => a.score > b.score ||
    (a.score == b.score && a.starts.headD 0 < b.starts.headD 0)

/-- Names are numbered by first use for inputs and by statement position
    for internal values. An edge to a fee counts as an ordinary use.
    A value used by the suffix is part of the return tuple. -/
private def candidate (log : Log) (first count : Nat) (terminal : Bool) : Option (UInt64 × Proposal) := do
  let mut key := (0 : UInt64)
  let mut inside : List (Nat × Nat) := []
  let mut free : List (Nat × Nat) := []
  let mut live := []
  let mut dirty := false
  for j in [:count+terminal.toNat] do
    let s ← log[first+min j (count-1)]?.join
    let operands ← if j == count then s.ending.map (·.inputs)
      else if j == 0 then some s.operands else some (s.charges ++ s.operands)
    for name in operands do
      if let some index := inside.lookup name then
        key := mixHash key (hash (index*2))
      else
        let n := free.length
        if n > 10 then return ← none
        let arg := (free.lookup name).getD n
        if arg == n then free := (name,n)::free
        key := mixHash key (hash (arg*2+1))
    if j == count then break
    if let some name := s.line.name then
      inside := (name,j)::inside
      if !terminal && first+count ≤ s.last then
        key := mixHash key (hash (j+1024))
        live := name::live
    else dirty := true
  guard (live.length ≤ 6)
  if terminal then guard (!dirty)
  else if dirty then guard (live.isEmpty || live.length < inside.length)
  else guard (!live.isEmpty)
  return (key,⟨first,count,(free.reverse.map Prod.fst),live.reverse,terminal⟩)

private def function? (log : Log) (id : Nat) (p : Proposal) : Option Func := do
  let first::rest ← (log.extract p.first (p.first+p.count)).toList.mapM id' | none
  let fn ← lower (initial p.inputs) (stripped first rest)
  let live ← p.live.mapM fun n => fn.finalNames.refs.lookup n
  let outputs := if writes (first::rest) then live ++ [fn.finalNames.current] else live
  let body ← if p.terminal then do
      let goal ← (log[p.first+p.count-1]?.join).bind (·.ending)
      let result ← Payload.prepare fn.finalNames goal.exit
      pure (block fn.lines result.term)
    else some (block fn.lines (yieldValues outputs))
  let params : List (Nat × Ty) := ((0,.bytes) :: (List.range' 1 p.inputs.length).map fun n => (n,.number))
  let ty ← infer {vars := params.map fun (n,k) => (n,(k,false))} body
  guard (if p.terminal then ty == [.bytes] else ty.length == outputs.length)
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
  let mut lines := 0
  for family in groups log do
    if table.size ≥ 128 then break
    if family.count == 1 then
      if lines < 4 then continue
      let i::_::_ := family.starts | continue
      let some bytes := (log[i]?.join).bind (·.packed) | continue
      let id := table.size
      table := table.push (Packing.declaration id bytes)
      for pos in family.starts do
        sites := sites.insert pos ⟨⟨pos,1,[],[],true⟩,id⟩
      saved := saved + 6 * (family.starts.length-1)
      lines := lines-4
      continue
    let mut choices : Std.HashMap UInt64 (List Proposal) := {}
    let mut last := 0
    for i in family.starts do
      if i < last || !freeAt busy i family.count then continue
      let some (key,p) := candidate log i family.count family.terminal | continue
      last := i + family.count
      choices := choices.alter key fun old => some (p::old.getD [])
    for (_,occurs) in choices do
      if table.size ≥ 128 then break
      let p::_::_ := occurs | continue
      let n := occurs.length
      -- Allow for the declaration, result tuple and installation of
      -- the final image. A short wrapper used twice often takes more
      -- lines than the original program, especially after joining lets.
      let cost := if p.terminal then 0 else if p.live.isEmpty then 1 else 2
      if (p.count-cost) * (n-1) < 6 then continue
      let frame := (log[p.first]?.join).any (·.frame.isSome)
      if frame && (n < 16 || lines < p.count+4) then continue
      let gain := (n-1) * (family.weight + p.count)
      let overhead := (5+p.inputs.length+p.live.length) * n + 8
      if gain ≤ overhead + 6 then continue
      let id := table.size
      let some f := function? log id p | continue
      table := table.push f
      saved := saved + (gain-overhead)
      lines := if frame then lines-(p.count+4) else lines+((p.count-cost)*(n-1)-6)
      for offer in occurs do
        sites := sites.insert offer.first ⟨offer,id⟩
        for i in [offer.first:offer.first+offer.count] do busy := busy.set! i true
  return ⟨table.toList,sites,saved⟩

def search (e : Expr) := collect (scan e)

end Search
end Decompiler.High.Outline
