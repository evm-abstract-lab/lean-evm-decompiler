import Decompiler.Reading.Layout

namespace Decompiler.Reading

private structure Estimate where
  signature : UInt64
  work : Nat
  deriving Inhabited

private def routeSignature (prior : Array Estimate) : Route → UInt64
  | .placed id => prior[id]!.signature
  | .label pc => hash (1,pc)
  | .back _ pc => hash (2,pc)
  | .leave _ pc => hash (3,pc)
  | .joined => hash (4 : Nat)
  | .eof => hash (5 : Nat)

private def weight (src : Source) (p : Occurrence) : Nat :=
  let s := src.pieces[p.pc]?.getD default
  let size := src.index.getD s.shownEnd 0 - src.index.getD s.pc 0
  size + p.arms.length + (if s.exit matches .openJump .. then 6 else 0)

private def estimates (src : Source) (l : Layout) : Array Estimate := Id.run do
  let mut result := #[]
  for p in l.nodes do
    let routes := p.arms ++ p.follow.toList.map (·.2)
    let sig := hash (p.pc,p.pending,p.scope,p.binder.isSome,p.joinBinder.isSome,p.targets,
      routes.map (routeSignature result))
    let cost := routes.foldl (fun sum r => match r with
      | .placed id => sum+result[id]!.work
      | _ => sum) (weight src p)
    result := result.push ⟨sig,cost⟩
  return result

/-- Inspect the actual materialization for repeated suffixes in distinct arms.
    Fingerprints propose a PC only. The next plan independently checks every
    source fragment, incoming arm, continuation, loop and out-of-line entry. -/
def sharedContinuations (src : Source) (l : Layout) : Std.HashMap (Nat × Option Nat) Nat := Id.run do
  let cost := estimates src l
  let mut choices : Std.HashMap (Nat × Option Nat) (Nat × Nat) := {}
  let mut credit := 40*src.index.size+1024
  for p in l.nodes.reverse do
    if credit == 0 then break
    if p.arms.length < 2 || p.arms.length > 64 then continue
    let mut counts : Std.HashMap UInt64 (Nat × Nat × Nat) := {}
    for arm in p.arms do
      let .placed root := arm | continue
      let mut queue := #[root]
      let mut seen : Std.HashSet UInt64 := {}
      for i in [:192] do
        let some id := queue[i]? | break
        if credit == 0 then break
        credit := credit-1
        let n := l.nodes[id]!
        let metric := cost[id]!
        if !seen.contains metric.signature then
          seen := seen.insert metric.signature
          if n.pc != p.pc && some n.pc != p.pending && src.labels.contains n.pc && metric.work ≥ 8 then
            let (num,_,_) := counts.getD metric.signature (0,0,0)
            counts := counts.insert metric.signature (num+1,n.pc,metric.work)
        for r in n.follow.toList.map Prod.snd ++ n.arms do
          if let .placed j := r then if queue.size < 256 then queue := queue.push j
    let key := (p.pc,p.pending)
    for (_,num,pc,size) in counts.toList do
      let benefit := (num-1)*size
      if benefit == 0 || some pc == p.scope then continue
      let (old,where_) := choices.getD key (0,pc)
      if benefit > old || (benefit == old && pc < where_) then choices := choices.insert key (benefit,pc)
  return Std.HashMap.ofList (choices.toList.map fun (k,_,pc) => (k,pc))

/-- A frequently copied routine can have identical code and different caller
    continuations. Hoist its *body* once and keep its return alternatives open.
    A bounded bitset describes candidate entries actually present in each arm. -/
def commonBodies (src : Source) (l : Layout) : Std.HashMap (Nat × Option Nat) Nat := Id.run do
  let mut counts : Std.HashMap Nat Nat := {}
  for p in l.nodes do
    counts := counts.insert p.pc (counts.getD p.pc 0 + 1)
  let mut candidates := #[]
  for (pc,count) in counts.toList do
    if count ≤ 1 || !src.labels.contains pc then continue
    let mut cost := 0
    let mut n := pc
    let mut seen : Std.HashSet Nat := {}
    for _ in [:20] do
      if seen.contains n then break
      seen := seen.insert n
      let some p := src.pieces[n]? | break
      cost := cost+src.index.getD p.shownEnd 0-src.index.getD p.pc 0
      match p.exit with
      | .fall k | .fixed k => n := k
      | _ => break
    if cost ≥ 8 then candidates := candidates.push (pc,cost,count)
  let best := (candidates.toList.mergeSort (fun (a,w,n) (b,v,m) =>
    let x := w*(n-1)
    let y := v*(m-1)
    x > y || (x == y && a ≤ b))).take 96 |>.toArray
  let bits := Std.HashMap.ofList (best.toList.zipIdx.map fun ((pc,_,_),i) => (pc,(2^i : Nat)))
  let mut reachable : Array Nat := #[]
  let mut proposals : Std.HashMap (Nat × Option Nat) (Nat × Nat) := {}
  for p in l.nodes do
    let mut branches := 0
    let mut shared := 0
    for r in p.arms do
      if let .placed id := r then
        let sites := reachable[id]!
        shared := shared ||| (branches &&& sites)
        branches := branches ||| sites
    if shared != 0 then
      let mut score := 0
      let mut target := none
      for ((pc,size,count),i) in best.toList.zipIdx do
        if (shared >>> i) % 2 == 1 && pc != p.pc && some pc != p.pending && some pc != p.scope then
          let benefit := size*(min count 12)
          if benefit > score then
            score := benefit
            target := some pc
      if let some pc := target then
        let key := (p.pc,p.pending)
        if score > (proposals.getD key (0,pc)).1 then proposals := proposals.insert key (score,pc)
    if let some (_,.placed id) := p.follow then branches := branches ||| reachable[id]!
    reachable := reachable.push (bits.getD p.pc 0 ||| branches)
  return Std.HashMap.ofList (proposals.toList.map fun (k,_,pc) => (k,pc))

structure Cost where
  refs : Nat := 0
  outerBreaks : Nat := 0
  unresolved : Std.HashSet Nat := {}
  visibleTargets : Std.HashSet (Nat × Nat) := {}
  checks : Nat := 0
  operations : Nat := 0

/-- Compare actual source work and navigation. A new label exit must save real work.
    Previously displayed dynamic alternatives must remain represented. -/
def Cost.improves (a b : Cost) : Bool :=
  a.refs ≤ b.refs && a.unresolved.toList.all b.unresolved.contains &&
    b.visibleTargets.toList.all a.visibleTargets.contains &&
    a.operations+32*(a.refs+a.outerBreaks)+8*a.checks <
      b.operations+32*(b.refs+b.outerBreaks)+8*b.checks

def Layout.cost (src : Source) (l : Layout) : Cost :=
  l.nodes.foldl (fun n p => Id.run do
    let s := src.pieces[p.pc]?.getD default
    let mut gaps := n.unresolved
    let mut cases := n.visibleTargets
    let mut checks := n.checks
    if let .openJump site .. := s.exit then
      checks := checks+1
      if p.targets.isEmpty then gaps := gaps.insert site
      for dest in p.targets do cases := cases.insert (site,dest)
    let routes := p.arms ++ p.follow.toList.map Prod.snd
    let named := routes.countP (fun r => r matches .label _)
    let leave := routes.countP (fun r => r matches .leave ..)
    return ⟨n.refs+named,n.outerBreaks+leave,gaps,cases,checks,n.operations+weight src p⟩) {}

end Decompiler.Reading
