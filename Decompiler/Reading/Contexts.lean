import Decompiler.Reading.Stack
import Decompiler.Reading.Layout

namespace Decompiler.Reading

abbrev Context := Nat × List (Nat × Nat)

def context (src : Source) (pc : Nat) (s : KnownStack) : Context :=
  (pc,s.zipIdx.filterMap fun (v,depth) => do
    let d ← v.exactly
    guard (src.labels.contains d)
    return (depth,d))

def dynamicCases (src : Source) (piece : Piece) (stack : KnownStack) (caller : Option Nat := none) : List Nat :=
  match piece.exit with
  | .openJump j _ _ info =>
    let fact := match piece.body with
      | .computedJump _ _ dest => Graph.Words.one dest
      | _ => stack.peek 0
    match fact with
    | .finite vs => vs.filter src.labels.contains
    | _ =>
      match caller with
      | some ret => if info.targets.contains ret || (info.targets.isEmpty && src.stackJumps.contains j) then [ret] else info.targets
      | none => info.targets
  | _ => []

private structure Vertex where
  key : Context
  stack : KnownStack
  edges : List Nat := []
  normalExit : Bool := false
  deriving Inhabited

private structure Discovery where
  vertices : Array Vertex := #[]
  ids : Std.HashMap Context Nat := {}
  counts : Std.HashMap Nat Nat := {}
  pending : List Nat := []
  queued : Std.HashSet Nat := {}

private def enqueue (s : Discovery) (id : Nat) : Discovery :=
  if s.queued.contains id then s else {s with pending := id::s.pending, queued := s.queued.insert id}

private def submit (src : Source) (pc : Nat) (stack : KnownStack) (s : Discovery) : Nat × Discovery := Id.run do
  let concrete := context src pc stack
  let count := s.counts.getD pc 0
  let key := if count < 12 || s.ids.contains concrete then concrete else (pc,[])
  if let some id := s.ids[key]? then
    let old := s.vertices[id]!
    let merged := KnownStack.merge old.stack stack
    if old.stack == merged then return (id,s)
    return (id,enqueue {s with vertices := s.vertices.set! id {old with stack := merged}} id)
  let id := s.vertices.size
  return (id,enqueue {s with
    ids := s.ids.insert key id
    counts := s.counts.insert pc (count+1)
    vertices := s.vertices.push ⟨key,stack,[],false⟩} id)

private def isFailure (p : Piece) : Bool :=
  match p.body with
  | .ops xs => xs.back?.any fun i => i.opcode == 0xfd || i.opcode == 0xfe ||
      (EvmSemantics.EVM.Decode.opcodeOf i.opcode).isNone
  | _ => false

private def explore (src : Source) : Discovery := Id.run do
  let mut s := (submit src src.start [] {}).2
  let mut work := 80*src.index.size+64
  for _ in [:48*src.ordered.size+1] do
    let id::rest := s.pending | break
    s := {s with pending := rest, queued := s.queued.erase id}
    let v := s.vertices[id]!
    let some p := src.pieces[v.key.1]? | continue
    let weight := 1+src.index.getD p.endPC 0-src.index.getD p.pc 0
    if work < weight then break
    work := work-weight
    let args := dynamicCases src p v.stack
    let next := v.stack.after p.pc p.body
    let mut edges := #[]
    let mut exits := false
    for dest in p.exit.arms args do
      if src.pieces.contains dest then
        let (child,updated) := submit src dest next s
        s := updated
        edges := edges.push child
      else exits := true
    if (p.exit.arms args).isEmpty then exits := !isFailure p
    s := {s with vertices := s.vertices.modify id fun a => {a with edges := edges.toList.eraseDups, normalExit := exits}}
  return s

/-- Two terminal arms may share a suffix even if another path returns early.
    Probe bounded successor neighborhoods. The planner hoists a proposed suffix
    only when a printed path actually reaches its source address. -/
private def commonSuffix (src : Source) (vs : Array Vertex) (base : Vertex) : Option Nat := Id.run do
  if base.edges.length < 2 || base.edges.length > 64 then return none
  let mut hits : Std.HashMap Nat (Nat × Nat) := {}
  for entry in base.edges do
    let mut queue := #[(entry,0)]
    let mut seen : Std.HashSet Nat := {}
    let mut pcs : Std.HashSet Nat := {}
    for i in [:192] do
      let some (n,depth) := queue[i]? | break
      if seen.contains n then continue
      seen := seen.insert n
      let v := vs[n]!
      if v.key.1 == base.key.1 then continue
      if !pcs.contains v.key.1 then
        pcs := pcs.insert v.key.1
        let (cnt,total) := hits.getD v.key.1 (0,0)
        hits := hits.insert v.key.1 (cnt+1,total+depth)
      if depth < 40 then
        for d in v.edges do
          if !seen.contains d && queue.size < 256 then queue := queue.push (d,depth+1)
  let mut best := none
  let mut score := 0
  for (pc,cnt,distance) in hits.toList do
    if cnt < 2 || !src.labels.contains pc then continue
    let mut size := 0
    let mut next := pc
    for _ in [:10] do
      let some piece := src.pieces[next]? | break
      size := size + src.index.getD piece.shownEnd 0 - src.index.getD piece.pc 0
      match piece.exit with
      | .fall k | .fixed k => if k == pc then break else next := k
      | _ => break
    let benefit := (8+min size 64)*64*(cnt-1)/(distance/cnt+4)
    if benefit > score || (benefit == score && pc < best.getD pc) then
      score := benefit
      best := some pc
  return best

structure Joins where
  normal : Std.HashMap Context Context := {}
  shared : Std.HashMap Context Nat := {}

/-- Reconvergence is computed on (source PC, live continuation addresses).
    A speculative join only changes placement. Its incoming transfers must
    still be checked even if this bounded discovery stopped early. -/
def continuationJoins (src : Source) : Joins := Id.run do
  let d := explore src
  let n := d.vertices.size
  let mut forward := Array.replicate (n+1) []
  let mut reverse := forward
  for (v,i) in d.vertices.toList.zipIdx do
    let next := if v.normalExit then n::v.edges else v.edges
    forward := forward.set! i next
    for j in next do reverse := reverse.modify j (i::·)
  let dom := Graph.immediateDominators reverse forward n
  let mut joins : Joins := {}
  for (v,i) in d.vertices.toList.zipIdx do
    if v.edges.length < 2 then continue
    if let some j := dom[i]?.bind (d.vertices[·]?) then
      if j.key.1 != v.key.1 then
        joins := {joins with normal := joins.normal.insert v.key j.key}
        continue
    if let some pc := commonSuffix src d.vertices v then joins := {joins with shared := joins.shared.insert v.key pc}
  return joins

end Decompiler.Reading
