import Decompiler.Reading.Layout
import Decompiler.RegionRender

namespace Decompiler.Reading

open SSA RegionText

/-- Physical predecessor for each arm, in the order checked by Layout.aligned.
    A switch's default leaves the last comparison, including a repeated key. -/
private def armOrigins (s : Piece) (p : Occurrence) : List Origins := Id.run do
  if let .table cases _ := s.exit then
    let mut pos := s.pc
    let mut result := #[]
    for c in cases do
      pos := pos+c.size
      result := result.push (.known [pos-1])
    return (result.push (.known [pos-1])).toList
  return List.replicate p.arms.length (normalOrigins s.pc s.body)

/-- Include newly placed guarded transfers when computing producer liveness.
    Discovery hints alone can miss a continuation discovered by the layout. -/
def Layout.argumentEdges (l : Layout) (src : Source) : Graph.Hints := Id.run do
  let mut edges : Graph.Hints := {}
  for p in l.nodes do
    let some s := src.pieces[p.pc]? | continue
    match s.exit with
    | .openJump site .. =>
      if !p.targets.isEmpty then edges := edges.insert site (edges.getD site [] ++ p.targets).eraseDups
    | .guard_ site pass _ _ => edges := edges.insert site (pass :: edges.getD site []).eraseDups
    | _ => pure ()
  return edges

private structure Flows where
  returns : Array Origins := #[]
  follows : Array Origins := #[]
  leaves : Std.HashMap Nat Origins := {}

private def arrival (flow : Flows) (r : Route) (from_ : Origins) : Origins × Flows :=
  match r with
  | .joined => (from_,flow)
  | .placed i => (flow.returns[i]?.getD .unknown,flow)
  | .leave binder _ =>
    let prev := flow.leaves.getD binder (.known [])
    (.known [],{flow with leaves := flow.leaves.insert binder (prev.join from_)})
  | .back .. | .label .. | .eof => (.known [],flow)

/-- Child occurrences precede their owner in an admitted plan. A named break
    contributes to its own enclosing continuation. Generic labels and loop
    headers are entered with fresh arguments by the reader. -/
def Layout.followOrigins (l : Layout) (src : Source) : Array Origins := Id.run do
  let mut flow : Flows := {}
  for p in l.nodes do
    let mut from_ := Origins.known []
    if let some s := src.pieces[p.pc]? then
      for (r,pred) in p.arms.zip (armOrigins s p) do
        let (next,updated) := arrival flow r pred
        flow := updated
        from_ := from_.join next
    else from_ := .unknown
    if let some binder := p.joinBinder then
      from_ := from_.join (flow.leaves.getD binder (.known []))
    flow := {flow with follows := flow.follows.push from_}
    if let some (_,r) := p.follow then
      let (next,updated) := arrival flow r from_
      flow := updated
      from_ := next
    flow := {flow with returns := flow.returns.push from_}
  return flow.follows

end Decompiler.Reading
