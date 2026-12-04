import Decompiler.Reading.Plan
import Decompiler.Reading.Origins
import Decompiler.Reading.ProvenTargets

namespace Decompiler.Reading

open Projection RegionText

private def displayKey (c : WordCase) : String :=
  if c.literal.immediate.isEmpty then "0" else hex c.literal.immediate

/-- Multiple arms initialize these demanded parameters on their own edges.
    Values agreed by every edge are already available in the continuation. -/
private structure Arguments where
  dest : Nat
  provided : Std.HashMap SSA.Ref Expr := {}

private def Arguments.emit (a : Arguments) (v : View) (from_ : SSA.Origins)
    (depth : Nat) (out : Array String) (initial := false) : Array String :=
  let pred := match from_ with | .known [pc] => some pc | _ => none
  match moves v a.dest pred initial a.provided with
  | some line => RegionText.emit out depth line
  | none => out

private structure Listing where
  source : Source
  layout : Layout
  view : View
  labels : Std.HashMap Nat Nat
  returns : Array Bool
  follows : Array SSA.Origins
  exactTargets : Std.HashMap Nat Nat
  joins : Std.HashMap Nat Arguments
  namedJoins : Std.HashMap Nat Arguments

/-- A placed arm prints the real body at its source PC. A label is used only
    for an actual unfollowed edge and always has an independent checked entry. -/
private def draw (l : Listing) (route : Route) (depth : Nat) (out : Array String)
    (from_ : SSA.Origins) (incomingView : View) (pending : Option Arguments) :
    Nat → Array String
  | 0 => out
  | fuel+1 => Id.run do
    match route with
    | .label pc => return emit out depth s!"goto L{pc}"
    | .back binder pc =>
      return emit ((Arguments.mk pc {}).emit incomingView from_ depth out) depth s!"continue loop_{binder}"
    | .leave binder _ =>
      let out := (l.namedJoins[binder]?.map (·.emit incomingView from_ depth out)).getD out
      return emit out depth s!"break join_{binder}"
    | .joined => return (pending.map (·.emit incomingView from_ depth out)).getD out
    | .eof => return emit out depth "stop  // implicit end of code"
    | .placed id =>
      let some p := l.layout.nodes[id]? | return out
      let some s := l.source.pieces[p.pc]? | return out
      let v := if p.binder.isSome then {l.view with assigned := some p.pc}
        else if l.labels.contains id then l.view
        else if incomingView.assigned == some p.pc then incomingView
        else incomingView.atOrigins p.pc from_
      let outgoing := match s.body with
        | .single .. | .diamond .. => v.afterMoves s.endPC (normalOrigins s.pc s.body)
        | .preLoop .. | .postLoop .. => v.generic
        | _ => v
      let join := l.joins[id]?
      let localJoin := if p.scope.isSome then join else pending
      let silent (r : Route) := r == .joined && localJoin.isNone
      let atEdge (r : Route) (d : Nat) (o : Array String) (pred : SSA.Origins) := draw l r d o pred outgoing localJoin fuel
      let nested (r : Route) (d : Nat) (o : Array String) := atEdge r d o (normalOrigins s.pc s.body)
      let mut out := out
      if let some pc := l.labels[id]? then out := emit out depth s!"L{pc}:"
      let rs := p.arms.toArray
      let arm (i : Nat) := rs[i]?.getD .joined
      let outerDepth := depth
      if let some binder := p.binder then
        let origins := if l.labels.contains id then .unknown else from_
        out := (Arguments.mk p.pc {}).emit incomingView origins depth out true
        out := emit out depth (s!"loop_{binder}: " ++ "for (;;) {")
      let afterDepth := depth+p.binder.isSome.toNat
      if let some binder := p.joinBinder then out := emit out afterDepth (s!"join_{binder}: " ++ "block {")
      let depth := afterDepth+p.joinBinder.isSome.toNat
      match s.exit with
      | .island _ => out := renderAt {l.view with sourceLabels := true} p.pc depth out s.body
      | .halt => out := renderAt v p.pc depth out s.body
      | .fall _ =>
        out := renderAt v p.pc depth out s.body
        out := nested (arm 0) depth out
      | .fixed _ => out := nested (arm 0) depth (argsAt v p.pc depth out)
      | .branch site _ _ =>
        out := argsAt v p.pc depth out
        if silent (arm 0) then
          out := emit out depth ("if " ++ condition v site false ++ " {")
          out := emit (nested (arm 1) (depth+1) out) depth "}"
        else
          out := emit out depth ("if " ++ condition v site true ++ " {")
          out := nested (arm 0) (depth+1) out
          if silent (arm 1) then out := emit out depth "}"
          else if !routeReturns l.returns (arm 0) then
            -- The taken arm halts, reaches implicit STOP or transfers out.
            -- It has no normal continuation into the not-taken arm.
            out := nested (arm 1) depth (emit out depth "}")
          else
            out := emit out depth "} else {"
            out := emit (nested (arm 1) (depth+1) out) depth "}"
      | .guard_ site pass _ k =>
        out := emit (argsAt v p.pc depth out) depth ("require(" ++ condition v site true ++ ", on_fail {")
        out := emit (nested (arm 1) (depth+1) out) depth "})"
        if !(k matches .literal _) && l.exactTargets[id]? != some pass then
          out := emit out depth (s!"if stack@{site}[0] != {pass} " ++ "{ evm { jump(" ++ s!"stack@{site}[0])" ++ " } }")
        out := nested (arm 0) depth out
      | .table cs _ =>
        let word := formatExpr v (operand v p.pc 0)
        out := emit (argsAt v p.pc depth out) depth ("match " ++ word ++ " {")
        let mut testPC := p.pc
        let mut caseView := v
        for (c,i) in cs.toList.zipIdx do
          testPC := testPC+c.size
          out := emit out (depth+1) (displayKey c ++ " => {")
          out := emit (draw l (arm i) (depth+2) out (.known [testPC-1]) caseView localJoin fuel) (depth+1) "}"
          if i+1 < cs.size then caseView := caseView.atEdge testPC (some (testPC-1))
        out := emit out (depth+1) "_ => {"
        out := emit (draw l (arm cs.size) (depth+2) out (.known [testPC-1]) caseView localJoin fuel) (depth+1) "}"
        out := emit out depth "}"
      | .openJump site cond _ _ =>
        out := argsAt v p.pc depth out
        let word := match (operand v site 0).substitute (v.bindings[·]?) with
          | .lit _ => s!"stack@{site}[0]"
          | e => formatExpr v e
        let fallback := "evm { jump(" ++ word ++ ") }"
        if cond then out := emit out depth ("if " ++ condition v site true ++ " {")
        let d := depth+cond.toNat
        match p.targets with
        | [] => out := emit out d fallback
        | [dest] =>
          if l.exactTargets[id]? != some dest then
            out := emit out d ("if " ++ word ++ s!" != {dest} " ++ "{ " ++ fallback ++ " }")
          out := nested (arm 0) d out
        | targets =>
          out := emit out d ("match " ++ word ++ " {")
          for (dest,i) in targets.zipIdx do
            out := emit out (d+1) (toString dest ++ " => {")
            out := emit (nested (arm i) (d+2) out) (d+1) "}"
          out := emit out (d+1) ("_ => " ++ fallback)
          out := emit out d "}"
        if cond then
          let no := arm p.targets.length
          if silent no then out := emit out depth "}"
          else
            out := emit out depth "} else {"
            out := emit (nested no (depth+1) out) depth "}"
      if p.joinBinder.isSome then out := emit out afterDepth "}"
      if let some (pc,r) := p.follow then
        let origins := l.follows[id]?.getD .unknown
        let atJoin := if join.isSome then l.view.afterMoves pc origins else l.view
        out := draw l r afterDepth out origins atJoin pending fuel
      if p.binder.isSome then
        -- An arm reaching the surrounding continuation exits the loop. Only
        -- an independently matched edge to the header may start another round.
        if p.pending.isSome then out := emit out afterDepth "break"
        out := emit out outerDepth "}"
      return out

/-- Preserve the bytes of detached literal pools. A recognized trailer must also
    start on an instruction boundary of this same physical image. -/
private def residual (src : Source) (view : View) (rows : Array String) (first stop : Nat) : Array String := Id.run do
  let mut out := rows.push ""
  if let some lo := src.index[first]? then
    if let some hi := src.index[stop]? then
      if detached src.ops lo hi then
        let aux := src.auxdata.filter fun a => stop == src.endPC && first ≤ a.start && src.index.contains a.start
        let endData := (aux.map (·.start)).getD stop
        if first < endData then
          out := out.push (s!"data [{first}, {endData}) = " ++ hex (src.bytes.extract first endData).toList)
        if let some a := aux then
          out := out.push (s!"metadata [{a.start}, {stop}) " ++ "{ " ++ String.intercalate ", " a.fields ++ " }")
        return out
  out := out.push "evm {"
  let mut pc := first
  for _ in [:stop-first] do
    if pc ≥ stop then break
    let some row := view.rows[pc]? | break
    out := emit out 1 row.sourceText
    pc := pc+row.instruction.size
  return out.push "}"

def listing (src : Source) (checked : {plan : Layout // plan.check src = true}) (view : View)
    (known : Std.HashMap Nat Nat) : String :=
  let plan := checked.val
  let mutLabels := plan.entries.foldl (fun map (pc,r) => match r with
    | .placed id => map.insert id pc
    | _ => map) (Std.HashMap.ofList (plan.anchors.toList.map (fun (pc,id) => (id,pc))))
  let follows := plan.followOrigins src
  let (joins,namedJoins) := Id.run do
    let mut joins := {}
    let mut named := {}
    for (p,id) in plan.nodes.toList.zipIdx do
      let some (pc,_) := p.follow | continue
      let origins := follows[id]?.getD .unknown
      unless origins matches .known (_::_::_) do continue
      let common := (view.atOrigins pc origins).bindings
      unless (view.depths.getD pc []).any (fun d => !common.contains (.entry pc d)) do continue
      let args : Arguments := ⟨pc,common⟩
      joins := joins.insert id args
      if let some binder := p.joinBinder then named := named.insert binder args
    return (joins,named)
  let l : Listing := ⟨src,plan,{view with sourceLabels := false,edgeMoves := true},mutLabels,plan.normalReturns,follows,known,joins,namedJoins⟩
  let fuel := plan.nodes.size+2
  let root := draw l plan.root 0 #[] .unknown l.view none fuel
  let rows := plan.entries.foldl (fun acc (_,r) => draw l r 0 (acc.push "") .unknown l.view none fuel) root
  let rows := plan.raw.foldl (fun acc (first,stop) => residual src view acc first stop) rows
  String.intercalate "\n" rows.toList

end Decompiler.Reading

namespace Decompiler

def renderRegion (tree : Region) (lines : Array SSA.Line) : String := Id.run do
  if let some src := Reading.source? tree lines then
    if let some layout := Reading.layout? src then
      let known := layout.val.provenTargets src
      let folded := layout.val.dischargedSites src known
      let carry := layout.val.closedTransfers src known
      let view := Projection.build tree lines (layout.val.argumentEdges src) folded carry
      return Reading.listing src layout (view.withReadingNames lines carry) known
  return renderSourceRegion tree lines true

end Decompiler
