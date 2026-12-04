import Decompiler.Reading.Plan
import Decompiler.RegionRender

namespace Decompiler.Reading

open Projection RegionText

private def displayKey (c : WordCase) : String :=
  if c.literal.immediate.isEmpty then "0" else hex c.literal.immediate

private structure Listing where
  source : Source
  layout : Layout
  view : View
  labels : Std.HashMap Nat Nat
  returns : Array Bool

/-- A placed arm prints the real body at its source PC. A label is used only
    for an actual unfollowed edge and always has an independent checked entry. -/
private def draw (l : Listing) (route : Route) (depth : Nat) (out : Array String) (from_ : Option Nat) (incomingView : View) :
    Nat → Array String
  | 0 => out
  | fuel+1 => Id.run do
    match route with
    | .label pc => return emit out depth s!"goto L{pc}"
    | .back binder _ => return emit out depth s!"continue loop_{binder}"
    | .leave binder _ => return emit out depth s!"break join_{binder}"
    | .joined => return out
    | .eof => return emit out depth "stop  // implicit end of code"
    | .placed id =>
      let some p := l.layout.nodes[id]? | return out
      let some s := l.source.pieces[p.pc]? | return out
      let v := if l.labels.contains id || p.binder.isSome then l.view else incomingView.atEdge p.pc from_
      let outgoing := match s.body with
        | .preLoop .. | .postLoop .. | .single .. | .diamond .. => v.generic
        | _ => v
      let atEdge (r : Route) (d : Nat) (o : Array String) (pred : Option Nat) := draw l r d o pred outgoing fuel
      let nested (r : Route) (d : Nat) (o : Array String) := atEdge r d o (normalPredecessor s.pc s.body)
      let mut out := out
      if let some pc := l.labels[id]? then out := emit out depth s!"L{pc}:"
      let rs := p.arms.toArray
      let arm (i : Nat) := rs[i]?.getD .joined
      let outerDepth := depth
      if let some binder := p.binder then out := emit out depth (s!"loop_{binder}: " ++ "for (;;) {")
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
        if arm 0 == .joined then
          out := emit out depth ("if " ++ condition v site false ++ " {")
          out := emit (nested (arm 1) (depth+1) out) depth "}"
        else
          out := emit out depth ("if " ++ condition v site true ++ " {")
          out := nested (arm 0) (depth+1) out
          if arm 1 == .joined then out := emit out depth "}"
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
        if !(k matches .literal _) then out := emit out depth (s!"if stack@{site}[0] != {pass} " ++ "{ evm { jump(" ++ s!"stack@{site}[0])" ++ " } }")
        out := nested (arm 0) depth out
      | .table cs _ =>
        let word := formatExpr v (operand v p.pc 0)
        out := emit (argsAt v p.pc depth out) depth ("match " ++ word ++ " {")
        let mut testPC := p.pc
        let mut caseView := v
        for (c,i) in cs.toList.zipIdx do
          testPC := testPC+c.size
          out := emit out (depth+1) (displayKey c ++ " => {")
          out := emit (draw l (arm i) (depth+2) out (some (testPC-1)) caseView fuel) (depth+1) "}"
          if i+1 < cs.size then caseView := caseView.atEdge testPC (some (testPC-1))
        out := emit out (depth+1) "_ => {"
        out := emit (draw l (arm cs.size) (depth+2) out (some (testPC-1)) caseView fuel) (depth+1) "}"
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
          if no == .joined then out := emit out depth "}"
          else
            out := emit out depth "} else {"
            out := emit (nested no (depth+1) out) depth "}"
      if p.joinBinder.isSome then out := emit out afterDepth "}"
      if let some (_,r) := p.follow then out := atEdge r afterDepth out none
      if p.binder.isSome then
        -- An arm reaching the surrounding continuation exits the loop. Only
        -- an independently matched edge to the header may start another round.
        if p.pending.isSome then out := emit out afterDepth "break"
        out := emit out outerDepth "}"
      return out

def listing (src : Source) (checked : {plan : Layout // plan.check src = true}) (view : View) : String :=
  let plan := checked.val
  let mutLabels := plan.entries.foldl (fun map (pc,r) => match r with
    | .placed id => map.insert id pc
    | _ => map) (Std.HashMap.ofList (plan.anchors.toList.map (fun (pc,id) => (id,pc))))
  let l : Listing := ⟨src,plan,{view with sourceLabels := false},mutLabels,plan.normalReturns⟩
  let fuel := plan.nodes.size+2
  let root := draw l plan.root 0 #[] none l.view fuel
  let rows := plan.entries.foldl (fun acc (_,r) => draw l r 0 (acc.push "") none l.view fuel) root
  let rows := plan.raw.foldl (fun (acc : Array String) (first,stop) => Id.run do
    let mut acc := acc.push "" |>.push "evm {"
    let mut pc := first
    for _ in [:stop-first] do
      if pc ≥ stop then break
      let some row := view.rows[pc]? | break
      acc := emit acc 1 row.sourceText
      pc := pc+row.instruction.size
    return acc.push "}") rows
  String.intercalate "\n" rows.toList

end Decompiler.Reading

namespace Decompiler

def renderRegion (tree : Region) (lines : Array SSA.Line) : String := Id.run do
  if let some src := Reading.source? tree lines then
    if let some layout := Reading.layout? src then
      return Reading.listing src layout (Projection.build tree lines)
  return renderSourceRegion tree lines

end Decompiler
