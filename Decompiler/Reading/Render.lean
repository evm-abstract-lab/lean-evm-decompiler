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
    (depth : Nat) (out : Array String) (initial := false) (words : Operand.WordSources := #[]) : Array String :=
  let pred := match from_ with | .known [pc] => some pc | _ => none
  match moves v a.dest pred initial a.provided words with
  | some line => RegionText.emit out depth line
  | none => out

private structure Listing where
  source : Source
  layout : Layout
  view : View
  labels : Std.HashMap Nat Nat
  returns : Array Bool
  follows : Array SSA.Origins
  evidence : OperandEvidence
  joins : Std.HashMap Nat Arguments
  namedJoins : Std.HashMap Nat Arguments

/-- The last instruction actually taken on a straight piece. Complex local
    control starts its successor with all certified contexts. Switch arms
    supply their own last comparison, including the final fallthrough. -/
private def lastEdge (s : Piece) : Option Nat :=
  match s.exit with
  | .branch pc .. | .guard_ pc .. | .openJump pc .. => some pc
  | .fixed _ => some (s.endPC-1)
  | .fall _ => match s.body with
    | .ops ops => ops.back?.map fun last => s.endPC-last.size
    | .require_ k _ => some (s.pc+k.bytes)
    | _ => none
  | _ => none

/-- A placed arm prints the real body at its source PC. A label is used only
    for an actual unfollowed edge and always has an independent checked entry. -/
private def draw (l : Listing) (route : Route) (depth : Nat) (out : Array String)
    (from_ : SSA.Origins) (incomingView : View) (pending : Option Arguments) (arrived : Operand.WordSources) :
    Nat → Array String
  | 0 => out
  | fuel+1 => Id.run do
    match route with
    | .label pc => return emit out depth s!"goto L{pc}"
    | .back binder pc =>
      return emit ((Arguments.mk pc {}).emit incomingView from_ depth out (words := arrived)) depth s!"continue loop_{binder}"
    | .leave binder _ =>
      let out := (l.namedJoins[binder]?.map (·.emit incomingView from_ depth out (words := arrived))).getD out
      return emit out depth s!"break join_{binder}"
    | .joined => return (pending.map (·.emit incomingView from_ depth out (words := arrived))).getD out
    | .eof => return emit out depth "stop  // implicit end of code"
    | .placed id =>
      let some p := l.layout.nodes[id]? | return out
      let some s := l.source.pieces[p.pc]? | return out
      let v := if p.binder.isSome then {l.view with assigned := some p.pc}
        else if l.labels.contains id then l.view
        else if incomingView.assigned == some p.pc then incomingView
        else incomingView.atOrigins p.pc from_
      let path := if p.binder.isSome || l.labels.contains id then none else incomingView.memoryPath
      let v := {v with
        regionSources := l.evidence.interior.getD id {}
        memoryPath := path
        memoryEntry := some (p.pc,l.evidence.entries.getD id #[])}
      let v := v.withSources p.pc (l.evidence.entries.getD id #[])
      let outgoing := match s.body with
        | .single .. | .diamond .. => v.afterMoves s.endPC (normalOrigins s.pc s.body)
        | .preLoop .. | .postLoop .. => v.generic
        | _ => v
      let join := l.joins[id]?
      let localJoin := if p.scope.isSome then join else pending
      let silent (r : Route) := r == .joined && localJoin.isNone
      let rs := p.arms.toArray
      let arm (i : Nat) := rs[i]?.getD .joined
      let entered (i : Nat) (edge : Option Nat) (base : View) : View := Id.run do
        let .placed child := arm i | return {base with memoryPath := none}
        let some placed := l.layout.nodes[child]? | return {base with memoryPath := none}
        let next := do
          let t ← v.memoryDisplay.contextWindows
          t.follow path s.pc (← edge) placed.pc (switchArm := s.exit matches .table ..)
        return {base with memoryPath := next}
      let nested (i d : Nat) (o : Array String) := draw l (arm i) d o (normalOrigins s.pc s.body)
        (entered i (lastEdge s) outgoing) localJoin (l.evidence.arms.getD (id,i) #[]) fuel
      let mut out := out
      if let some pc := l.labels[id]? then out := emit out depth s!"L{pc}:"
      let outerDepth := depth
      if let some binder := p.binder then
        let origins := if l.labels.contains id then .unknown else from_
        out := (Arguments.mk p.pc {}).emit incomingView origins depth out true (l.evidence.entries.getD id #[])
        out := emit out depth (s!"loop_{binder}: " ++ "for (;;) {")
      let afterDepth := depth+p.binder.isSome.toNat
      if let some binder := p.joinBinder then out := emit out afterDepth (s!"join_{binder}: " ++ "block {")
      let depth := afterDepth+p.joinBinder.isSome.toNat
      match s.exit with
      | .island _ => out := renderAt {l.view with sourceLabels := true} p.pc depth out s.body
      | .halt => out := renderAt v p.pc depth out s.body
      | .fall _ =>
        out := renderAt v p.pc depth out s.body
        out := nested 0 depth out
      | .fixed _ => out := nested 0 depth (argsAt v p.pc depth out)
      | .branch site _ _ =>
        out := argsAt v p.pc depth out
        if silent (arm 0) then
          out := emit out depth ("if " ++ condition v site false ++ " {")
          out := emit (nested 1 (depth+1) out) depth "}"
        else
          out := emit out depth ("if " ++ condition v site true ++ " {")
          out := nested 0 (depth+1) out
          if silent (arm 1) then out := emit out depth "}"
          else if !routeReturns l.returns (arm 0) then
            -- The taken arm halts, reaches implicit STOP or transfers out.
            -- It has no normal continuation into the not-taken arm.
            out := nested 1 depth (emit out depth "}")
          else
            out := emit out depth "} else {"
            out := emit (nested 1 (depth+1) out) depth "}"
      | .guard_ site pass _ k =>
        out := emit (argsAt v p.pc depth out) depth ("require(" ++ condition v site true ++ ", on_fail {")
        out := emit (nested 1 (depth+1) out) depth "})"
        if !(k matches .literal _) && l.evidence.targets[id]? != some pass then
          let word := ((l.evidence.operands[id]?).bind v.sourceExpr).map (formatExpr v) |>.getD (opcodeParam v site 0)
          out := emit out depth ("if " ++ word ++ s!" != {pass} " ++ "{ " ++ matchDestination word ++ " }")
        out := nested 0 depth out
      | .table cs _ =>
        let word := formatExpr v (operand v p.pc 0)
        out := emit (argsAt v p.pc depth out) depth ("match " ++ word ++ " {")
        let mut testPC := p.pc
        let mut caseView := v
        for (c,i) in cs.toList.zipIdx do
          testPC := testPC+c.size
          out := emit out (depth+1) (displayKey c ++ " => {")
          out := emit (draw l (arm i) (depth+2) out (.known [testPC-1]) (entered i (some (testPC-1)) caseView) localJoin (l.evidence.arms.getD (id,i) #[]) fuel) (depth+1) "}"
          if i+1 < cs.size then caseView := caseView.atEdge testPC (some (testPC-1))
        out := emit out (depth+1) "_ => {"
        out := emit (draw l (arm cs.size) (depth+2) out (.known [testPC-1]) (entered cs.size (some (testPC-1)) caseView) localJoin (l.evidence.arms.getD (id,cs.size) #[]) fuel) (depth+1) "}"
        out := emit out depth "}"
      | .openJump site cond _ _ =>
        out := argsAt v p.pc depth out
        let computed := (operand v site 0).substitute (v.bindings[·]?)
        let word := match (l.evidence.operands[id]?).bind v.sourceExpr with
          | some e => formatExpr v e
          | none => match computed with
            | .lit _ => opcodeParam v site 0
            | e => formatExpr v e
        let fallback := matchDestination word
        if cond then out := emit out depth ("if " ++ condition v site true ++ " {")
        let d := depth+cond.toNat
        match p.targets with
        | [] => out := emit out d fallback
        | [dest] =>
          if l.evidence.targets[id]? != some dest then
            out := emit out d ("if " ++ word ++ s!" != {dest} " ++ "{ " ++ fallback ++ " }")
          out := nested 0 d out
        | targets =>
          out := emit out d ("match " ++ word ++ " {")
          for (dest,i) in targets.zipIdx do
            out := emit out (d+1) (toString dest ++ " => {")
            out := emit (nested i (d+2) out) (d+1) "}"
          out := emit out (d+1) ("_ => " ++ fallback)
          out := emit out d "}"
        if cond then
          let no := arm p.targets.length
          if silent no then out := emit out depth "}"
          else
            out := emit out depth "} else {"
            out := emit (nested p.targets.length (depth+1) out) depth "}"
      if p.joinBinder.isSome then out := emit out afterDepth "}"
      if let some (pc,r) := p.follow then
        let origins := l.follows[id]?.getD .unknown
        let atJoin := if join.isSome then l.view.afterMoves pc origins else l.view
        out := draw l r afterDepth out origins atJoin pending (l.evidence.follows.getD id #[]) fuel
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
  out := out.push (s!"block @{first} " ++ "{")
  let mut pc := first
  for _ in [:stop-first] do
    if pc ≥ stop then break
    let some row := view.rows[pc]? | break
    let name : SSA.Ref → String := fun r => match r with
      | .entry pc d => (BlockArguments.Parameter.mk (.block pc) d).mark
      | .word _ => r.sourceName
    let decoded := do
      let (op,imm) ← EvmSemantics.EVM.Decode.decodeAt src.bytes pc
      guard (op.availableInFork .Osaka)
      return (op,imm)
    let i := IR.Instruction.lower .Osaka decoded
    out := emit out 1 (s!"@{pc} " ++ statementText pc i (row.inputs.map name) (IR.missingAt src.bytes pc))
    pc := pc+row.instruction.size
  return out.push "}"

def listing (src : Source) (checked : {plan : Layout // plan.check src = true}) (view : View)
    (evidence : OperandEvidence) (prepared := false) : String :=
  let view := if prepared then view else withCollapsedExits view
  if view.readingFallback then executableRows (IR.Body.ofBytes src.bytes) else
  let plan := checked.val
  let mutLabels := plan.entries.foldl (fun map (pc,r) => match r with
    | .placed id => map.insert id pc
    | _ => map) (Std.HashMap.ofList (plan.anchors.toList.map (fun (pc,id) => (id,pc))))
  let follows := plan.followOrigins src
  let (joins,namedJoins) := Id.run do
    let mut joins := {}
    let mut named := {}
    for (p,id) in plan.nodes.toList.zipIdx do
      let some (pc,route) := p.follow | continue
      let origins := follows[id]?.getD .unknown
      unless origins matches .known (_::_::_) do continue
      let words := match route with
        | .placed dest => evidence.entries.getD dest #[]
        | _ => evidence.follows.getD id #[]
      let common := ((view.atOrigins pc origins).withSources pc words).bindings
      unless (view.depths.getD pc []).any (fun d =>
          view.needsEntryBinding pc d (common.contains (.entry pc d))) do continue
      let args : Arguments := ⟨pc,common⟩
      joins := joins.insert id args
      if let some binder := p.joinBinder then named := named.insert binder args
    return (joins,named)
  let l : Listing := ⟨src,plan,{view with sourceLabels := false,edgeMoves := true},mutLabels,plan.normalReturns,follows,evidence,joins,namedJoins⟩
  let fuel := plan.nodes.size+2
  let root := draw l plan.root 0 #[] .unknown l.view none #[] fuel
  let rows := plan.entries.foldl (fun acc (_,r) => draw l r 0 (acc.push "") .unknown l.view none #[] fuel) root
  let rows := plan.raw.foldl (fun acc (first,stop) => residual src view acc first stop) rows
  String.intercalate "\n" rows.toList

/-- Control placement and its operand evidence depend only on the source
    and recovered control tree. The word and byte passes can run concurrently. -/
structure StructuredSource where
  source : Source
  layout : { plan : Layout // plan.check source = true }
  evidence : OperandEvidence
  folded : Std.HashSet Nat
  edges : Graph.Hints

def structuredSource (tree : Region) (lines : Array SSA.Line) : Option StructuredSource := do
  let source ← source? tree lines
  let layout ← layout? source
  let evidence := layout.val.operandEvidence source
  return ⟨source,layout,evidence,layout.val.dischargedSites source evidence.targets,layout.val.argumentEdges source⟩

structure StructureJob (tree : Region) (lines : Array SSA.Line) where
  task : Task (Option StructuredSource)
  correct : task.get = structuredSource tree lines

@[noinline] def prepareStructure (tree : Region) (lines : Array SSA.Line) : StructureJob tree lines :=
  ⟨Task.spawn (fun _ => structuredSource tree lines),rfl⟩

end Decompiler.Reading

namespace Decompiler

def renderRegion (tree : Region) (lines : Array SSA.Line) (mode : IR.MemoryMode := .concrete) (flow : IR.DefUse := {})
    (ranges : Option MemoryRangeFlow.Plan := none)
    (display : Option (MemoryPresentation.Plan × IR.DefUse) := none)
    (profile : Reading.Profile := .unrestricted) (job : Option (Reading.StructureJob tree lines) := none) : String := Id.run do
  let prepared := match job with
    | some stored => stored.task.get
    | none => Reading.structuredSource tree lines
  if let some ⟨src,layout,evidence,folded,edges⟩ := prepared then
      -- Collapsing a byte-builder loop can retire a whole formal interface.
      -- Its pins must be recomputed from the previously finalized occurrence.
      let collapses := display.any fun data => !data.1.content.loops.isEmpty
      let view := if collapses then Projection.build tree lines edges folded mode flow ranges display profile
        else Projection.sourceView tree lines edges folded mode flow ranges display profile
      let prepare (view : Projection.View) := Id.run do
        if view.readingFallback then return view
        -- Recompute layout pins from the surviving interfaces. Old pins are
        -- not independent roots: a removed loop cursor cannot keep its own
        -- obsolete entry operand alive forever.
        let unpinned : Projection.View := {view with pinnedWords := {}}
        let mut result := RegionText.withCollapsedExits unpinned.finalize
        if result.readingFallback then return result
        let removedInterior (pc : Nat) := result.collapsed.toList.any fun (_,summary) =>
          summary.header < pc && pc < summary.exitPC
        for (id,words) in evidence.entries.toList do
          let some p := layout.val.nodes[id]? | continue
          if removedInterior p.pc then continue
          for d in result.depths.getD p.pc [] do
            if result.sourceBoundary p.pc d then continue
            if let some (.producer pc) := Reading.Operand.lookup words d then result := result.pinWord pc
        for (_,table) in evidence.interior.toList do
          for (headPC,words) in table.toList do
            if removedInterior headPC then continue
            for d in result.depths.getD headPC [] do
              if result.sourceBoundary headPC d then continue
              if let some (.producer pc) := Reading.Operand.lookup words d then result := result.pinWord pc
        for (id,o) in evidence.operands.toList do
          let some p := layout.val.nodes[id]? | continue
          let some piece := src.pieces[p.pc]? | continue
          -- Use the same target cases as `draw`: a proven singleton target
          -- has no remaining displayed target operand to pin.
          let used := match piece.exit with
            | .guard_ site pass _ key =>
              !(key matches .literal _) && evidence.targets[id]? != some pass &&
                !removedInterior site
            | .openJump site _ _ _ => !removedInterior site &&
              match p.targets with
              | [dest] => evidence.targets[id]? != some dest
              | _ => true
            | _ => false
          if !used then continue
          if let .producer pc := o then result := result.pinWord pc
        result := RegionText.withCollapsedExits result.finalize
        return {result with capturePlacement := Reading.CaptureRegions.plan result 0 tree}
      let emit (result : Projection.View) := Id.run do
        let document := BlockArguments.fragments (Reading.listing src layout result evidence (prepared := true))
        return document
      let view := view.withReadingNames lines
      return if collapses then view.emitArguments emit prepare else view.emitCanonicalArguments emit prepare
  return renderSourceRegion tree lines true mode flow ranges display profile

end Decompiler
