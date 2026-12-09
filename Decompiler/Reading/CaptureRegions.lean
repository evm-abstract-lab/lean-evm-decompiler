import Decompiler.Projection
import Decompiler.Reading.CaptureJoins
import Decompiler.Reading.CaptureWidths
import Decompiler.Reading.PathNormalization

namespace Decompiler.Reading.CaptureRegions

open EvmSemantics MemoryBytes CaptureJoins

private def expression (view : Projection.View) (join : Nat) (input : Expr) : Expr :=
  let prepared := Projection.byteSnapshotExpr view join input
  ByteCanonical.Scalars.normalize (MemoryBytes.normalize prepared)

private def predicate (view : Projection.View) (join : Nat) (condition : Expr) (taken : Bool) : Expr × Bool :=
  PathNormalization.condition (expression view join) (condition,taken)

private def path (view : Projection.View) (join : Nat) (conditions : Path) : Path :=
  PathNormalization.path (expression view join) conditions

/-- Every returned capture remains at its actual source location. Structured
    branches add their real EVM predicate and polarity. An unrecognized
    transfer is a refusal boundary, not an invitation to move a producer. -/
private def placements (view : Projection.View) (join pc : Nat) (ancestry : Path) :
    Region → Option (List (Nat × Path))
  | .payloadCases _ body => placements view join pc ancestry body
  | .ops code => Id.run do
      if !(code.all fun instruction => !SSA.boundaryAfter instruction) then return none
      let mut current := pc
      let mut result := []
      for instruction in code do
        if view.memoryDisplay.content.captures.contains current then
          result := (current,ancestry) :: result
        current := current+instruction.size
      return some result
  | .seq first rest => do
      return (← placements view join pc ancestry first) ++
        (← placements view join (pc+first.size) ancestry rest)
  | .single key body => do
      let site := pc+key.bytes
      let choice := predicate view join (Projection.operand view site 1) false
      placements view join (site+1) (ancestry ++ [choice]) body
  | .diamond key width no yes => do
      let site := pc+key.bytes
      let condition := Projection.operand view site 1
      let yesPC := site+1+no.size+width+2
      return (← placements view join (site+1)
        (ancestry ++ [predicate view join condition false]) no) ++
        (← placements view join (yesPC+1)
          (ancestry ++ [predicate view join condition true]) yes)
  | .preLoop .. | .postLoop .. =>
      if view.collapsed.contains pc && view.memoryDisplay.content.captures.contains pc then
        some [(pc,ancestry)] else none
  | _ => none

/-- Candidate control regions keep their original condition tree and order.
    `closedEntry` below separately checks outside entry obligations: a Region
    encoding alone does not exclude jumps into its physical interior. -/
private def regions (pc : Nat) : Region → List (Nat × Region)
  | .payloadCases _ body => regions pc body
  | .seq first rest => regions pc first ++ regions (pc+first.size) rest
  | tree@(.single key body) =>
      (pc,tree) :: regions (pc+key.bytes+1) body
  | tree@(.diamond key width no yes) =>
      (pc,tree) :: (regions (pc+key.bytes+1) no ++
        regions (pc+key.bytes+1+no.size+width+3) yes)
  | .preLoop test key _ body => regions (pc+1+instrBytes test+key.bytes+1) body
  | .postLoop _ body => regions (pc+1) body
  | _ => []

private def removedInterior (view : Projection.View) (pc : Nat) : Bool :=
  view.collapsed.toList.any fun (_,summary) => summary.header < pc && pc < summary.exitPC

/-- References are collected from the same surviving typed plans as the
    final use graph. A hidden join is the sole reader allowed here; an exact
    fallback, another consumer, or a physical forwarding slot prevents the
    producer destination from being reused. -/
private def onlyReader (view : Projection.View) (join producer : Nat) : Bool :=
  -- An old capture consumed by a future region edge keeps its own immutable
  -- name. Reusing its destination for another join would leave that edge
  -- argument undefined even when all ordinary byte layouts permit renaming.
  !view.memoryDisplay.content.regionPhis.any (fun phi =>
    phi.incoming.any (fun edge => edge.value.savedSites.contains producer)) &&
  view.memoryDisplay.layouts.toList.all fun (pc,original) =>
    if pc == join || view.readingDead.contains pc || removedInterior view pc ||
        (view.memoryDisplay.content.captures.contains pc && view.readingDeadCaptures.contains pc) then true
    else
      let plan := view.readingBytePlans.getD pc original
      !(plan.values.any fun value => value.savedSites.contains producer)

private def sameWidth (view : Projection.View) (join producer : Nat) (size : Expr) : Bool :=
  match view.readingCaptures[producer]? <|> view.memoryDisplay.content.captures[producer]? with
  | none => false
  | some bytes =>
    let bytes := Projection.byteAnalysisValue view producer bytes
    let facts := view.memoryDisplay.content.commonFacts.getD producer [] ++
      MemoryBytes.CooperativeRange.forExprs view.memoryDisplay.content.scalarBounds bytes.exprs
    match CaptureWidths.width? facts bytes with
    | none => false
    | some width => expression view join width == expression view join size

private def closedEntry (view : Projection.View) (pc : Nat) (tree : Region) : Bool :=
  let hasOpaque := view.rows.toList.any fun (_,row) =>
    [0x56,0x57].contains row.instruction.opcode && !view.dischargedTargets.contains row.pc &&
      !(Projection.operand view row.pc 0 matches .lit _)
  !hasOpaque && view.rows.toList.all fun (site,row) =>
    if row.instruction.opcode == 0x5b && pc < site && site < pc+tree.size then
      (view.incoming.getD site #[]).all fun edge => pc ≤ edge.source && edge.source < pc+tree.size
    else true

private def candidateAt (view : Projection.View) (join : Nat) (input : Value)
    (choices : List (Nat × Region)) : Option (Nat × List Nat) := do
  let candidate ← CaptureJoins.candidate? join input
  let sources := candidate.branches.filterMap (·.source)
  guard (!sources.isEmpty && sources.length ≤ 8)
  guard (sources.all fun (producer,size) =>
    producer != join && ByteQuery.scalarTotal size && onlyReader view join producer &&
    sameWidth view join producer size &&
    !view.memoryDisplay.memory.contains producer && (view.scalarStore producer).isNone &&
    !view.memoryDisplay.buffers.captures.contains producer)
  let branch ← choices.find? fun (pc,tree) => Id.run do
    -- Empty initialization is hoisted only over the already present outer
    -- single-arm region. Every actual producer must match a nonempty leaf's
    -- full relative path; extra or omitted conditions cause refusal.
    let .single key _ := tree | return false
    if !closedEntry view pc tree then return false
    let condition := predicate view join (Projection.operand view (pc+key.bytes) 1) false
    let some found := placements view join pc [] tree | return false
    return candidate.branches.all (Leaf.matches (path view join)
      [(condition.1,!condition.2)] found)
  let .single key _ := branch.2 | none
  return (branch.1+key.bytes,CaptureJoins.sourceSites candidate.branches)

/-- Plan branch-local destinations after byte/alias/demand closure. Captures
    are analyzed as existing values and keep their source read order. The
    leaf's `Candidate.correct` theorem supplies its path projection; the
    placement checker additionally requires exact typed path/width matches and
    no other retained reader of the branch-local name. -/
def plan (view : Projection.View) (pc : Nat) (tree : Region) : Placement := Id.run do
  if view.readingFallback then return {}
  let choices := regions pc tree
  let mut result : Placement := {}
  for (join,input) in view.memoryDisplay.content.captures.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    if view.readingDeadCaptures.contains join then continue
    -- RegionRender omits only this already checked whole-word identity copy.
    -- An ordinary capture or a storage-producing loop still has an actual
    -- evaluation at its source location and cannot become a hidden join.
    let some summary := view.collapsed[join]? | continue
    if !view.identityByteCopy summary then continue
    let some (site,sources) := candidateAt view join input choices | continue
    -- Destinations are one scope-local renaming, not an alias chain. A
    -- hidden continuation cannot itself become another continuation's
    -- producer without composing their placement certificates first.
    if result.targets.contains join || sources.any (fun source =>
        result.targets.contains source || result.joins.contains source) then continue
    let targets := sources.foldl (fun targets producer => targets.insert producer join) result.targets
    let initializers := result.initializers.insert site (join :: result.initializers.getD site [])
    result := {result with
      targets := targets
      joins := result.joins.insert join
      initializers := initializers
      inputs := result.inputs.insert join sources}
  return result

end Decompiler.Reading.CaptureRegions
