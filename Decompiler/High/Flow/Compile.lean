import Decompiler.High.Flow.Engine
import Decompiler.High.Flow.Demand

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

/-- A speculative join can hide an enclosing exit or merge the word used
    for an internal return. Retry only after locating the responsible site. -/
private def refineJoins {src} (graph : SourceInfo src) (budget : Nat) :
    Nat → Attempt (Block src 0 [])
  | 0 => compileAt graph {} none [] 0 [] 0 budget
  | n+1 => do
    match ← tried (compileAt graph {} none [] 0 [] 0 budget) with
    | .ok block => return block
    | .error failure =>
      let suspect := failure.suspect <|> failure.blocked.map (fun h => h.pc.toNat)
      match suspect with
      | some target =>
        let skip := graph.excluded.insert target
        let skip := if failure.blocked.isSome then skip.insert failure.pc else skip
        let skip := match failure.blocked.bind Port.exit with
          | some q => skip.insert q.pc.toNat
          | none => skip
        if skip.size == graph.excluded.size then throw failure
        else refineJoins {graph with excluded := skip} budget n
      | none => throw failure

/-- Index a proposed multi-block message builder by its exact entry
    and the physical block containing its terminal instruction. A shared
    target of unrelated code is not enough to suppress a join. This map
    only schedules the search. The ordinary recursive walk must still
    check the local error construction or process its instructions. -/
private def errorExits (img : Graph.Image)
    (errors : Std.HashMap Nat MemoryPresentation.ErrorFrame.Frame) : Std.HashMap Nat Nat := Id.run do
  if errors.isEmpty then return {}
  let mut blocks : Std.HashMap Nat Nat := {}
  for b in img.blocks do
    if let some last := b.lines.back? then
      if last.instruction.opcode == 0xfd then blocks := blocks.insert last.pc b.pc
  let mut exits : Std.HashMap Nat Nat := {}
  for (_,frame) in errors do
    if let some target := blocks[frame.halt]? then
      if target != frame.entry then exits := exits.insert frame.entry target
  return exits

/-- A code image without MSTORE cannot contain a word frame. Test
    decoded instructions so an opcode in a PUSH literal does not start a
    scan. Each scanner remains a source of proposals only. -/
private def withFrames {src} (base : SourceInfo src) (parents : Std.HashMap Nat (List Nat)) :
    SourceInfo src := Id.run do
  let ops := decode src.data.toList
  let hasStores := ops.any (·.opcode == 0x52)
  let wide := ops.any (fun i => 0x70 ≤ i.opcode && i.opcode ≤ 0x7f)
  unless hasStores || wide do return base
  let img := Graph.index src ops
  let base := if wide then {base with nameWords := WordNames.analyze img} else base
  unless hasStores do return base
  let loads := img.ops.any (·.opcode == 0x51)
  let hashes := img.ops.any (·.opcode == 0x20)
  let errors := if loads && img.ops.any (·.opcode == 0xfd) then MemoryPresentation.ErrorFrame.structured img else {}
  let packed := if loads && hashes then MemoryPresentation.PackedHash.analyze img else {}
  let frames := if loads && img.ops.any (fun op => (Graph.callOutputIndex? op.opcode).isSome) then
    Packed.callFrames img parents errors packed else {}
  let keys := if hashes then StorageKeys.analyze img else {}
  return {base with errors,errorExits := errorExits img errors,packed,frames,keys}

def Block.evidence {src} (a : Block src 0 []) : Evidence :=
  ⟨src,⟨[],a.region.body,src.data.toList,.evm64⟩,startRegion a.region⟩

/-- A second checked plan is useful here only if both emitted texts are
    shorter. The occurrence count alone does not account for live values
    passed through a join. The normal publication check still follows. -/
def Block.selectShorter {src} (original alternative : Block src 0 []) : Block src 0 [] :=
  let before := original.evidence.document.texts false
  let after := alternative.evidence.document.texts false
  if after.1.utf8ByteSize < before.1.utf8ByteSize && after.2.utf8ByteSize < before.2.utf8ByteSize then
    alternative
  else original

theorem Block.selectShorter_spec {src} (original alternative : Block src 0 []) :
    original.selectShorter alternative = original ∨
      (original.selectShorter alternative = alternative ∧
       alternative.evidence.document.pretty.utf8ByteSize < original.evidence.document.pretty.utf8ByteSize ∧
       alternative.evidence.document.reading.utf8ByteSize < original.evidence.document.reading.utf8ByteSize) := by
  simp only [selectShorter,Document.texts_eq, Bool.false_eq_true, if_false,
    Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i shorter
    exact Or.inr ⟨rfl,shorter⟩
  · exact Or.inl rfl

/-- Estimate the risk of expanding many copies of a caller. A large
    number of return sites with few shared joins, or contexts close to
    the graph's depth limit, favors proving internal returns first. The
    estimate never authorizes a return or removes an actual destination. -/
private def preferCalls (returns : Std.HashSet Context.Key) (joins exits : Context.Plans) : Bool :=
  returns.size ≥ 1024 &&
    (returns.size > 16 * (joins.exactKeys.size + exits.exactKeys.size) ||
     returns.any (fun (_,args) => args[127]?.isSome))

def analyze (src : ByteArray) : Except Failure (Block src 0 []) := Id.run do
  let targets := IR.Targets.compile src
  let ratios := Context.divisions src
  let (contexts,exits,guards,continuations,parents,points) := Context.regions src targets ratios
  let graph := withFrames {targets,compiled := rfl,contexts,exits,guards,ratios} parents
  let budget := min 262144 (max 4096 (32 * src.size))
  let work := min 1200000 (max 32768 (512 * src.size))
  let compact (allowance : Nat) : Option (Block src 0 []) := Id.run do
    let .ok first left := refineJoins {graph with continuations}
      (min budget 65536) 2 (min work (min allowance 393216)) | return none
    -- The adjacent return may itself occur after many splits. Spend only
    -- the remainder of this attempt on a different placement of the join.
    if first.sites.weight > 16384 && first.sites.count > 4*src.size && left > 0 then
      let early := {graph with continuations,joinAtBranch := true}
      if let .ok smaller _ := refineJoins early (min budget 32768) 1 (min left 65536) then
        if 4*smaller.sites.weight < 3*first.sites.weight then
          return some (first.selectShorter smaller)
    return some first
  -- A smaller path may now close within the first budget while
  -- still duplicating a long caller. A certified shared continuation
  -- is worth retrying only on significant expansion. The comparison
  -- uses actual instruction occurrences and grouped fee costs.
  let choose (block : Block src 0 []) := Id.run do
    -- Inspect the cheap tree metrics first. A small kernel replay can
    -- then reduce without forcing the platform-dependent hash table
    -- used only to suggest alternative layouts for large programs.
    if (block.sites.count > 131072 ||
        (block.sites.weight > 32768 && block.sites.count > 4*src.size) ||
        (block.sites.weight > 24576 && block.sites.count > 6*src.size)) && !continuations.isEmpty then
      -- The first plan is already complete. Limit the optional search in
      -- proportion to its size, even if the full work counter is large.
      if let some shorter := compact (3 * block.sites.weight) then
        if shorter.sites.count > 0 && 4*shorter.sites.weight < 3*block.sites.weight then
          return block.selectShorter shorter
    return block
  let staged := budget > 65536 && preferCalls continuations contexts exits
  if staged then
    match refineJoins graph 65536 5 (min work 393216) with
    | .ok block _ => return .ok (choose block)
    | .error .. =>
      if let some block := compact work then return .ok block
  match refineJoins graph budget 5 work with
  | .ok block _ => return .ok (if staged then block else choose block)
  | .error e _ =>
    -- Give literal returns priority. A sparse switch is a separate
    -- retry, never a guessed list of the most common destinations.
    if e.lost.isSome || e.reason == "unresolved conditional destination" then
      if let .ok block _ := refineJoins {graph with allowIndirect := true}
          (min budget 65536) 2 (min work 196608) then return .ok block
    else if !staged && !continuations.isEmpty && e.reason == "structured instruction budget exhausted" then
      if let some block := compact work then return .ok block
    if e.reason == "structured instruction budget exhausted" ||
        e.reason == "structured search work limit" || e.blocked.isSome then
      if let some block := Routes.demand graph points then return .ok block
    return .error e

def compile (src : ByteArray) : Option (Block src 0 []) := (analyze src).toOption

end Decompiler.High.Flow
