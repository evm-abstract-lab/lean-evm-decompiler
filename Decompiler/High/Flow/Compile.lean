import Decompiler.High.Emission
import Decompiler.High.Flow.Engine
import Decompiler.High.Flow.Demand
import Decompiler.High.Flow.Scaled
import Decompiler.High.Flow.FrameCompile
import Decompiler.High.Layouts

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

/-- Arithmetic needs three references to one wide PUSH before the
    naming pass can save a binding. Between block boundaries, only DUP
    can increase the number of copies. This count is an upper bound for
    scheduling and never authorizes a name or a value. -/
private def sameBlock (i : Instr) : Bool :=
  i.opcode != 0x5b && !IndexedSSA.boundaryAfter i

private def widePush (i : Instr) : Bool :=
  0x70 ≤ i.opcode && i.opcode ≤ 0x7f

private def duplicate (i : Instr) : Bool :=
  0x80 ≤ i.opcode && i.opcode ≤ 0x8f

private def arithmetic (i : Instr) : Bool :=
  1 ≤ i.opcode && i.opcode ≤ 9

@[inline] private def advance (n : Nat) (i : Instr) :=
  if sameBlock i then
    if n == 0 then (widePush i).toNat else if duplicate i then n+1 else n
  else 0

private def reachesUse (n : Nat) : List Instr → Bool
  | [] => false
  | i::ops => (3 ≤ n && arithmetic i) || reachesUse (advance n i) ops

private theorem reachesUse_before (a b : List Instr) (n : Nat)
    (hit : reachesUse (a.foldl advance n) b = true) :
    reachesUse n (a ++ b) = true := by
  induction a generalizing n with
  | nil => exact hit
  | cons i a ih =>
    rw [List.cons_append,reachesUse]
    exact (Bool.or_eq_true ..).mpr (.inr (ih (advance n i) hit))

private theorem across {a : List Instr} (same : a.all sameBlock = true) (n : Nat) :
    n ≤ a.foldl advance n := by
  induction a generalizing n with
  | nil => exact Nat.le_refl _
  | cons i a ih =>
    simp only [List.all_cons,Bool.and_eq_true] at same
    refine Nat.le_trans ?_ (ih same.2 (advance n i))
    unfold advance
    rw [ite_eq_left same.1]
    split <;> (try split) <;> simp_all only [beq_iff_eq] <;> omega

/-- Any wide producer followed by two duplications and arithmetic in
    the same decoded block is considered, even with unrelated intervening
    instructions. The graph still checks the actual operand provenance. -/
private theorem reachesUse_of_window (pre a b c post : List Instr) (start d e op : Instr)
    (wide : widePush start = true) (one : duplicate d = true) (two : duplicate e = true)
    (use : arithmetic op = true)
    (same : (start :: (a ++ d :: (b ++ e :: c))).all sameBlock = true) :
    reachesUse 0 (pre ++ start :: (a ++ d :: (b ++ e :: (c ++ op :: post)))) = true := by
  simp only [List.all_cons,List.all_append,Bool.and_eq_true] at same
  obtain ⟨hs,ha,hd,hb,he,hc⟩ := same
  let s := advance (pre.foldl advance 0) start
  let p := a.foldl advance s
  let q := b.foldl advance (advance p d)
  have positive : 1 ≤ s := by
    unfold s advance
    rw [ite_eq_left hs]
    split <;> (try split) <;> simp_all only [beq_iff_eq,Bool.toNat_true] <;> omega
  have aEnough : 1 ≤ p := Nat.le_trans positive (across ha s)
  have bumped : advance p d = p+1 := by simp [advance,hd,one,show p ≠ 0 by omega]
  have bEnough : 2 ≤ q := Nat.le_trans (by rw [bumped]; omega) (across hb (advance p d))
  have last : advance q e = q+1 := by simp [advance,he,two,show q ≠ 0 by omega]
  have bound : 3 ≤ c.foldl advance (advance q e) :=
    Nat.le_trans (by rw [last]; omega) (across hc (advance q e))
  apply reachesUse_before
  rw [reachesUse,Bool.or_eq_true]
  right
  apply reachesUse_before
  rw [reachesUse,Bool.or_eq_true]
  right
  apply reachesUse_before
  rw [reachesUse,Bool.or_eq_true]
  right
  apply reachesUse_before
  rw [reachesUse,Bool.or_eq_true]
  exact .inl ((Bool.and_eq_true ..).mpr ⟨decide_eq_true bound,use⟩)

/-- Check decoded instructions, including the possibility of a second
    cursor load in another block. A named wide word needs repeated uses
    of its SSA definition in arithmetic, and every frame needs both a
    cursor sample and a reload. No byte inside a PUSH triggers a scan. -/
private def withFrames {src} (base : SourceInfo src) (parents : Std.HashMap Nat (List Nat)) :
    SourceInfo src := Id.run do
  let ops := decode src.data.toList
  let hasStores := ops.any (·.opcode == 0x52)
  let wide := ops.any (fun i => 0x70 ≤ i.opcode && i.opcode ≤ 0x7f) &&
    ops.any (fun i => 1 ≤ i.opcode && i.opcode ≤ 9) &&
    ops.any (fun i => 0x80 ≤ i.opcode && i.opcode ≤ 0x8f)
  unless hasStores || wide do return base
  let keyed := hasStores && ops.any (·.opcode == 0x20)
  let twoLoads := hasStores && ((ops.dropWhile (·.opcode != 0x51)).drop 1).any (·.opcode == 0x51)
  let calls := twoLoads && ops.any (fun i => (Graph.callOutputIndex? i.opcode).isSome)
  let reverts := twoLoads && ops.any (·.opcode == 0xfd)
  unless keyed || calls || reverts || (wide && reachesUse 0 ops) do return base
  let img := Graph.index src ops
  let nameWords := if wide then WordNames.analyze img else {}
  let errors := if reverts then MemoryPresentation.ErrorFrame.structured img else {}
  let packed := if twoLoads && keyed then MemoryPresentation.PackedHash.analyze img else {}
  let frames := if calls then Packed.callFrames img parents errors packed else {}
  let keys := if keyed then StorageKeys.analyze img else {}
  return {base with nameWords,errors,errorExits := errorExits img errors,packed,frames,keys}

def Block.evidence {src} (a : Block src 0 []) : Evidence :=
  ⟨src,⟨[],a.region.body,src.data.toList,.evm64⟩,startRegion a.region⟩

/-- The exact reverse path to each arm of the emitted dispatcher.
    Only synthetic label tests are traversed. -/
def SiteTree.routes : SiteTree → List Layouts.RegionPath
  | .multiEntry _ branches => collect [] branches []
  | _ => []
where
  collect (p : List Nat) : SiteTree → List Layouts.RegionPath → List Layouts.RegionPath
    | .choice left right, tail => collect (1::p) left (collect (2::p) right tail)
    | .routed _ tag kept _,tail => ⟨tag,kept,p⟩::tail
    | _,tail => tail

def Block.observations {src} (block : Block src 0 []) :=
  Layouts.observations block.region.body block.sites.tree.routes

/-- A shared menu can move a read out of an entry branch. Prefer the
    original structured program if the analysis can no longer follow it. -/
def Block.preferShared {src} (first shared : Block src 0 []) : Block src 0 [] :=
  if Layouts.covers shared.observations first.observations then shared else first

theorem Block.preferShared_keeps {src} (first shared : Block src 0 []) :
    ∀ fact ∈ first.observations, fact ∈ (first.preferShared shared).observations := by
  unfold preferShared
  split
  · exact (Layouts.covers_iff ..).mp (by assumption)
  · exact fun _ h => h

/-- A second checked plan is useful here only if both emitted texts are
    shorter. The occurrence count alone does not account for live values
    passed through a join. The normal publication check still follows. -/
def Block.selectShorter {src} (original alternative : Block src 0 []) : Block src 0 [] :=
  let before := Emission.texts original.evidence.document false
  let after := Emission.texts alternative.evidence.document false
  if after.1.utf8ByteSize < before.1.utf8ByteSize && after.2.utf8ByteSize < before.2.utf8ByteSize then
    alternative
  else original

theorem Block.selectShorter_spec {src} (original alternative : Block src 0 []) :
    original.selectShorter alternative = original ∨
      (original.selectShorter alternative = alternative ∧
       alternative.evidence.document.pretty.utf8ByteSize < original.evidence.document.pretty.utf8ByteSize ∧
       alternative.evidence.document.reading.utf8ByteSize < original.evidence.document.reading.utf8ByteSize) := by
  simp only [selectShorter,Emission.texts_spec,Document.texts_eq, Bool.false_eq_true, ite_false,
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

/-- In a recursive arithmetic helper, merging at the division's own
    backward return can discard the interval needed at the next test.
    Prefer sharing forward calls from its callers. The return address,
    argument layout and every returning arm are checked as usual. -/
private def forwardCalls (src : ByteArray) (targets : IR.Targets)
    (entries : Std.HashSet Context.Key) : Std.HashSet Context.Key := Id.run do
  let mut checked : Std.HashSet Nat := {}
  let mut forward : Std.HashSet Nat := {}
  for (pc,_) in entries do
    if checked.contains pc then continue
    checked := checked.insert pc
    if src[pc-1]? != some 0x56 then continue
    for width in [1,2,3] do
      if pc < width+2 then continue
      let some (.Push k,some (dest,n)) := Fetch.decode src (pc-(width+2)) | continue
      if k.width.val == width && n == width && dest.toNat > pc && targets.accepts dest.toNat then
        forward := forward.insert pc
        break
  return entries.filter fun k => forward.contains k.1

private def needsSharing (issue : Failure) : Bool :=
  issue.blocked.isSome || issue.reason == "structured instruction budget exhausted" ||
    issue.reason == "structured search work limit"

/-- Control-flow joins and loop exits need a transfer. A message
    proposal can also consult incoming edges to a fallthrough label.
    A matching byte inside a PUSH may conservatively retain the full
    analysis. The fast path still checks every actual instruction. -/
private def needsRegions (b : UInt8) : Bool :=
  b == 0x56 || b == 0x57 || (Graph.callOutputIndex? b).isSome

private theorem noTransfer {src : ByteArray} (skip : src.data.any needsRegions = false)
    {i : Instr} (decoded : i ∈ decode src.data.toList) :
    i.opcode ≠ 0x56 ∧ i.opcode ≠ 0x57 ∧ Graph.callOutputIndex? i.opcode = none := by
  have used : i.opcode ∈ src.data.toList := by
    rw [← decode_encode src.data.toList]
    exact List.mem_flatMap.mpr ⟨i,decoded,by simp [Instr.encode]⟩
  have no := Array.any_eq_false'.mp skip i.opcode (by simpa using used)
  simpa [needsRegions,and_assoc] using no

/-- The caller may compare two finished programs when the raw cost
    estimates are close. Do no extra work on a failed coverage check.
    Each competing block goes through the finisher at most once. -/
def Block.comparePrepared {src} {α : Type} (first shared : Block src 0 [])
    (finish : Block src 0 [] → α) (prefer : α → α → Bool) : α :=
  if Layouts.covers shared.observations first.observations then
    let a := finish first
    let b := finish shared
    if prefer a b then b else a
  else finish first

theorem Block.comparePrepared_keeps {src} {α : Type} (first shared : Block src 0 [])
    (finish : Block src 0 [] → α) (prefer : α → α → Bool) :
    ∃ chosen, (chosen = first ∨ chosen = shared) ∧
      first.comparePrepared shared finish prefer = finish chosen ∧
      ∀ fact ∈ first.observations, fact ∈ chosen.observations := by
  unfold comparePrepared
  split
  · rename_i ok
    dsimp only
    split
    · exact ⟨shared,.inr rfl,rfl,(Layouts.covers_iff ..).mp ok⟩
    · exact ⟨first,.inl rfl,rfl,fun _ h => h⟩
  · exact ⟨first,.inl rfl,rfl,fun _ h => h⟩

/-- A scale may be followed by an immediate base before the addition.
    This bounded lookback only schedules a retry on a failed transfer.
    A byte inside an immediate cannot authorize the proposed step. -/
private def scaledTransfer (src : ByteArray) (pc : Nat) : Bool :=
  (pc > 0 && src[pc-1]? == some 0x1b) ||
    (pc ≥ 2 && src[pc-1]? == some 0x01 &&
      (src[pc-2]? == some 0x1b || (List.range' 1 32).any fun w =>
        pc ≥ w+3 && src[pc-w-3]? == some 0x1b &&
          pushWidth (src[pc-w-2]?.getD 0) == w))

/-- Every complete PUSH1 through PUSH32 between a shift and the ADD
    directly before the transfer is considered, irrespective of its data.
    The step builder still has to check actual decoding and stack values. -/
private theorem scaledTransfer_of_push {src : ByteArray} {j w : Nat}
    (positive : 0 < w) (fits : w ≤ 32) (shift : src[j]? = some 0x1b)
    (width : pushWidth (src[j+1]?.getD 0) = w) (add : src[j+w+2]? = some 0x01) :
    scaledTransfer src (j+w+3) = true := by
  simp only [scaledTransfer,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine .inr ⟨⟨by omega,add⟩,.inr ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨w,by rw [List.mem_range'_1]; omega,?_⟩
  rw [show j+w+3-w-3 = j by omega,show j+w+3-w-2 = j+1 by omega]
  simp [width,shift]

/-- Select a single checked walk. A proposal covering an earlier cursor
    takes precedence over a local read after an adjacent return. -/
private def tableRetry? {src} (graph : SourceInfo src) (lost : Nat) :
    Option (Nat → Attempt (Block src 0 [])) := do
  if let some build := FrameCompile.relative? graph lost then return build
  if let some build := FrameCompile.masked? graph lost then return build
  let windows := MemoryTable.returning graph lost
  guard (!windows.isEmpty)
  return fun budget => refineJoins {graph with allowIndirect := true,tableWindows := windows} budget 2

private theorem tableRetry_prefers_relative {src} (graph : SourceInfo src) (lost : Nat)
    {build} (ready : FrameCompile.relative? graph lost = some build) :
    tableRetry? graph lost = some build := by
  simp [tableRetry?,ready]

def analyzeUsing {α : Type} (src : ByteArray) (finish : Block src 0 [] → α)
    (prefer : α → α → Bool) (upgrade : α → (Unit → α) → α := fun next _ => next) :
    Except Failure α := Id.run do
  let targets := IR.Targets.compile src
  let (ratios,reloads) := Context.hints src
  -- On a large image the ordinary unrestricted destination set already
  -- exceeds the sparse-switch limit. The same pass and checks apply
  -- when a single reload is reached in the normal failure path below.
  let early := reloads.filter (fun _ => targets.index.size > 32)
  if let some pc := early then
    let plain : SourceInfo src := {targets,compiled := rfl,contexts := {}}
    if let some block := FrameCompile.recover plain pc then return .ok (finish block)
  let (contexts,exits,guards,continuations,parents,points) :=
    if src.data.any needsRegions then Context.regions src targets ratios
    else ({},{},{},{},{},⟨#[],#[],#[],#[],by simp⟩)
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
    -- A second plan has a 65536-unit ceiling. If even an average
    -- sixteen units per context would overflow it, prefer the program
    -- already checked. This scheduling rule is never used on a miss.
    if block.sites.weight > 24576 && points.states.size * 16 ≤ min budget 65536 &&
        ((block.sites.weight > 32768 && block.sites.count > 4*src.size) ||
         block.sites.count > 6*src.size) && !continuations.isEmpty then
      -- The first plan is already complete. Limit the optional search in
      -- proportion to its size, even if the full work counter is large.
      if let some shorter := compact (3 * block.sites.weight) then
        if shorter.sites.count > 0 && 5*shorter.sites.weight < 4*block.sites.weight then
          return finish (block.selectShorter shorter)
    -- Keep the ordinary tree whenever it fits without substantial
    -- path duplication. Try a local return before a whole dispatch loop.
    let n := block.sites.count
    let w := block.sites.weight
    -- Even a modest input expansion can be dominated by a few heavily
    -- duplicated blocks. A small context graph and a high number of
    -- instructions per node justify a bounded attempt in this case.
    -- An invariant loop suffix shortens each frame without reducing
    -- the number of callers. Also consider sharing when repeated call
    -- contexts would still emit more than two sites per source byte.
    let frequent := n > 8*points.states.size
    let reused := continuations.size ≥ 1024 && frequent && n > 2*src.size
    let compact := decide (2*n ≤ 5*src.size) && !reused
    let dense := points.states.size ≤ 1536 && frequent
    if w > 384 && (!compact || (2*n > 3*src.size && dense)) then
      -- Try the flat menu first. A local join can prevent its enclosing
      -- menu from closing, even when the flat search succeeds cheaply.
      if let some (regions,left) := Routes.demandWithin graph points (some w) compact false false then
        let cheaper := if compact then 10*regions.sites.weight ≤ 7*w
          else 3*regions.sites.weight < 2*w
        if cheaper then
          -- The compact case alone admits the narrow margin between
          -- the two cutoffs. Shared dispatch can prevent subsequent
          -- loop outlining. Use the finished readings in this case.
          if compact && 2*w ≤ 3*regions.sites.weight then
            return block.comparePrepared regions finish prefer
          -- A shared decoder can hide argument evidence in a large
          -- dispatch. Keep any successful first layout. If it loses
          -- observations, spend only unused work on internal calls
          -- with local joins. Defer the original tree only when both
          -- occurrence measures shrink and the new layout covers it.
          if w > 32768 && n > 4*src.size && points.states.size ≤ 4096 &&
              (points.successors[0]?.getD [])[2]?.isSome then
            if Layouts.covers regions.observations block.observations then return finish regions
            if let some (nested,_) := Routes.demandWithin graph points (some w) false true true left then
              if 5*nested.sites.weight < 4*w && 5*nested.sites.count < 4*n &&
                  Layouts.covers nested.observations block.observations then
                return upgrade (finish nested) (fun _ => finish block)
            return finish block
          return finish (block.preferShared regions)
      -- A large flat menu can still duplicate a long successor at each
      -- branch. Only retry that case, retaining the same coverage gate.
      if points.states.size > 4096 && w > 32768 && n > 4*src.size then
        if let some regions := Routes.demand graph points (some w) false true then
          if 5*regions.sites.weight < 4*w then return finish (block.preferShared regions)
    return finish block
  -- A small routine with as many return contexts as instructions
  -- can expand the ordinary search before it reaches the first exit.
  -- On larger images try the normal joins first. The split remains
  -- available on a miss without changing an already closed body.
  let canSplit := !ratios.tests.isEmpty && continuations.size ≥ 1024 &&
    points.states.size < Context.graphLimit src
  let earlySplit := canSplit && 2*continuations.size ≥ src.size
  let splitCalls := fun _ : Unit => Id.run do
    let forward := forwardCalls src targets continuations
    if !forward.isEmpty && forward.size < continuations.size then
      if let .ok block _ := refineJoins {graph with continuations := forward}
          (min budget 65536) 2 (min work 393216) then return some block
    return none
  if earlySplit then
    if let some block := splitCalls () then return .ok (finish block)
  let staged := budget > 65536 && preferCalls continuations contexts exits
  if staged then
    match refineJoins graph 65536 5 (min work 393216) with
    | .ok block _ => return .ok (choose block)
    | .error .. =>
      if let some block := compact work then return .ok (finish block)
  match refineJoins graph budget 5 work with
  | .ok block _ => return .ok (if staged then finish block else choose block)
  | .error e _ =>
    if canSplit && !earlySplit then
      if let some block := splitCalls () then return .ok (finish block)
    let mut unusedTable := false
    -- Give literal returns priority. A sparse switch is a separate
    -- retry, never a guessed list of the most common destinations.
    if e.lost.isSome || e.reason == "unresolved conditional destination" then
      let sparse := refineJoins {graph with allowIndirect := true}
        (min budget 65536) 2 (min work 196608)
      if let .ok block _ := sparse then return .ok (finish block)
      if e.lost.isSome then
        let windows := MemoryTable.windows graph e.pc
        if windows.isEmpty then unusedTable := true
        else
          if let .ok block _ := refineJoins {graph with allowIndirect := true,tableWindows := windows}
              (min budget 65536) 2 (min work 196608) then return .ok (finish block)
        if early.isNone then
          if let some block := FrameCompile.recover graph e.pc then return .ok (finish block)
      if let .error issue _ := sparse then
        -- The sparse pass itself may reveal many distinct targets
        -- sharing a large successor. Split that successor only once.
        if needsSharing issue then
          -- A byte immediately before a computed jump is a scheduling
          -- hint only. Never bypass a concrete continuation conflict.
          let byteSwitch := issue.blocked.isNone && e.pc > 0 && src[e.pc-1]? == some 0x1a
          if let some block := Routes.tupleEntries graph points byteSwitch then return .ok (finish block)
    else if !staged && !continuations.isEmpty && e.reason == "structured instruction budget exhausted" then
      if let some block := compact work then return .ok (finish block)
    let mut saturated := none
    if needsSharing e then
      -- The size of the hint graph schedules the two checked alternatives.
      -- Preserve the first successful layout. A truncated graph does not
      -- preclude a small family of reachable interfaces, and a complete
      -- one can still benefit from tracking internal returns separately.
      let shared := fun _ : Unit => Routes.SharedReturns.recover graph points
      let regions := fun _ : Unit => Routes.demand graph points
      let candidate := if points.states.size == Context.graphLimit src then
          shared () <|> regions ()
        else regions () <|> shared ()
      if let some block := candidate then return .ok (finish block)
      match Routes.SharedReturns.extended graph points budget work with
      | some (.ok block) => return .ok (finish block)
      | some (.error count) => saturated := some count
      | none => pure ()
      if let some block := Routes.SharedReturns.series graph points budget work then return .ok (finish block)
    -- A signed re-entry can grow the tentative stack without bound
    -- when an intervening rounded quotient has lost its sign.
    if let some block := Routes.Scaled.recover graph withFrames then return .ok (finish block)
    -- Only attempt a new menu after every earlier plan failed. Keep the
    -- original diagnostic if the proposed transfers cannot all be proved.
    if let some block := Routes.demandReturn graph points e then return .ok (finish block)
    -- A schedule can come from an opcode-shaped byte in a PUSH.
    -- The region producer validates the instructions and all targets.
    if (e.lost.isSome || e.reason == "unresolved conditional destination") &&
        scaledTransfer src e.pc then
      let strided := {graph with allowIndirect := true, scaledTargets := true}
      match refineJoins strided (min budget 65536) 2 (min work 196608) with
      | .ok direct _ =>
        -- Do not introduce a dispatch loop for a short, acyclic switch.
        -- A larger tree can repeat whole tails. Compare final readings
        -- and preserve every observed argument before sharing them.
        if direct.sites.count > src.size then
          if let some shared := Routes.dispatchEntries strided points then
            return .ok (direct.comparePrepared shared finish prefer)
        return .ok (finish direct)
      | .error issue _ =>
        if needsSharing issue then
          if let some shared := Routes.dispatchEntries strided points then
            return .ok (finish shared)
    if let some count := saturated then
      if let some block := Routes.SharedReturns.helpers graph count budget work then
        return .ok (finish block)
    if needsSharing e then
      if let some block := Routes.SharedReturns.reentry graph points budget work then
        return .ok (finish block)
    -- Only an unused table attempt is available here. Preserve every
    -- earlier success, including the existing memory-frame candidates.
    if unusedTable then
      if let some build := tableRetry? graph e.pc then
        if let .ok block _ := build (min budget 65536) (min work 196608) then
          return .ok (finish block)
    return .error e

def analyze (src : ByteArray) : Except Failure (Block src 0 []) :=
  analyzeUsing src id (fun _ _ => true)

def compile (src : ByteArray) : Option (Block src 0 []) := (analyze src).toOption

end Decompiler.High.Flow
