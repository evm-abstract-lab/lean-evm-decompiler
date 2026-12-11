import Decompiler.Projection

namespace Decompiler.Reading.LoopDemand

open EvmSemantics SSA Projection

structure Result where
  entries : Std.HashMap Nat (List Nat) := {}
  results : Std.HashMap Nat (List Nat) := {}
  /-- An ordinary source entry without a discovered predecessor remains an
      explicit physical input. It limits precision locally; it never supplies
      a fabricated value or invalidates unrelated loop-result demand. -/
  boundaries : Std.HashSet Ref := {}

private def insert (table : Std.HashMap Nat (List Nat)) (pc depth : Nat) :=
  let old := table.getD pc []
  if old.contains depth then table else table.insert pc (depth :: old)

/-- A sampled node still denotes its original producer. Its captured operands
    are also dependencies when that sample is printed as an inline expression. -/
private def refs := Reading.Finalize.refs

private def pureWord (op : UInt8) :=
  (Word.unary op).isSome || (Word.binary op).isSome || op == 8 || op == 9

private def inside (summaries : List MemoryByteLoops.Summary) (pc : Nat) : Bool :=
  summaries.any fun summary => summary.header ≤ pc && pc < summary.exitPC

/-- Dependencies of the surviving instruction spelling. A byte-valued RETURN
    does not read its old memory-address operands. CALL still reads gas, target,
    value and the output window; replacing its input bytes does not hide those.
    Unknown forms retain their original inputs rather than guessing them away. -/
private def rowInputs (v : View) (row : Line) : Option (List Ref) := v.readingInputs row

private def scalarInputs (v : View) (pc : Nat) : Option (List Ref) := do
  let row ← v.rows[pc]?
  v.definitionInputs row

private def literalTarget (v : View) (ref : Ref) : Option Nat := do
  match expr v ref with
  | .lit value => some value.toNat
  | .ref (.entry pc depth) =>
    match Reading.Operand.lookup (v.flow.entries.getD pc #[]) depth with
    | some (.literal value) => some value.toNat
    | some (.producer pc) => match v.values[pc]? with
      | some (.lit value,_) => some value.toNat
      | _ => none
    | _ => none
  | _ => none

/-- An opaque transfer also consumes the physical stack's implicit tail.
    `Stack.words` alone is not a complete list of those uses. We therefore do
    not shrink any loop interface whose existing continuation can reach such
    a transfer: its old header/exit parameters and every final result survive.
    The caller supplies the already closed old interfaces, including relay
    parameters. Explicit post-pop words are additional ordinary demand roots.

    This walk does not infer targets. It follows existing CFG edges until the
    first opaque transfer, then preserves the entire loop interface. Missing
    literal/fallthrough edges or exhausted traversal return none, never a claim
    that the unresolved continuation has no uses. -/
private def protectTransfers (v : View) (summaries : List MemoryByteLoops.Summary) :
    Option (Std.HashSet Nat × List Ref) := Id.run do
  let transfers := v.rows.toList.map Prod.snd |>.filter fun row =>
    [0x56,0x57].contains row.instruction.opcode
  let unresolved := transfers.filter fun row =>
    !v.dischargedTargets.contains row.pc && !(row.inputs[0]?.bind (literalTarget v)).isSome
  if unresolved.isEmpty then return some ({},[])
  let mut tails : Std.HashMap Nat Line := {}
  for (_,row) in v.rows.toList do
    if let some owner := v.owners[row.pc]? then
      if (tails[owner]?).all (·.pc < row.pc) then tails := tails.insert owner row
  let mut successors : Std.HashMap Nat (List Nat) := {}
  for (destination,edges) in v.incoming.toList do
    for edge in edges do
      let some owner := v.owners[edge.source]? | return none
      successors := successors.insert owner (destination :: successors.getD owner [])
  let mut preserveAll : Std.HashSet Nat := {}
  let mut exported : List Ref := []
  let budget := min 32768 (4*v.rows.size+1024)
  for summary in summaries do
    let mut pending := [summary.exitPC]
    let mut seen : Std.HashSet Nat := {}
    for _ in [:budget] do
      let pc :: rest := pending | break
      pending := rest
      let some owner := v.owners[pc]? | return none
      if seen.contains owner then continue
      seen := seen.insert owner
      let some last := tails[owner]? | return none
      let op := last.instruction.opcode
      if [0x56,0x57].contains op then
        if let some target := last.inputs[0]?.bind (literalTarget v) then
          if !(v.incoming.getD target #[]).any (·.source == last.pc) then return none
        else if !v.dischargedTargets.contains last.pc then
          let some stack := v.jumpStacks[last.pc]? | return none
          exported := stack.words ++ exported
          preserveAll := preserveAll.insert summary.header
          pending := []
          break
        else if (successors.getD owner []).isEmpty then
          -- A checked reading occurrence discharges this target, but it
          -- does not invent the edge table needed by demand propagation.
          return none
      if !SSA.boundaryAfter last.instruction || op == 0x57 then
        let some next := v.blockEnds[owner]? | return none
        if v.rows.contains next && !(v.incoming.getD next #[]).any (·.source == last.pc) then return none
      pending := successors.getD owner [] ++ pending
    if !pending.isEmpty then return none
  return some (preserveAll,exported)

/-- Recompute demand after loop replacement, before printing either reading
    order. Roots are surviving operations, surviving scalar definitions, and
    the replacement byte producers. Removed physical loop tests/reads/writes,
    their old interfaces and changedDepths are not roots unless an opaque
    continuation requires the original complete interface. Unrelated
    interfaces remain visible and are conservative roots; this pass does not
    redesign all of the surrounding program's block signatures.

    A work item carries an optional *particular* loop whose initial parameters
    it reads. This distinguishes a builder's initial key from a consumer of the
    final key without inventing a new executable IR. An exit result expands
    through exitStack using that initial phase; initial parameters follow the
    external entry only. Other loops reached along that edge remain final uses.

    Unknown references into a removed body, missing required entry wiring and
    a traversal budget failure return none. The caller then retains the old
    interfaces and all cursor updates. This is conservative reading metadata;
    the actual executable stack, memory writes and gas checks are unchanged. -/
def analyze (v : View) (summaries : List MemoryByteLoops.Summary) : Option Result := Id.run do
  if !v.flow.enabled || v.allLive then return none
  let some (preserveAll,exported) := protectTransfers v summaries | return none
  let mut todo : List (Ref × Option Nat) := []
  let push (phase : Option Nat) (used : List Ref) := used.map (·,phase)
  todo := push none exported
  for (_,row) in v.rows.toList do
    if inside summaries row.pc || stackMove row.instruction.opcode || literal row.instruction.opcode then continue
    if v.readingDead.contains row.pc then continue
    if v.flow.dead.contains row.pc && !v.locals.contains row.pc &&
        !v.memoryDisplay.content.loads.contains row.pc then continue
    if pureWord row.instruction.opcode then
      -- A checked finalized graph already closes the real consumers. Keeping
      -- every old declaration as a root would undo that cleanup. Legacy or
      -- incomplete views still retain their displayed definitions.
      if v.finalizeReport.status != .closed then
        if let some expression := v.locals[row.pc]? then todo := push none (refs expression) ++ todo
    else
      let some inputs := rowInputs v row | return none
      todo := push none inputs ++ todo
  for summary in summaries do
    if !v.memoryDisplay.content.captures.contains summary.header then return none
    if !v.identityByteCopy summary || !v.readingDeadCaptures.contains summary.header then
      let some inputs := v.captureInputs summary.header | return none
      todo := push (some summary.header) inputs ++ todo
    if preserveAll.contains summary.header then
      todo := push (some summary.header)
        ((v.depths.getD summary.header []).map (Ref.entry summary.header)) ++ todo
      todo := push none (summary.changedDepths.map (Ref.entry summary.header)) ++ todo
      todo := push none ((v.depths.getD summary.exitPC []).map (Ref.entry summary.exitPC)) ++ todo
  -- Preserve interfaces of independently placed reading pieces. If one still
  -- forwards a loop result, its printed RHS must keep that result defined even
  -- when a larger interface-reduction pass could eventually remove both.
  if v.finalizeReport.status != .closed then
    for (pc,depths) in v.depths.toList do
      if inside summaries pc || summaries.any (·.exitPC == pc) then continue
      todo := push none (depths.map (Ref.entry pc)) ++ todo
  -- Argument discovery may add interfaces for independently placed reading
  -- pieces. Those requested parameters are real emitted uses, not old CFG roots.
  for ref in v.demanded.toList do
    let phase := match ref with
      | .entry pc _ => if summaries.any (·.header == pc) then some pc else none
      | _ => none
    todo := (ref,phase) :: todo
  -- A checked occurrence can require an explicit producer even when its
  -- old opcode operand has disappeared from the byte layout. This is a real
  -- reading use; do not erase it while shrinking a surrounding loop interface.
  for pc in v.pinnedWords.toList do todo := (.word pc,none) :: todo
  let mut aliases : Std.HashMap Nat (Nat × Nat) := {}
  for summary in summaries do
    if summary.kind != .post then continue
    let some edge := v.edge? summary.exitPC summary.backPC | return none
    for depth in summary.changedDepths do
      if let .word pc := edge.stack.peek depth then
        aliases := aliases.insert pc (summary.header,depth)
  let mut result : Result := {}
  let mut seen : Std.HashSet (Ref × Option Nat) := {}
  let budget := min 65536 (128*v.rows.size+2048)
  let mut spent := 0
  for _ in [:budget] do
    let task@(ref,phase) :: rest := todo | return some result
    todo := rest
    if seen.contains task then continue
    seen := seen.insert task
    spent := spent+1
    if spent > budget then return none
    match ref with
    | .word pc =>
      if let some (header,depth) := aliases[pc]? then
        todo := (.entry header depth,none) :: todo
      else
        if inside summaries pc then return none
        let some inputs := scalarInputs v pc | return none
        todo := push phase inputs ++ todo
    | .entry pc depth =>
      let finalCursor := summaries.any fun summary =>
        (summary.exitPC == pc || (summary.header == pc && phase != some pc)) &&
          summary.changedDepths.contains depth
      if v.sourceBoundary pc depth && !finalCursor then
        result := {result with
          entries := insert result.entries pc depth
          boundaries := result.boundaries.insert ref}
        let some sources := v.entrySources pc depth | return none
        todo := push phase sources ++ todo
        continue
      if depth ≥ 1024 then return none
      if let some summary := summaries.find? (·.exitPC == pc) then
        result := {result with entries := insert result.entries pc depth}
        todo := (.entry summary.header depth,none) :: todo
      else if let some summary := summaries.find? (·.header == pc) then
        if phase != some pc && summary.changedDepths.contains depth then
          result := {result with results := insert result.results pc depth}
          let some expression := summary.exitStack[depth]? | return none
          todo := push (some pc) (refs expression) ++ todo
        else
          result := {result with entries := insert result.entries pc depth}
          let some edge := v.edge? pc summary.entryPC | return none
          todo := (edge.stack.peek depth,none) :: todo
      else
        if inside summaries pc then return none
        result := {result with entries := insert result.entries pc depth}
        let incoming := v.incoming.getD pc #[]
        if incoming.isEmpty then
          result := {result with boundaries := result.boundaries.insert ref}
          continue
        for edge in incoming do
          spent := spent+1
          if spent > budget then return none
          todo := (edge.stack.peek depth,phase) :: todo
  return if todo.isEmpty then some result else none

end Decompiler.Reading.LoopDemand
