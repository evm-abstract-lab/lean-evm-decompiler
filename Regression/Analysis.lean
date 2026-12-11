import Decompiler
import Decompiler.Proof.Debug
import Regression.Memory
import Regression.MemoryObjectReading
import Regression.PackedHashReading
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Decompiler EvmSemantics

namespace Regression

open Lean Elab Command in
run_cmd do
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  for name in [``decompile_sound, ``decompile_hir_sound, ``decompile_correct, ``decompile_admitted, ``decompile_execution_correct,
      ``Proof.LanguageBoundary.soundFor_iff, ``Proof.LanguageBoundary.execution_correct,
      ``Proof.native_step, ``Proof.successor_mem, ``IR.Targets.accepts_compile, ``HaltOp.decode_opcode, ``HaltOp.opcode_of_decode, ``Reading.Layout.resume_sound, ``Reading.Operand.atPC_sound,
      ``Reading.Operand.call_suffix, ``Reading.Operand.caller_effect_sound, ``Reading.Operand.prefix_sound,
      ``Reading.Operand.frame_sources_sound, ``Reading.Operand.source_trace_sound, ``Reading.certified_source_choice, ``Reading.Operand.source_meet_sound, ``Reading.Operand.source_covers_sound,
      ``Reading.Operand.terminal_no_continuation, ``BlockArguments.bind_exact, ``Reading.certified_choice, ``Reading.Operand.target_sound, ``Reading.Operand.meet_sound, ``Reading.Operand.covers_sound, ``Reading.Source.fragment_image, ``Expr.substitute_sound, ``Machine.step_eq_reference, ``Machine.revertView_bytes, ``Region.encode_extent, ``BranchOperand.literal_value, ``BranchOperand.computed_value,
      ``TailCopy.matches_source, ``Expr.reduceBinary, ``Expr.reduceUnary, ``Expr.predicate_sound,
      ``SSA.Stack.argument_live, ``SSA.Stack.parallel_argument, ``SSA.Origins.join_covers, ``SSA.common?,
      ``Reading.detached_barrier, ``Reading.detached_no_target, ``SSA.choose_group, ``validRing_edge, ``selectWord_cons, ``Failure.closed_ends_in_revert, ``Payload.forwarded_byte, ``Payload.exact_sound, ``Graph.Words.accepts_iff_contains, ``Graph.Words.finiteTransfer_sound, ``Graph.Words.join_sound, ``Graph.Words.widen_sound,
      ``Graph.Heap.merge_word_sound, ``Graph.Heap.merge_byte_sound, ``Graph.Address.eval_add, ``Graph.Address.disjoint_sound,
      ``Graph.Aliases.outside_write_sound, ``Graph.writeReturn_outside,
      ``MemoryRange.Range.add_sound, ``MemoryRange.Range.sub_sound, ``MemoryRange.Range.mul_sound,
      ``MemoryRange.Range.div_sound, ``MemoryRange.Range.land_sound, ``MemoryRange.Range.lt_sound,
      ``MemoryRange.Range.eq_sound, ``MemoryRange.Range.isZero_sound,
      ``MemoryRange.Range.refineLt_sound, ``MemoryRange.Range.refineLe_sound,
      ``MemoryRange.Range.disjoint_sound, ``MemoryRange.Range.widen_contains,
      ``MemoryRange.allocation32_value, ``MemoryRange.allocation32_header_disjoint,
      ``Reading.ConstantBytes.materialize?, ``MemoryPresentation.ConstantWindow.errorString?_exact,
      ``MemoryObjects.Copy.apply_source,
      ``MemoryObjects.WordFrame.apply_source,
      ``MemoryObjects.WordFrame.ordinary_data,
      ``MemoryObjects.Forward.disjoint_sound,
      ``MemoryObjects.Forward.skip_write,
      ``MemoryObjects.Sum.same_eval,
      ``MemoryObjects.ReturnWords.Output.decode_source,
      ``MemoryObjects.WordMoves.apply_source,
      ``MemoryObjects.WordArrays.Reserve.apply_source,
      ``MemoryObjects.DynamicABI.Packet.apply_source,
      ``MemoryObjects.OutputBuffer.Value.read_source,
      ``MemoryObjects.OutputBuffer.Value.cursor_source,
      ``MemoryObjects.JoinedBytes.word_source,
      ``MemoryRangeFlow.Plan.entry, ``MemoryRangeFlow.Plan.closed, ``prepareReading_hir] do
    let deps ← collectAxioms name
    unless deps.all allowed.contains do throwError "unexpected axioms in {name}: {deps}"

/-- Dropping a subtraction by 1 cannot enter the verified pure expression pass. -/
example : ¬∃ r : Expr.Rewrite (.binary 0x03 (.ref (.word 0)) (.lit 1)), r.val = .ref (.word 0) := by
  rintro ⟨⟨e,proof⟩,h⟩
  change e = .ref (.word 0) at h
  subst e
  have wrong := proof (fun _ => (5 : UInt256))
  exact (by decide : (some (5 : UInt256)) ≠ some (UInt256.sub 5 1)) wrong

private def check (s : String) (b : Bool) : IO Unit := unless b do throw (IO.userError s)

private def analysisOf (s : String) : Graph.Analysis :=
  let b := Hex.hexToBytes s
  Graph.analyze (Graph.index b (decode b.toList))

def analysis : IO Unit := do
  Memory.run
  for (code,pc,target) in [
      ("60075f525f51565b00",6,7), ("600c5f52600e601f535f51565b005b5f5ffd",11,14),
      ("60075f555f54565b00",6,7), ("600733553354565b00",6,7), ("60075f5d5f5c565b00",6,7),
      ("5f5f526001600f601f395f51565b000d",12,13)] do
    let a := analysisOf code
    check s!"word/byte/slot/copy facts at {pc}" (a.hints.getD pc [] == [target])
  let unknown := Graph.Words.any
  let masked := Graph.Words.transfer 0x16 [unknown, .one 0x0f]
  check "known-zero bits" (masked.accepts 7 && !masked.accepts 16)
  let stride := Graph.Words.transfer 0x02 [unknown, .one 32]
  let offset := Graph.Words.transfer 0x01 [stride, .one 3]
  check "modular offset" (offset.accepts 35 && !offset.accepts 34)
  let mut heap : Graph.Heap := {}
  heap := heap.step 0x55 [.one 1,.one 7] .empty
  check "persistent and transient planes alias" ((heap.read 0x5c [.one 1]) == .any)
  check "external call invalidation" (((heap.step 0xf1 [] .empty).read 0x54 [.one 1]) == .any)
  check "unknown write failed to invalidate slots" (((heap.step 0x55 [.any,.one 9] .empty).read 0x54 [.one 1]) == .any)
  let symbolic := analysisOf "600c33556007565b335456005b00"
  check "cross-block symbolic slot" (symbolic.hints.getD 10 [] == [12])
  let clobber := analysisOf "601033556001345533545600000000005b00"
  check "possibly aliasing symbolic write" ((clobber.hints.getD 10 []).isEmpty)
  let a := analysisOf "3460056006015760075f555b005b5f5ffd"
  let cold := Graph.analyzeWithFuel a.image 0
  let tree := Structure.recover a
  let rawTree := Structure.recover cold
  let summarize (r : Region) := counts {executable := IR.Body.ofBytes a.image.code, layout := r, sourceSSA := #[]}
  check "budgeted structuring dropped physical input"
    ((Structure.recoverWithBudget a .dispatcher 0).lower 0 == some a.image.ops.toList)
  check "budget left stale closure" (!cold.worklistDrained && cold.hints.isEmpty)
  check "structurer did not consume computed-target facts"
    ((summarize tree).single == 1 && (summarize rawTree).single == 0)
  check "missing local producer proof" ((summarize tree).checkedProducers == 1)
  let recipe := #[⟨0x60,[5]⟩,⟨0x60,[6]⟩,op 1]
  check "wrong target accepted for pure producer" ((BranchOperand.computed recipe).push 13).isNone
  check "incoming stack used as a constant" (Target.result #[op 1]).isNone
  check "cold and warm layouts differ" (rawTree.lower 0 == tree.lower 0 && tree.lower 0 == some a.image.ops.toList)
  let key := ⟨0x60,[1]⟩
  let cases : List WordCase := [⟨key,1,7⟩,⟨key,1,19⟩]
  check "later selector shadowed its first occurrence" (selectWord cases 1 == some 7 && selectWord cases 2 == none)
  let label := op 0x5b
  let forged : Region := .seq (.cloneJump false 1 ⟨3,#[label,op 0xfd]⟩) (.ops #[label,op 0x00])
  check "forged copy accepted" (forged.lower 0).isNone
  let fallthrough : Region := .seq (.failPath (.literal 1) (.ops #[op 0x00])) (.ops #[label])
  check "normal termination accepted inside a failure certificate" (fallthrough.lower 0).isNone
  let badLabel : Region := .seq (.jump true 1 4) (.ops #[⟨0x60,[0x5b]⟩])
  check "PUSH immediate accepted as a region label" (badLabel.lower 0).isNone
  let wrongSite := Region.payloadCases [(0,[[0x42]])] (.ops #[op 0x00])
  check "payload attached to STOP" (wrongSite.lower 0).isNone
  let badHints : Region := .indirect false ⟨[99],[]⟩
  check "named nonexistent label in a dispatcher" (badHints.lower 0).isNone
  let forgedCases : Region := .dispatcher #[⟨1,#[label,op 0x00],{}⟩]
  check "forged dispatcher source PC" (forgedCases.lower 0).isNone
  check "payload used uninitialized bytes" (Payload.bytes #[⟨0x60,[1]⟩,op 0x5f]).isNone
  let a := analysisOf "5f35600a57600f600d565b60115b565b005b00"
  let cases := a.dispatch 14
  check "lost separate branch-entry contexts" (cases.targets == [15,17] && cases.arms.length == 2)
  check "runtime context reads the site stack"
    (cases.select [UInt256.ofNat 15] == [15] && cases.select [UInt256.ofNat 17] == [17] &&
     cases.select [UInt256.ofNat 999] == [15,17])

private def sourceWords (text : String) : List Nat :=
  ((text.map fun c => if c.isAlphanum || c == '_' then c else ' ').splitOn " ").filterMap
    fun token => if token.startsWith "v" then (token.drop 1).toString.toNat? else none

private def codePart (line : String) : String :=
  (((line.splitOn "/*").head!).splitOn "//").head!

/-- Collect complete source-word identifiers once. A source-PC comment or
    the prefix of a longer identifier is not a surviving read or definition. -/
private def printedWords (listing : String) : Std.HashSet Nat :=
  Std.HashSet.ofList ((listing.splitOn "\n").flatMap fun line => sourceWords (codePart line))

/-- Every printed reference to a source word must have a visible definition,
    including references forwarded through several unnamed stack entries. -/
private def definedWords (listing : String) : Bool := Id.run do
  let mut reads : Std.HashSet Nat := {}
  let mut definitions : Std.HashSet Nat := {}
  for line in listing.splitOn "\n" do
    let code := codePart line
    for pc in sourceWords code do reads := reads.insert pc
    -- The CALL result and a parallel block interface bind their source words
    -- on the left of one simultaneous assignment. A word mentioned only in
    -- that assignment's RHS is still a use and must have another definition.
    if let lhs::_::_ := code.splitOn " = " then
      for pc in sourceWords lhs do definitions := definitions.insert pc
  return reads.toList.all definitions.contains

/-- Block-local display names must refer to a materialized argument. Some
    instructions define several variables with simultaneous assignment. -/
private def definedLocals (listing : String) : Bool := Id.run do
  let names (s : String) := ((s.map fun c => if c.isAlphanum then c else ' ').splitOn " ").filter fun word =>
    let stem := String.ofList (word.toList.reverse.dropWhile Char.isDigit).reverse
    ["local","value","returnEnd","revertEnd","returnOffset","revertOffset","returnSize","revertSize",
     "memoryOffset","storageKey","jumpTarget"].contains stem
  let mut live : Std.HashSet String := {}
  let mut defined : Std.HashSet String := {}
  for line in listing.splitOn "\n" do
    let code := (((line.splitOn "/*").head!).splitOn "//").head!
    for name in names code do live := live.insert name
    if let lhs::_::_ := code.splitOn " = " then
      for name in names lhs do defined := defined.insert name
  return live.toList.all defined.contains

/-- A retained scalar memory field needs a visible assignment. In particular,
    a raw MSTORE or a source-PC annotation cannot define a later `mem64` use.
    Reuse the real corpus listings so this also checks budgeted analysis. -/
private def definedMemoryFields (listing : String) : Bool := Id.run do
  let mut reads : Std.HashSet Nat := {}
  let mut definitions : Std.HashSet Nat := {}
  for line in listing.splitOn "\n" do
    let code := (((line.splitOn "/*").head!).splitOn "//").head!
    for tail in (code.splitOn "mem").drop 1 do
      let (digits,rest) := tail.toList.span Char.isDigit
      if let some offset := (String.ofList digits).toNat? then
        reads := reads.insert offset
        if [' ','=',' '].isPrefixOf rest then definitions := definitions.insert offset
  return reads.toList.all definitions.contains

/-- Count actual read-point value substitutions by source PC, independently
    of layout duplication. Candidate preimages with a memory fallback are
    not unconditional value substitutions and must not inflate this count. -/
private def capturedMemoryReads (listing : String) : Std.HashSet Nat := Id.run do
  let mut sites := {}
  for line in listing.splitOn "\n" do
    let [lhs,rhs] := line.trimAscii.toString.splitOn " = mem" | continue
    if !lhs.startsWith "v" || (rhs.toList.takeWhile Char.isDigit).isEmpty then continue
    if let some pc := lhs.drop 1 |>.toString.toNat? then sites := sites.insert pc
  return sites

/-- Verify the replacement at its original physical load. The frame/cursor
    pairs come from the checked source plan, and every printed literal must
    be one of this PC's actual singleton context values. -/
private def objectReadSites (view : Projection.View) (listing : String) : Std.HashSet Nat := Id.run do
  let plan := view.memoryDisplay
  let mut out : Std.HashSet Nat := {}
  let mut invalid : Std.HashSet Nat := {}
  for line in listing.splitOn "\n" do
    let [lhs,rhs] := line.trimAscii.toString.splitOn " = " | continue
    if !lhs.startsWith "v" then continue
    let some pc := (lhs.drop 1).toString.toNat? | continue
    if !(view.rows[pc]?).any (fun l => l.instruction.opcode == 0x51) then continue
    let nums := plan.packedHashes.fixedBases[pc]?
    let literal := nums.any (fun bs => bs.toList.any fun (_,n) =>
      rhs == (if n < 10 then toString n else "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower))
    let frame := (plan.wordFrames.atSite pc).any (fun (f,r) => r == .reload && rhs == s!"frame{f.consumer}.start")
    let packet := (plan.dynamicABI.roles[pc]?).any (fun (k,r) => r == .reload && rhs == s!"packet{k}.header")
    if literal || frame || packet then out := out.insert pc
    else if rhs != "mem64" then invalid := invalid.insert pc
  for (pc,f) in plan.wordFrames.frames.toList do
    if !listing.contains s!"v{pc} " && listing.contains s!"frame{f.consumer} = memory." then out := out.insert pc
  return out.filter (!invalid.contains ·)

/-- Preserve each original MLOAD's recovery, rather than its temporary's
    spelling. A materialized capture must agree with the actual projection.
    An eliminated read must retain either its original scalar-field claim
    and final deadness, or a literal byte-flow alias used by the final view.
    In both eliminated cases the instruction and every source-word use must
    be absent. This does not accept a forgotten claim or a physical MLOAD. -/
private def preservedMemoryRead (view : Projection.View)
    (captures words : Std.HashSet Nat) (pc : Nat) : Bool := Id.run do
  let some row := view.rows[pc]? | return false
  if row.instruction.opcode != 0x51 then return false
  let projected := Projection.instruction view row
  if captures.contains pc then
    return projected.any fun text => (capturedMemoryReads text).contains pc
  if words.contains pc || projected.isSome then return false
  if view.readingDead.contains pc && view.memoryDisplay.loads[pc]? == some 64 then
    return true
  match view.memoryDisplay.content.scalarAliases[pc]?, view.values[pc]? with
  | some (.lit original), some (.lit final, _) => return original == final
  | _, _ => return false

def corpus : IO Unit := do
  Regression.MemoryObjectReading.boundaries
  check "source-word audit rejected a simultaneous call or block binding"
    (definedWords "(v1, returndata1) = evm.call()\n(v2, v3) = pair(v1)\nuse(v1, v2, v3)")
  check "source-word audit accepted an undefined tuple member or RHS input"
    (!definedWords "(v1, returndata1) = evm.call()\nuse(v2)" &&
     !definedWords "(v1, v2) = pair(v3)\nuse(v1, v2)")
  for (name,minimumGuards,digest) in [
      ("weth9",14,"d0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23"),
      ("router02",126,"a324bc7db3d091b6f1a2d526e48a9c7039e03b3cc35f7d44b15ac7a1544c11d2")] do
    let text ← IO.FS.readFile ("Tests/Fixtures/" ++ name ++ ".hex")
    let code := Hex.hexToBytes text.trimAscii.toString
    check (name ++ " fixture code hash") ((keccak256Impl code).toNat == Hex.hexToNat digest)
    let p := decompile fullTrace code
    let tree := p.layout
    let lines := p.sourceSSA
    check (name ++ " used the global fallback") (!(tree matches .ops _))
    check (name ++ " runtime round trip") (assemble p == some code)
    let direct : Std.HashSet SSA.Ref := Std.HashSet.ofList (lines.toList.flatMap (·.inputs))
    let v := Projection.build tree lines
    -- Recovered byte expressions can use an earlier incoming value directly
    -- (for example a masked address captured after a relay block). Those are
    -- real operand uses; a stack suffix with neither kind of use stays absent.
    let contentUses : Std.HashSet SSA.Ref := Std.HashSet.ofList
      (lines.toList.flatMap fun line => v.memoryDisplay.contentRefs line.pc)
    check (name ++ " created a phi solely for a relayed stack suffix")
      (v.depths.toList.all fun (pc,ds) => ds.all (fun d =>
        direct.contains (.entry pc d) || contentUses.contains (.entry pc d)))
    let n := counts p
    check (name ++ " structured branches and loops") (n.single ≥ 2 && n.diamond ≥ 1 && n.preLoop+n.postLoop ≥ 1)
    check (name ++ " recovered fail paths") (n.guards ≥ minimumGuards)
    let prepared := prepareReading p
    let listing := prepared.render
    let sourceText := prepared.renderSourceOrder
    let sourceListing := listingCounts sourceText
    let visible := listingCounts listing
    -- A completed soundness check does not establish reading precision.
    -- Router's old 1298 be32 occurrences included 1296 conditional preimage
    -- candidates; only two were unconditional byte expressions. Preserve
    -- certified operands and measure real read substitutions separately.
    let byteExpressions := (listing.splitOn "be32(").length - 1
    check (name ++ " lost previously recovered byte expressions")
      (byteExpressions ≥ (if name == "weth9" then 69 else 2))
    let displayView := Projection.build tree lines
      (mode := p.memoryMode.forBody p.executable) (flow := p.valueFlow) (display := prepared.display)
      (ranges := prepared.program.memoryRanges) (profile := prepared.profile)
    check (name ++ " discarded an existing certified read operand")
      (lines.all fun line =>
        let old := p.memoryMode.ruleAt line.pc
        let displayed := displayView.memoryRule line.pc
        old.word == displayed.word && old.bytes == displayed.bytes)
    check (name ++ " spent the reading budget without a closed range plan")
      (prepared.program.memoryRangeReport.any fun r => r.status == .complete && r.linkedLoads > 0)
    if name == "router02" then
      let some (published,_) := prepared.display | throw (IO.userError "missing adaptive Router display")
      Regression.MemoryObjectReading.routerBuffers p published
      Regression.MemoryObjectReading.router p displayView
      Regression.MemoryObjectReading.routerIdentical p published
      Regression.PackedHashReading.router p published.packedHashes
      let oldCaptures := [5119,6447,9284,10956,11785,12613,14863,17622,17665,18490,21289]
      let captures := capturedMemoryReads listing
      let recoveredObjects := objectReadSites displayView listing
      let words := printedWords listing
      -- The earlier 49-site baseline included 11937, whose six duplicated
      -- definitions had no consumers. Check every other recovered read by
      -- identity. Complete byte consumers can make its former address-only
      -- temporary dead, and a proved literal can replace a live field read.
      -- An unrelated capture must never hide loss of one of these sites.
      let newLiveCaptures := [3572,3661,5205,6533,9905,9994,10055,10098,10199,
        11037,11085,11216,11290,11336,11357,11637,11726,11865,11958,12024,
        12094,12215,12287,12304,12376,12699,15142,15181,15270,19659,19731,
        19760,19832,20755,20827,20880,20952]
      -- The source-order interface still carries the cursor. In this
      -- structured scope both consumers use the same guarded CALL snapshot.
      let returnPair := !words.contains 12094 && published.loads[12094]? == some 64 &&
        (capturedMemoryReads sourceText).contains 12094 && [12112,12118].all published.content.loads.contains &&
        listing.contains "return_data_slice(returndata12070, 0, 0x20)" &&
        listing.contains "return_data_slice(returndata12070, 0x20, 0x20)" &&
        listing.contains "require(uint256(length(returndata12070)) >= 0x40, failure_data = empty)"
      let missing := (oldCaptures ++ newLiveCaptures).filter (fun pc =>
        !(pc == 12094 && returnPair) && !recoveredObjects.contains pc && !preservedMemoryRead displayView captures words pc)
      check s!"Router lost read-point substitutions at {missing}" missing.isEmpty
      check "Router retained the unconsumed read at 11937 after final dependency cleanup"
        (!captures.contains 11937 && !listing.contains "v11937")
      let frame := published.wordFrames.frames[12024]?
      check "Router lost the live 11958 snapshot before its ABI field writes"
        (frame.any (fun f => f.base == .word 11958 && f.consumer == 12070 && f.slot == 64) &&
         (captures.contains 11958 || recoveredObjects.contains 11958) &&
         listing.contains "frame12070 = memory." && listing.contains "abi.encodeWithSelector(0x89afcb44,")
      -- Exercise actual failure as well: even without any new range facts,
      -- the old byte-expression and scalar-argument evidence must survive.
      let fallback := prepareReading p (rangeBudget := 0)
      let fallbackText := fallback.render
      let fallbackView := Projection.build tree lines
        (mode := p.memoryMode.forBody p.executable) (flow := p.valueFlow)
        (ranges := fallback.program.memoryRanges) (display := fallback.display) (profile := fallback.profile)
      let fallbackCaptures := capturedMemoryReads fallbackText
      let fallbackWords := printedWords fallbackText
      let fallbackObjects := objectReadSites fallbackView fallbackText
      check "Router range-budget failure erased existing precision"
        (fallback.program.memoryRanges.isNone &&
         (fallbackText.splitOn "be32(").length - 1 ≥ 2 &&
         oldCaptures.all (fun pc => fallbackObjects.contains pc || preservedMemoryRead fallbackView fallbackCaptures fallbackWords pc) &&
         definedMemoryFields fallbackText)
    check (name ++ " misplaced source transfer count") (sourceListing.printedGotos == (if name == "weth9" then 38 else 188))
    check (name ++ " entry-ordered view retained nominal transfers") (visible.printedGotos == 0)
    if name == "weth9" then
      check "WETH still exposes a redundant return guard or raw stack slot"
        (visible.checkedOrResidualJumps == 0 && !listing.contains "in@" && !listing.contains "stack@")
    else
      check "Router02 still exposes a proved return as an open dispatcher" (visible.checkedOrResidualJumps == 0)
      check "Router02 still prints indexed operand reads in the structured view"
        (!listing.contains "in@" && !listing.contains "stack@" && !listing.contains "stack[")
    check (name ++ " printed an undefined source word") (definedWords listing && definedLocals listing)
    check (name ++ " printed a memory field without a visible producing assignment") (definedMemoryFields listing)
    check (name ++ " block arguments or metadata did not use the intended view") (sourceListing.printedPhis > 0 && visible.printedPhis == 0 && visible.metadataRanges == 1)
    check (name ++ " unbounded display expansion") (visible.lines ≤ 4*sourceListing.lines)
    if name == "weth9" then
      let arm := ((listing.splitOn "0x095ea7b3 => {")[1]?.getD "").splitOn "0x18160ddd => {"
      let approval := arm.head!
      check "approve arm did not contain the handler and its continuation"
        (approval.contains "require(" && approval.contains "evm.sstore(" && approval.contains "log3(" && approval.contains "return_bytes(")
      check "WETH approve return no longer forwards true"
        (approval.contains "return_bytes(be32(1))" && !approval.contains "stack@1644" &&
         (renderSSA p).contains "@1644 JUMP in@1403[2]")
      -- The old returnEnd assignments only fed memory address operands.
      -- Complete byte consumers no longer require that reader interface;
      -- both getters must return their actual recovered byte result instead.
      -- ReadableReturns checks their lengths and contents against execution.
      for selector in ["06fdde03","95d89b41"] do
        let after := (listing.splitOn "\n").dropWhile fun line =>
          line.trimAscii.toString != s!"0x{selector} => " ++ "{"
        let first :: rest := after |
          throw (IO.userError "WETH getter selector disappeared")
        let closing := String.ofList (first.toList.takeWhile Char.isWhitespace) ++ "}"
        let body := String.intercalate "\n" (rest.takeWhile (· != closing))
        -- Inspect the actual returned ABI payload, not a former byte-local
        -- name. One return and one padded prefix must occur in each getter;
        -- the next check ties both consumers to the recovered byte plans.
        check "WETH getter lost its recovered return value"
          (rest.contains closing && (body.splitOn "return_bytes(").length == 2 &&
           body.contains "return_bytes(abi_dynamic_frame(" &&
           (body.splitOn "pad_right_32(pad_slice(").length == 2)
      -- Complete byte values replace the old memory[offset, length=...]
      -- operand. Require real consumer claims at both getters; ByteImages
      -- compares their contents and lengths at actual EVM checkpoints.
      check "WETH getter returned residual memory instead of recovered bytes"
        (prepared.display.any (fun (display,_) =>
          display.content.consumers.contains 326 && display.content.consumers.contains 879) &&
         !listing.contains "memory[")
      check "WETH placed detached Swarm bytes in the program body"
        (listing.contains "data [3080, 3081) = 0x00" &&
         listing.contains "metadata [3081, 3124) { bzzr0 = 0xdeb4c2ccab3c2fdca32ab3f46728389c2fe2c165d5fafa07661e4e004f6c344a }" &&
         !listing.contains "@3101" && (renderSSA p).contains "@3101 v3101 = DELEGATECALL")
      check "WETH four physical loops" (n.preLoop == 2 && n.postLoop == 2 && n.guards == 14 && n.switches == 1 && n.switchArms == 11)
      let a := Graph.analyze (Graph.index code (decode code.toList))
      let c := a.dispatch 1244
      check "WETH return continuations" (c.targets == [183,978] && c.arms.any (·.targets == [183]) &&
        c.arms.any (·.targets == [978]))
    IO.println s!"{name}: {code.size} bytes, {n.single} single arms, {n.diamond} diamonds, {n.preLoop+n.postLoop} loops, {n.guards} guards"

end Regression
