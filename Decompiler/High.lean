import Decompiler.High.Flow.Compile
import Decompiler.High.FlipGuardValid
import Decompiler.High.Track.Compile
import Decompiler.High.Track.EntryReply
import Decompiler.High.Track.Repeat
import Decompiler.High.Track.Choice
import Decompiler.High.Track.TailAssign
import Decompiler.High.Track.CommonPass
import Decompiler.High.ClosedCharges
import Decompiler.High.Track.Initial
import Decompiler.High.Track.Eliminate
import Decompiler.High.Simplify.Rewrite
import Decompiler.High.Outline.Rewrite
import Decompiler.High.Publication
import Decompiler.High.Entry
import Decompiler.High.ObservationLimits.Entry
import Decompiler.Soundness
import Decompiler.High.Recovery
import DecompilerBase.Formal.Contract

/-!
One source, one checked document, two projections. The recovered expression
is deliberately untrusted. Only an expression proven to compute the exact
terminal payload can replace a closed literal. Gas stays in the document
even when the reading hides it.
-/
namespace Decompiler.High
open DecompilerBase.Structured

private def computed {src : ByteArray} (a : DecompilerBase.Formal.Checked src {})
    (body : EvmLang.High.Expr) (ok : Witness.Computes body (Witness.action a.schedule)) :
    Evidence :=
  ⟨src,Witness.present a.schedule body,ofFinite (Witness.computation_finite ok a.correct)⟩

private def recover {src : ByteArray} (a : DecompilerBase.Formal.Checked src {}) : Option Evidence := do
  let e ← Recovery.candidate src a.rows
  match h : Witness.action a.schedule with
  | .returned b =>
    if ok : evalPure e = some (.bytes b) then
      return computed a (.apply "return" [] [e]) (by rw [h]; exact computesPure ok)
    else none
  | .reverted b =>
    if ok : evalPure e = some (.bytes b) then
      return computed a (.apply "revert" [] [e]) (by rw [h]; exact computesPureRevert ok)
    else none
  | .stop => none

/-- Keep the structured trace that built the document. Artifact export
    can index its spans without running recovery a second time. -/
structure Plan where
  evidence : Evidence
  sites : Option Flow.SiteTree := none
  /-- The pre-edit lexical layout is used only to locate original sites.
      The public certificate, checks, and both texts use the new body. -/
  edits : Option (EvmLang.High.Expr × Simplify.Edits) := none
  decisions : Track.Decisions.History := .same
  memory : Track.Erase.History := .same
  cleanup : Option (EvmLang.High.Expr × Simplify.Edits) := none
  calls : Option (EvmLang.High.Expr × List Outline.Replacement) := none
  typed : Publication.Typed evidence := none
  /-- Exact constants no longer show which cursor produced an array
      base. Keep its origin for layout analysis only. Prices and binder
      locations are still indexed on the specialized tree. -/
  layoutInput : Option EvmLang.High.Expr := none
  choices : Option (EvmLang.High.Expr × Track.Choice.Trace) := none
  updates : Track.TailAssign.Trace := .same
  /-- The entry and helper bodies immediately before reorienting
      conditionals. Only the location pass consults this document. -/
  branchInput : Option EvmLang.High.Document := none

private def compactMemory (original : EvmLang.High.Expr) (p : Plan) : Plan :=
  let reduced := match Track.Erase.optimize? p.evidence.document.body with
    | none => p
    | some edit =>
      {p with
        evidence := Track.Erase.publish p.evidence edit
        typed := none
        -- Deleting a sequence shifts every surviving lexical path
        -- below it. Restore those keys even without scalar removals.
        edits := p.edits <|> some (p.evidence.document.body,{})
        memory := edit.history
        layoutInput := some original}
  match Track.Initial.fold? reduced.evidence.document.body with
  | none => reduced
  | some edit =>
    {reduced with
      evidence := Track.Initial.publish reduced.evidence edit
      memory := .initial reduced.memory
      typed := none
      layoutInput := some original}

/-- A removed store can leave its operands unused or used only once.
    Budget the second census by the number of changed memory sites. -/
private def cleanupScalars (count : Nat) (p : Plan) : Plan := Id.run do
  if count > 256 * p.memory.count then return p
  let some out := Simplify.optimize? p.evidence.document.body | return p
  return {p with
    evidence := Simplify.publish p.evidence out
    typed := none
    cleanup := some (p.evidence.document.body,out.edits)}

/-- Reconstruct the projected input for ABI observations separately
    from the specialized program. A known condition must not make an
    earlier selector, head or field unlocatable. -/
private def project {src} (block : Flow.Block src 0 []) (prior : Thunk (List Layouts.Observation))
    (p : Plan) : Option Plan := do
  if !p.decisions.pruned then return p
  let layout ← p.decisions.project block.region.body
  guard (Layouts.covers (Layouts.observations layout block.sites.tree.routes) prior.get)
  return {p with layoutInput := some layout}

private def combine {src} (block : Flow.Block src 0 []) (p : Plan)
    (e : Evidence) (history : Track.Decisions.History) : Option Plan := do
  let decisions ← p.decisions.compose? history
  return {evidence := e,sites := some block.sites.tree,decisions,layoutInput := some block.region.body}

private def selectArms {src} (block : Flow.Block src 0 []) (p : Plan) : Option Plan := do
  let edit ← Track.Decisions.optimize? p.evidence.document.body
  combine block p (Track.Decisions.publish p.evidence edit) edit.history

private def repeated {src} (block : Flow.Block src 0 []) (p : Plan) : Option Plan := do
  let edit ← Track.Repeat.optimize? p.evidence.document.body
  combine block p (Track.Repeat.publish p.evidence edit) edit.history

/-- A complete message starts with empty return data. Keep pre-edit
    operand provenance for the layout pass and compose the exact price
    locations before any scalar can be substituted. -/
private def initialReply (p : Plan) : Plan := Id.run do
  let some change := Track.EntryReply.optimize? p.evidence.document.body | return p
  let some history := p.decisions.compose? change.history | return p
  return {p with
    evidence := Track.EntryReply.publish p.evidence change
    decisions := history
    typed := none
    layoutInput := p.layoutInput <|> some p.evidence.document.body}

/-- Check the combined history once against the original layout. If that
    fails, retry the shorter histories before the version without branch
    pruning. No location requirement is learned from a later rewrite. -/
private def propagated {src} (block : Flow.Block src 0 []) (track branches : Bool) : Plan :=
  let original : Plan := {evidence := block.evidence,sites := some block.sites.tree}
  let prior : Thunk (List Layouts.Observation) := ⟨fun _ => block.observations⟩
  let validate := project block prior
  let attempt (allow : Bool) : Option Plan := Id.run do
    let first := if track then
      match Track.optimize? block.region allow with
      | none => original
      | some (e,history) => {original with
          evidence := e,typed := none,decisions := history,layoutInput := some block.region.body}
      else original
    let first := if src.data.contains 0x3d then initialReply first else first
    let sampled := if block.sites.count ≤ 65536 then selectArms block first else none
    if branches then
      if let some done := (repeated block (sampled.getD first)).bind validate then return some done
    return sampled.bind validate <|> validate first
  ((attempt branches) <|> attempt false).getD original

/-- Two loops can justify sharing even in a small program. Use the
    physical tree only for scheduling. Every proposed operation still
    has to match the actual local bindings and charges. -/
private def carriedLoops : Flow.SiteTree → Nat
  | .loop empty _ t => (if empty then 0 else 1) + carriedLoops t
  | .shared a b | .choice a b | .multiEntry a b | .branch _ _ a b => carriedLoops a + carriedLoops b
  | .badIf _ t | .outerExit t | .routed _ _ _ t | .packed _ t | .wire _ _ _ t | .bind _ t
  | .buffer _ t | .calculate _ t | .decoded _ _ t | .firstInput _ t | .action _ _ t => carriedLoops t
  | _ => 0

/-- Install the assignment only on the final expression, after the
    function table is fixed. The new document goes through the same
    type checker as the other proposals. -/
private def directUpdates (p : Plan) : Plan := Id.run do
  let counter := p.choices.any (fun edit => edit.2.hasCounter)
  unless counter || p.sites.any (fun tree => carriedLoops tree > 0) do return p
  let some edit := Track.TailAssign.optimize? p.evidence.document.body | return p
  let out := Track.TailAssign.publish p.evidence edit
  if h : FastCheck.valid out.document then
    return {p with
      evidence := out
      updates := edit.trace
      typed := some ⟨by rw [← FastCheck.valid_eq]; exact h⟩}
  return p

private def outlined (plan : Plan) (share : Bool) : Plan :=
  match Outline.optimize? plan.evidence share with
  | none => plan
  | some compact =>
    {plan with
      evidence := compact.evidence
      calls := some (plan.evidence.document.body,compact.edits)
      typed := some ⟨compact.typed⟩}

/-- The executor proof and static admission serve different purposes.
    If a new choice of control syntax fails the pinned type checker,
    keep the preceding program and its original location history. -/
private def admitChoice (changed : Plan) (previous : Unit → Plan) : Plan :=
  if changed.typed.isSome then changed
  else if ok : FastCheck.valid changed.evidence.document then
    {changed with typed := some ⟨by rw [← FastCheck.valid_eq]; exact ok⟩}
  else previous ()

theorem admitChoice_valid (changed : Plan) (previous : Unit → Plan)
    (valid : (previous ()).evidence.document.valid = true) :
    (admitChoice changed previous).evidence.document.valid = true := by
  unfold admitChoice
  split
  · rename_i known
    exact (changed.typed.get known).down
  split
  · rename_i ok
    exact (FastCheck.valid_eq _).symm.trans ok
  · exact valid

private def simplifyPlan (initial : Plan) (original : EvmLang.High.Expr) (count : Nat)
    (compact share : Bool) : Plan :=
  let base := initial.evidence
  let scalar : Plan := match Simplify.optimize? base.document.body with
    | none => initial
    | some out =>
      {initial with
        evidence := Simplify.publish base out
        typed := none
        edits := some (base.document.body,out.edits)}
  let plan := if compact then
      cleanupScalars count (compactMemory original scalar)
    else scalar
  if count > 65536 then outlined plan share else
  match Track.Choice.optimize? plan.evidence share with
  | none => directUpdates (outlined plan share)
  | some (fresh,trace) =>
    let candidate := {plan with
      evidence := fresh
      typed := none
      choices := some (plan.evidence.document.body,trace)}
    admitChoice (directUpdates (outlined candidate share)) (fun _ => outlined plan share)

private def structured {src} (block : Flow.Block src 0 []) : Plan :=
  let writes := src.data.contains 0x52 || src.data.contains 0x53
  -- A store byte may be immediate data, or belong to a different
  -- branch. An exit reached with a pristine image can still fold.
  let exits := src.data.contains 0xf3 || src.data.contains 0xfd
  let conditional := src.data.contains 0x57
  let branches := block.sites.count ≤ 65536 && conditional
  let first := propagated block (src.data.contains 0x51 || exits || branches) branches
  let initial := if block.sites.count ≤ 65536 && (src.data.contains 0x20 || src.data.contains 0x3b) then
      match Track.Common.optimize? first.evidence with
      | some fresh =>
        {first with
          evidence := fresh
          typed := none
          layoutInput := first.layoutInput <|> some first.evidence.document.body}
      | none => first
    else first
  let copies := src.data.contains 0x5e || src.data.contains 0x37 ||
    src.data.contains 0x39 || src.data.contains 0x3e
  let share := block.sites.count ≥ 256 ||
    (writes && block.sites.count ≥ 48 && src.data.contains 0x5b && carriedLoops block.sites.tree ≥ 2)
  let result := simplifyPlan initial (initial.layoutInput.getD block.region.body)
    block.sites.count (writes || copies || initial.decisions.pruned) share
  -- Both ordinary publication and kernel-only branch replay use this
  -- final tree. Earlier passes can still reason in source branch order.
  if conditional then
    {result with
      evidence := FlipGuard.publish result.evidence
      typed := FlipGuard.publishTyped result.typed
      branchInput := some result.evidence.document}
  else result

/-- A closed empty result needs no stored bytes, but a store before
    it can still expand memory. Keep the dynamic charge when the region
    proof can hide the entire buffer and emit the same empty result.
    This also retains the paid memory size across a later gas failure. -/
private def emptyWindow? (src : ByteArray) (body : EvmLang.High.Expr) :
    Option (Flow.Block src 0 []) := do
  let .meter _ (.apply action [] [.literal (.bytes [])]) := body | none
  guard (src.data.contains 0x52)
  let endPath ← Flow.Immutable.closedPath? src
  let .meter fees (.apply exit [] [.literal (.bytes [])]) := endPath.suffix.body | none
  guard (exit == action && fees.any fun f => match f with | .memory 3 .. => true | _ => false)
  return ⟨endPath.suffix.region,⟨.immutable endPath.sites,endPath.count,false,false,0⟩⟩

/-- An alternative to an already-closed program must itself pass
    the ordinary source, static and canonical text checks. Comparing
    the formal projection avoids building a second full span index. -/
private def admissiblePlan (src : ByteArray) (p : Plan) : Bool :=
  (Publication.requestUsing Plan.evidence Plan.typed (.ok p) src true Prod.snd).toOption.isSome

private def replaceClosed (src : ByteArray) (prior next : Plan) : Plan :=
  if admissiblePlan src next then next else prior

private theorem admissible_iff (src : ByteArray) (p : Plan) :
    admissiblePlan src p =
      (Publication.outputUsing Plan.evidence Plan.typed (.ok p) src).toOption.isSome := by
  rw [admissiblePlan,Publication.requestUsing_eq,Publication.outputUsing_eq,Publication.request_eq]
  generalize Publication.output _ _ = out
  cases out <;> rfl

/-- Upgrading the fee schedule of a closed path never loses a
    publishable program, including when the replacement is rejected. -/
private theorem replaceClosed_preserves (src : ByteArray) (prior next : Plan)
    (ok : (Publication.outputUsing Plan.evidence Plan.typed (.ok prior) src).toOption.isSome = true) :
    (Publication.outputUsing Plan.evidence Plan.typed (.ok (replaceClosed src prior next)) src).toOption.isSome =
      true := by
  rw [← admissible_iff] at ok ⊢
  unfold replaceClosed
  split <;> assumption

/-- A jump reached after a load may use a return label held in
    memory. Reconstruct the individual memory expansion checkpoints
    even if a single closed path would suffice to compute the result.
    Inspect only decoded, executed rows, never PUSH data or metadata. -/
private def closedTransfer? (src : ByteArray) (rows : List DecompilerBase.Formal.Row) :
    Option (Flow.Block src 0 []) := do
  let first := rows.dropWhile (·.opcode != 0x51)
  guard (first.any (fun row => row.opcode == 0x56 || row.opcode == 0x57))
  if let some path := Flow.Immutable.transferPath? src rows.length then
    return ⟨path.suffix.region,⟨.immutable path.sites,path.count,false,false,0⟩⟩
  -- An unfamiliar instruction may require a materialized buffer.
  -- Keep the existing closed form on refusal or excessive expansion.
  let block ← Flow.compile src
  guard (block.sites.count ≤ 2 * rows.length)
  return block

private def lineBreaks (body : String) : Nat :=
  body.foldl (fun n ch => if ch == '\n' then n+1 else n) 0

/-- Compare the completed reading projections after all scalar, memory
    and helper rewrites. Return to the ordinary tree only when both
    measures improve and the full formal document can be published. -/
private def shorter (a b : String) : Bool :=
  a.utf8ByteSize < b.utf8ByteSize && lineBreaks a < lineBreaks b

private def smallerReading (tree menu : Plan) : Bool :=
  shorter (Emission.texts tree.evidence.document false).2
    (Emission.texts menu.evidence.document false).2

/-- Comparing the readings already emitted the formal file. Use that
    very file for admission without a second pass over the tree. -/
private def preferMenu (src : ByteArray) (tree menu : Plan) : Bool :=
  let pair := Emission.texts tree.evidence.document false
  let other := (Emission.texts menu.evidence.document false).2
  !(shorter pair.2 other && Publication.admissibleText src tree.evidence tree.typed
    pair.1 (Emission.pretty_texts tree.evidence.document false))

private theorem preferMenu_eq (src : ByteArray) (tree menu : Plan) :
    preferMenu src tree menu = !(smallerReading tree menu && admissiblePlan src tree) := by
  rw [admissible_iff]
  simp only [preferMenu,smallerReading]
  rw [Publication.admissibleText_eq Plan.evidence Plan.typed src tree]

private theorem preferMenu_iff (src : ByteArray) (tree menu : Plan) :
    preferMenu src tree menu = false ↔ smallerReading tree menu = true ∧
      (Publication.outputUsing Plan.evidence Plan.typed (.ok tree) src).toOption.isSome = true := by
  simp [preferMenu_eq,admissible_iff]

/-- A covered candidate can defer the original tree. The fallback
    retains the full producer with its own source locations. -/
private structure Offer where
  plan : Plan
  backup : Option (Unit → Plan) := none

private def offer (candidate : Offer) (prior : Unit → Offer) : Offer :=
  {candidate with backup := some fun _ => (prior ()).plan}

private def choose (src : ByteArray) : Except Diagnostic Offer → Except Diagnostic Plan
  | .error err => .error err
  | .ok ⟨plan,none⟩ => .ok plan
  | .ok ⟨plan,some prior⟩ =>
    if admissiblePlan src plan then .ok plan else .ok (prior ())

/-- If publication fails, only then finish and publish the original
    tree. Keep the very plan that produced the returned projections. -/
@[inline] private def deliver {α : Type} (publish : Except Diagnostic Plan → Except Diagnostic α) :
    Except Diagnostic Offer → Except Diagnostic Plan × Except Diagnostic α
  | .error err => (.error err,publish (.error err))
  | .ok ⟨plan,none⟩ => (.ok plan,publish (.ok plan))
  | .ok ⟨plan,some prior⟩ =>
    match publish (.ok plan) with
    | .ok out => (.ok plan,.ok out)
    | .error _ =>
      let previous := .ok (prior ())
      (previous,publish previous)

/-- An arbitrary projection using the same admission criterion can
    reuse its result. The rejected candidate exposes neither its text
    nor its diagnostic when the previous plan is available. -/
private theorem deliver_eq {α : Type} (src : ByteArray)
    (publish : Except Diagnostic Plan → Except Diagnostic α)
    (same : ∀ p, (publish (.ok p)).toOption.isSome = admissiblePlan src p)
    (o : Except Diagnostic Offer) :
    deliver publish o = (choose src o,publish (choose src o)) := by
  rcases o with _ | ⟨p,_ | prior⟩ <;> try rfl
  simp only [deliver,choose,← same p]
  cases h : publish (.ok p) with
  | error => rfl
  | ok out => exact congrArg (fun result => ((.ok p : Except Diagnostic Plan),result)) h.symm

private theorem offer_preserves (src : ByteArray) (candidate : Offer) (prior : Unit → Offer)
    (ok : (Publication.outputUsing Plan.evidence Plan.typed (.ok (prior ()).plan) src).toOption.isSome = true) :
    (Publication.outputUsing Plan.evidence Plan.typed
      (choose src (.ok (offer candidate prior))) src).toOption.isSome = true := by
  simp only [offer,choose,admissible_iff]
  split <;> assumption

private def search (profile : Reading.Profile) (src : ByteArray) : Except Diagnostic Offer :=
  let attach := Entry.attach profile
  let region (block : Flow.Block src 0 []) : Plan :=
    let plan := structured block
    {plan with evidence := attach plan.evidence,typed := plan.typed}
  let closed (e : Evidence) (rows : List DecompilerBase.Formal.Row) : Plan := Id.run do
    if let some block := emptyWindow? src e.document.body then return region block
    let existing : Plan := {evidence := attach e}
    if let some revised := ClosedCharges.upgrade? e rows then
      return replaceClosed src existing {evidence := attach revised}
    return existing
  match DecompilerBase.Formal.analyze src with
  | .error _ =>
    match Dispatcher.evidence? src with
    | some evidence => .ok ⟨closed evidence [],none⟩
    | none =>
      if let some (evidence,rows) := Dispatcher.entryWithRows? src then
        match closedTransfer? src rows with
        | some block => .ok ⟨replaceClosed src (closed evidence rows) (region block),none⟩
        | none => .ok ⟨closed evidence rows,none⟩
      else
        match Flow.analyzeUsing src (fun block => Offer.mk (region block) none)
            (fun a b => preferMenu src a.plan b.plan) offer with
        | .ok plan => .ok plan
        | .error err => .error ⟨some err.pc,none,err.reason⟩
  | .ok a =>
    let e := (recover a).getD ⟨src,Witness.lift a.schedule,ofFinite (Witness.lift_finite a.correct)⟩
    .ok ⟨closed e a.rows,none⟩

/-- The ordinary bytecode entry has an empty stack. A missing operand
    of an observable instruction cannot be supplied by a generic stack
    fault. Keep the diagnostic and skip graph discovery in this case. -/
private def propose (p : Reading.Profile) (src : ByteArray) : Except Diagnostic Offer :=
  match ObservationLimits.atEntry? src with
  | some _ => .error ⟨some 0,none,"operand stack underflow in effectful instruction"⟩
  | none => search p src

def prepare (p : Reading.Profile) (src : ByteArray) : Except Diagnostic Plan :=
  choose src (propose p src)

/-- Artifact navigation and public delivery use one publication result. -/
def published (p : Reading.Profile) (src : ByteArray) : Except Diagnostic Plan × Except Diagnostic Output :=
  deliver (fun plan => Publication.outputUsing Plan.evidence Plan.typed plan src) (propose p src)

theorem published_eq (p : Reading.Profile) (src : ByteArray) :
    published p src = (prepare p src,Publication.outputUsing Plan.evidence Plan.typed (prepare p src) src) :=
  deliver_eq src (fun plan => Publication.outputUsing Plan.evidence Plan.typed plan src)
    (fun q => (admissible_iff src q).symm) (propose p src)

@[inline] private def requested {α : Type} (p : Reading.Profile) (src : ByteArray) (full : Bool)
    (select : String × String → α) : Except Diagnostic α :=
  (deliver (fun plan => Publication.requestUsing Plan.evidence Plan.typed plan src full select)
    (propose p src)).2

private theorem requested_eq {α : Type} (p : Reading.Profile) (src : ByteArray) (full : Bool)
    (select : String × String → α) :
    requested p src full select =
      Publication.requestUsing Plan.evidence Plan.typed (prepare p src) src full select := by
  have same : ∀ q, (Publication.requestUsing Plan.evidence Plan.typed
      (.ok q) src full select).toOption.isSome = admissiblePlan src q := by
    intro q
    rw [admissible_iff,Publication.requestUsing_eq,Publication.outputUsing_eq,Publication.request_eq]
    generalize Publication.output _ _ = out
    cases out <;> rfl
  exact congrArg Prod.snd (deliver_eq src
    (fun plan => Publication.requestUsing Plan.evidence Plan.typed plan src full select) same (propose p src))

def producerWith (p : Reading.Profile) : Producer := fun src => (prepare p src).map Plan.evidence

def producer := producerWith .evm64

/-- The default execution passes only add implementation metadata. Export
    the inherited HIR without constructing the unused executor plans. -/
def fromPlan (src : ByteArray) (plan : Except Diagnostic Plan) : Delivery :=
  ⟨(recoverProgram src).toHIR, Publication.output (fun _ => plan.map Plan.evidence) src⟩

def generateWith (p : Reading.Profile) (src : ByteArray) : Delivery :=
  ⟨(recoverProgram src).toHIR,(published p src).2⟩

theorem generateWith_plan (p : Reading.Profile) (src : ByteArray) :
    generateWith p src = fromPlan src (prepare p src) := by
  simp only [generateWith,published_eq,Publication.outputUsing_eq,fromPlan]

def generate := generateWith .evm64

private theorem simplify_hir (src : ByteArray) (p : Program) :
    ((Pass.simplifyValues fullTrace).run src p).toHIR = p.toHIR := by
  dsimp only [Pass.simplifyValues]
  split <;> rfl

/-- Equality of the entire delivery for every source, including the actual
    public decompiler's stored HIR and both checked text projections. -/
theorem generateWith_eq (p : Reading.Profile) (src : ByteArray) :
    generateWith p src = ⟨(Decompiler.decompile fullTrace src).toHIR,
      DecompilerBase.Structured.decompile (producerWith p) src⟩ := by
  rw [generateWith_plan]
  change Delivery.mk (recoverProgram src).toHIR (Publication.output (producerWith p) src) = _
  simp only [Decompiler.decompile,Pass.pipeline,List.foldl_cons,List.foldl_nil,
    simplify_hir,Publication.output_eq]
  rfl

/-- Skipping the impossible cases preserves the exact successful output
    of running the full search, including both text projections. -/
theorem entry_filter_preserves (p : Reading.Profile) (src : ByteArray) :
    (generateWith p src).high.toOption =
      (DecompilerBase.Structured.decompile
        (fun s => (choose s (search p s)).map Plan.evidence) src).toOption := by
  rw [generateWith_eq]
  change (DecompilerBase.Structured.decompile (producerWith p) src).toOption = _
  cases h : ObservationLimits.atEntry? src with
  | none =>
    simp [DecompilerBase.Structured.decompile,producerWith,prepare,propose,h]
  | some hit =>
    obtain ⟨a,first⟩ := ObservationLimits.producer_refuses hit.down (producerWith p)
    obtain ⟨b,second⟩ := ObservationLimits.producer_refuses hit.down
      (fun s => (choose s (search p s)).map Plan.evidence)
    rw [first,second]
    rfl

theorem generate_eq (src : ByteArray) :
    generate src = ⟨(Decompiler.decompile fullTrace src).toHIR,
      DecompilerBase.Structured.decompile producer src⟩ :=
  generateWith_eq .evm64 src

theorem generateWith_correct (p : Reading.Profile) : GeneratorCorrect (generateWith p)
    (fun src => (Decompiler.decompile fullTrace src).toHIR) := by
  refine ⟨producerWith p, fun src => ?_⟩
  rw [generateWith_eq]
  exact ⟨rfl, decompile_hir_sound fullTrace src, rfl, fun _ ok =>
    actual_output_sound (producerWith p) (DecompilerBase.Structured.decompile (producerWith p)) (fun _ => rfl) ok⟩

theorem generate_correct : GeneratorCorrect generate
    (fun src => (Decompiler.decompile fullTrace src).toHIR) := generateWith_correct .evm64

theorem generatedWith {p src out} (ok : (generateWith p src).high = .ok out) : Correct src out := by
  rw [generateWith_plan] at ok
  exact actual_output_sound (producerWith p) (Publication.output (producerWith p))
    (Publication.output_eq (producerWith p)) ok

theorem generated {src out} (ok : (generate src).high = .ok out) : Correct src out :=
  generatedWith (p := .evm64) ok

/-- Avoid running the layout analysis just to print the checked document.
    The equality below binds both choices to the actual public delivery. -/
def commandWith (p : Reading.Profile) (full : Bool) (src : ByteArray) : Except Diagnostic String :=
  requested p src full Prod.snd

private theorem commandWith_eq (p : Reading.Profile) (full : Bool) (src : ByteArray) :
    commandWith p full src = Publication.text full (producerWith p) src :=
  (requested_eq p src full Prod.snd).trans
    (Publication.requestUsing_eq Plan.evidence Plan.typed (prepare p src) src full Prod.snd)

def command := commandWith .evm64

theorem commandWith_correct (p : Reading.Profile) : CommandCorrect (generateWith p) (commandWith p) :=
  fun full src => by
    rw [generateWith_plan]
    exact (commandWith_eq p full src).trans (Publication.text_eq full (producerWith p) src)

theorem high_command_correct : CommandCorrect generate command :=
  commandWith_correct .evm64

theorem commandWith_sound {p src text} (ok : commandWith p true src = .ok text) :
    FinalTextCorrect src text := by
  rw [commandWith_correct p true src] at ok
  cases h : (generateWith p src).high with
  | error _ => simp [h, Except.map] at ok
  | ok out =>
    simp [h, Except.map] at ok
    subst text
    exact (generatedWith h).1

theorem command_sound {src text} (ok : command true src = .ok text) :
    FinalTextCorrect src text := commandWith_sound (p := .evm64) ok

/-- The native language stream uses this path to recover both outputs
    in one invocation, without constructing the navigation tables. -/
def commandPair (p : Reading.Profile) (src : ByteArray) : Except Diagnostic (String × String) :=
  requested p src false id

theorem commandPair_correct (p : Reading.Profile) (src : ByteArray) :
    commandPair p src = (generateWith p src).high.map (fun out => (out.text,out.reading)) := by
  rw [generateWith_plan,commandPair,requested_eq]
  exact (Publication.requestUsing_eq Plan.evidence Plan.typed (prepare p src) src false id).trans
    (Publication.request_eq false id (producerWith p) src)

theorem commandPair_sound {p src text reading} (ok : commandPair p src = .ok (text,reading)) :
    FinalTextCorrect src text ∧ commandWith p true src = .ok text ∧
    commandWith p false src = .ok reading := by
  rw [commandPair_correct] at ok
  rw [commandWith_correct p true,commandWith_correct p false]
  cases h : (generateWith p src).high with
  | error _ => simp [h,Except.map] at ok
  | ok out =>
    simp [h,Except.map] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨(generatedWith h).1,rfl,rfl⟩

private def replayProfile (text : String) : Reading.Profile :=
  if text.startsWith (EvmLang.High.headerFor .unrestricted ++ "\n") then .unrestricted else .evm64

/-- Exact replay requires the complete supplied document, including hidden
    checkpoints. A matching folded expression alone cannot certify gas. -/
def verifyText (source : ByteArray) (text : String) : Bool :=
  let p := replayProfile text
  -- Sending a small AST across threads can cost more than the overlap.
  if text.utf8ByteSize < 131072 then
    match commandWith p true source with
    | .error _ => false
    | .ok canonical => decide (canonical = text)
  else Publication.matchesSource (producerWith p) source text

theorem verifyText_iff (source : ByteArray) (text : String) :
    verifyText source text = true ↔ commandWith (replayProfile text) true source = .ok text := by
  unfold verifyText
  dsimp only
  split
  · cases commandWith (replayProfile text) true source <;> simp
  · rw [commandWith_eq]; exact Publication.matchesSource_iff _ _ _

theorem verifyText_sound {source : ByteArray} {text : String}
    (accepted : verifyText source text = true) : FinalTextCorrect source text := by
  exact commandWith_sound ((verifyText_iff source text).mp accepted)

end Decompiler.High
