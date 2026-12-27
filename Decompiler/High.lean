import Decompiler.High.Flow.Compile
import Decompiler.High.Track.Compile
import Decompiler.High.Simplify.Rewrite
import Decompiler.High.Outline.Rewrite
import Decompiler.High.Publication
import Decompiler.High.Entry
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
  calls : Option (EvmLang.High.Expr × List Outline.Use) := none
  typed : Publication.Typed evidence := none
  /-- Exact constants no longer show which cursor produced an array
      base. Keep its origin for layout analysis only. Prices and binder
      locations are still indexed on the specialized tree. -/
  layoutInput : Option EvmLang.High.Expr := none

private def structured {src} (block : Flow.Block src 0 []) : Plan :=
  let tracked := if src.data.contains 0x51 && src.data.contains 0x52 then
      Track.optimize? block.region
    else none
  let e := tracked.getD block.evidence
  let layoutInput := tracked.map fun _ => block.region.body
  let sites := some block.sites.tree
  let scalar : Plan := match Simplify.optimize? e.document.body with
    | none => {evidence := e, sites, layoutInput}
    | some out =>
      {evidence := Simplify.publish e out, sites, layoutInput, edits := some (e.document.body,out.edits)}
  if block.sites.count < 256 then scalar
  else match Outline.optimize? scalar.evidence with
    | none => scalar
    | some compact =>
      {scalar with
        evidence := compact.evidence
        calls := some (scalar.evidence.document.body,compact.calls)
        typed := some ⟨compact.typed⟩}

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

def prepare (profile : Reading.Profile) (src : ByteArray) : Except Diagnostic Plan :=
  let attach := Entry.attach profile
  let region (block : Flow.Block src 0 []) : Plan :=
    let plan := structured block
    {plan with evidence := attach plan.evidence,typed := plan.typed}
  let closed (e : Evidence) : Plan :=
    match emptyWindow? src e.document.body with
    | some block => region block
    | none => {evidence := attach e}
  match DecompilerBase.Formal.analyze src with
  | .error _ =>
    match Dispatcher.evidence? src with
    | some evidence => .ok (closed evidence)
    | none =>
      if let some (evidence,rows) := Dispatcher.entryWithRows? src then
        match closedTransfer? src rows with
        | some block => .ok (replaceClosed src (closed evidence) (region block))
        | none => .ok (closed evidence)
      else
        match Flow.analyze src with
        | .ok block => .ok (region block)
        | .error err => .error ⟨some err.pc,none,err.reason⟩
  | .ok a =>
    let e := (recover a).getD ⟨src,Witness.lift a.schedule,ofFinite (Witness.lift_finite a.correct)⟩
    .ok (closed e)

def producerWith (p : Reading.Profile) : Producer := fun src => (prepare p src).map Plan.evidence

def producer := producerWith .evm64

/-- The default execution passes only add implementation metadata. Export
    the inherited HIR without constructing the unused executor plans. -/
def fromPlan (src : ByteArray) (plan : Except Diagnostic Plan) : Delivery :=
  ⟨(recoverProgram src).toHIR, Publication.output (fun _ => plan.map Plan.evidence) src⟩

def generateWith (p : Reading.Profile) (src : ByteArray) : Delivery :=
  fromPlan src (prepare p src)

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
  change Delivery.mk (recoverProgram src).toHIR (Publication.output (producerWith p) src) = _
  simp only [Decompiler.decompile,Pass.pipeline,List.foldl_cons,List.foldl_nil,
    simplify_hir,Publication.output_eq]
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

theorem generatedWith {p src out} (ok : (generateWith p src).high = .ok out) : Correct src out :=
  actual_output_sound (producerWith p) (Publication.output (producerWith p))
    (Publication.output_eq (producerWith p)) ok

theorem generated {src out} (ok : (generate src).high = .ok out) : Correct src out :=
  actual_output_sound producer (Publication.output producer) (Publication.output_eq producer) ok

/-- Avoid running the layout analysis just to print the checked document.
    The equality below binds both choices to the actual public delivery. -/
def commandWith (p : Reading.Profile) (full : Bool) (src : ByteArray) : Except Diagnostic String :=
  Publication.requestUsing Plan.evidence Plan.typed (prepare p src) src full Prod.snd

private theorem commandWith_eq (p : Reading.Profile) (full : Bool) (src : ByteArray) :
    commandWith p full src = Publication.text full (producerWith p) src :=
  Publication.requestUsing_eq Plan.evidence Plan.typed (prepare p src) src full Prod.snd

def command := commandWith .evm64

theorem commandWith_correct (p : Reading.Profile) : CommandCorrect (generateWith p) (commandWith p) :=
  fun full src => (commandWith_eq p full src).trans (Publication.text_eq full (producerWith p) src)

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
  Publication.requestUsing Plan.evidence Plan.typed (prepare p src) src false id

theorem commandPair_correct (p : Reading.Profile) (src : ByteArray) :
    commandPair p src = (generateWith p src).high.map (fun out => (out.text,out.reading)) :=
  (Publication.requestUsing_eq Plan.evidence Plan.typed (prepare p src) src false id).trans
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
