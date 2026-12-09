import Decompiler.Reading.Cooperative
import Decompiler.Reading.LayoutRangeFacts

namespace Decompiler.Reading.Cooperative

open EvmSemantics MemoryBytes

/-- A capture name denotes the immutable bytes saved at that dynamic source
    checkpoint. This is an explicit source-analysis obligation, not a fact
    inferred from PC equality, an absent cycle, or an exhausted decoder budget.
    Extensional equality also requires the captured expression to succeed. -/
def CapturesHold (env : Environment) (content : FlowPlan) : Prop :=
  ∀ pc bytes, content.captures[pc]? = some bytes →
    ByteNormalize.Same (bytes.eval env) (some (Sequence.ofBytes (env.saved pc)))

private theorem decode32_zero32 : LayoutRange.decode32 (Sequence.zero 32) = 0 := by
  have equal : (Sequence.zero 32).Equivalent (Sequence.ofBytes (IR.be32 0)) := by
    constructor
    · simp [Sequence.zero,Sequence.ofBytes]
    · intro index
      by_cases inside : index < 32
      · rw [Sequence.zero_at,Sequence.ofBytes_at,Proof.Memory.be32_byte 0 index inside]
        simp [show (0 : UInt256).toNat = 0 from rfl]
      · simp [Sequence.at,Sequence.zero,Sequence.ofBytes,inside]
  exact (LayoutRange.decode32_equivalent equal).trans (LayoutRange.decode32_word 0)

/-- The actual finite decoder preserves the padded first word for every
    successful recognition. A missing capture or exhausted allowance yields
    no expression; no claim is made by an unsuccessful recognition. -/
theorem capturedWord_sound (env : Environment) (content : FlowPlan)
    (captures : CapturesHold env content) (fuel : Nat) (input : Value) (expression : Expr)
    (decoded : capturedWord content fuel input = some expression) :
    expression.eval env.words = (input.eval env).map LayoutRange.decode32 := by
  induction fuel generalizing input expression with
  | zero => simp [capturedWord] at decoded
  | succ fuel ih =>
    cases input with
    | word source =>
      have equal : source = expression := by simpa [capturedWord] using decoded
      subst expression
      cases computed : source.eval env.words <;>
        simp [Value.eval,computed,LayoutRange.decode32_word]
    | saved pc size =>
      by_cases width : size = numeral 32
      · subst size
        cases found : content.captures[pc]? with
        | none => simp [capturedWord,found] at decoded
        | some bytes =>
          have recognized : capturedWord content fuel bytes = some expression := by
            simpa [capturedWord,found,guard] using decoded
          have original := ih bytes expression recognized
          have captured := LayoutRange.decode32_same (captures pc bytes found)
          rw [original,captured]
          simp [Value.eval,numeral,Expr.eval,show (UInt256.ofNat 32).toNat = 32 from rfl,
            LayoutRange.decode32_slice32]
      · simp [capturedWord,width,guard,failure] at decoded
    | slice bytes offset size =>
      by_cases window : offset = numeral 0 ∧ size = numeral 32
      · obtain ⟨rfl,rfl⟩ := window
        have recognized : capturedWord content fuel bytes = some expression := by
          simpa [capturedWord,guard] using decoded
        rw [ih bytes expression recognized]
        cases computed : bytes.eval env <;>
          simp [Value.eval,numeral,Expr.eval,computed,show (UInt256.ofNat 32).toNat = 32 from rfl,
            LayoutRange.decode32_slice32]
      · simp [capturedWord,window,guard,failure] at decoded
    | zero size =>
      by_cases width : size = numeral 32
      · subst size
        have equal : numeral 0 = expression := by simpa [capturedWord] using decoded
        subst expression
        simp [Value.eval,numeral,Expr.eval,show (UInt256.ofNat 32).toNat = 32 from rfl,
          show UInt256.ofNat 0 = (0 : UInt256) from rfl,decode32_zero32]
      · simp [capturedWord,width] at decoded
    | empty | byte | source | region | returnedPrefix | storageWords | concat | select | imageWrite | imageSlice =>
      simp [capturedWord] at decoded

/-- Reverse expansion is licensed by the same relation as forward naming.
    The production predicate checks the forward lookup as well: an arbitrary
    duplicate entry for another producer is not justified by `Agrees`. -/
theorem analysisValue_eval (env : Environment) (content : FlowPlan) (pc : Nat)
    (agrees : ScalarNames.Agrees env.words (content.scalarNames.getD pc [])) (value : Value) :
    (analysisValue content pc value).eval env = value.eval env :=
  ScalarNames.expandValue_eval env _ agrees value

/-- This is the decoder actually called by `buildLayouts`. Capture identity
    and sampled-name agreement are explicit inputs; recognition alone proves
    neither. Missing or cyclic captures remain unsuccessful recognitions. -/
theorem loadDecoder_sound (env : Environment) (content : FlowPlan) (pc : Nat)
    (captures : CapturesHold env content)
    (agrees : ScalarNames.Agrees env.words (content.scalarNames.getD pc [])) :
    LayoutFacts.DecoderSound env LayoutRange.decode32 (loadDecoder content pc) := by
  intro input expression found
  cases decoded : capturedWord content (content.captures.size+1) input with
  | none => simp [loadDecoder,decoded] at found
  | some source =>
    simp only [loadDecoder,decoded,Option.map_some,Option.some.injEq,
      analysisValue,ScalarNames.expandValue,Value.substitute] at found
    rw [← found]
    exact (Expr.substitute_sound env.words _ (ScalarNames.expandRef_eval env.words _ agrees) source).trans
      (capturedWord_sound env content captures _ input source decoded)

theorem loadAliases_sound (env : Environment) (content : FlowPlan) (pc : Nat)
    (captures : CapturesHold env content)
    (agrees : ScalarNames.Agrees env.words (content.scalarNames.getD pc []))
    (plan : LayoutFacts.Plan)
    (sampled : some (env.words (.word pc)) = (plan.eval env).map LayoutRange.decode32) :
    ∀ identity ∈ LayoutFacts.loadAliases (.ref (.word pc)) (loadDecoder content pc) plan,
      identity.Holds env :=
  LayoutFacts.loadAliases_sound env LayoutRange.decode32 (.ref (.word pc)) (loadDecoder content pc)
    (loadDecoder_sound env content pc captures agrees) plan sampled

/-- Compose the actual recovery, scoped sharing, decoding and alias export.
    The source read and every consumed capture still have explicit dynamic
    snapshot premises; this does not turn queue closure into a frontend proof. -/
theorem recoveredLoadAliases_sound (env : Environment) (content : FlowPlan) (pc : Nat)
    (captures : CapturesHold env content)
    (agrees : ScalarNames.Agrees env.words (content.scalarNames.getD pc []))
    (scope : LayoutSharing.Scope) (context : LayoutFacts.Context) (valid : context.Holds env)
    (input : Value)
    (sampled : (input.eval env).map LayoutRange.decode32 = some (env.words (.word pc))) :
    let plan := LayoutSharing.shareWith scope (LayoutFacts.recoverReport context input).plan
    ∀ identity ∈ LayoutFacts.loadAliases (.ref (.word pc)) (loadDecoder content pc) plan,
      identity.Holds env := by
  dsimp only
  apply loadAliases_sound env content pc captures agrees
  rw [LayoutSharing.shareWith_eval,
    LayoutRange.decode32_same (LayoutFacts.recoverReport_sound env context valid input),sampled]

/-- The production memo path is the same recovery query, even when the
    previous cache belongs to different inputs. Decoding still uses this
    round's captures rather than a cached source-word identity. -/
theorem cachedLoadAliases_sound (env : Environment) (content : FlowPlan) (pc : Nat)
    (captures : CapturesHold env content)
    (agrees : ScalarNames.Agrees env.words (content.scalarNames.getD pc []))
    (request : LayoutCache.Request) (previous : Option LayoutCache.Cache)
    (valid : request.context.Holds env)
    (sampled : (request.input.eval env).map LayoutRange.decode32 = some (env.words (.word pc))) :
    ∀ identity ∈ LayoutFacts.loadAliases (.ref (.word pc)) (loadDecoder content pc)
      (LayoutCache.resolve request previous).result.plan, identity.Holds env := by
  rw [LayoutCache.resolve_plan]
  exact recoveredLoadAliases_sound env content pc captures agrees request.scope
    request.context valid request.input sampled

theorem cachedWordBounds_sound (env : Environment)
    (request : LayoutCache.Request) (previous : Option LayoutCache.Cache)
    (valid : request.context.Holds env) (word : UInt256)
    (sampled : request.input.eval env = some (Sequence.ofBytes (IR.be32 word))) :
    (LayoutRange.wordBounds request.context.ranges
      (LayoutCache.resolve request previous).result.plan).holds word := by
  rw [LayoutCache.resolve_plan]
  exact LayoutRange.capturedWordBoundsWith_sound env request.scope request.context
    valid request.input word sampled

end Decompiler.Reading.Cooperative
