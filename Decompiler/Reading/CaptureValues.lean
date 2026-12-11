import Decompiler.Reading.LayoutRangeFacts
import Decompiler.Reading.ByteCanonicalClosure
import Decompiler.Memory.ByteScalarNames

namespace Decompiler.Reading.CaptureValues

open EvmSemantics MemoryBytes

/-- A replacement names the immutable bytes captured at a source checkpoint.
    The producer's expression is admitted by the frontend only while its
    scalar dependencies still denote those same saved values. -/
abbrev Lookup := Nat → Option Value

/-- A sampled scalar denotes the saved result at its checkpoint. Byte
    forwarding uses that reference at every nesting depth; keeping the inline
    operation syntax would invite a renderer to execute a fresh state read. -/
def captureSamples : Expr → Expr
  | .sampledHash site | .sampledUnary site _ _ => .ref (.word site)
  | .unary op value => .unary op (captureSamples value)
  | .binary op left right => .binary op (captureSamples left) (captureSamples right)
  | .ternary op a b c => .ternary op (captureSamples a) (captureSamples b) (captureSamples c)
  | other => other

theorem captureSamples_eval (env : SSA.Ref → UInt256) (expression : Expr) :
    (captureSamples expression).eval env = expression.eval env := by
  induction expression <;> simp_all only [captureSamples,Expr.eval]

/-- The exact obligation of capture forwarding. A source site alone is not
    evidence that two dynamic visits share a value. The caller must supply
    the matching snapshot in the consumer's environment. -/
def Holds (env : Environment) (lookup : Lookup) : Prop :=
  ∀ site replacement, lookup site = some replacement →
    ByteNormalize.Same (replacement.eval env)
      (some (Sequence.ofBytes (env.saved site)))

/-- Replace saved byte aliases before collecting demand. The original query
    width is retained even when the underlying capture has a different width.
    Only children of the original expression are visited: replacements are
    immutable definitions, not an unbounded recursive macro expansion. -/
def expand (lookup : Lookup) : Value → Value
  | .saved site size => match lookup site with
      | none => .saved site size
      | some replacement => .slice replacement (numeral 0) size
  | .concat left right => .concat (expand lookup left) (expand lookup right)
  | .slice bytes offset size => .slice (expand lookup bytes) offset size
  | .select condition yes no => .select condition (expand lookup yes) (expand lookup no)
  | .imageWrite previous offset words bytes =>
      .imageWrite (expand lookup previous) offset words (expand lookup bytes)
  | .imageSlice previous offset size => .imageSlice (expand lookup previous) offset size
  | value => value

/-- Production capture forwarding preserves success, failure, exact length,
    and every padded byte. This proof is independent of a particular memory
    slot, selector, storage encoding, or control-flow location. -/
theorem expand_sound (env : Environment) (lookup : Lookup)
    (valid : Holds env lookup) (value : Value) :
    ByteNormalize.Same ((expand lookup value).eval env) (value.eval env) := by
  induction value with
  | saved site size =>
      cases found : lookup site with
      | none => simpa [expand,found] using ByteNormalize.Same.refl ((Value.saved site size).eval env)
      | some replacement =>
          have known := (valid site replacement found).slice
            (some (UInt256.ofNat 0)) (size.eval env.words)
          simpa [expand,found,Value.eval,numeral,Expr.eval] using known
  | concat left right ih jh => exact ih.concat jh
  | slice bytes offset size ih => exact ih.slice _ _
  | select condition yes no ih jh => exact ih.choose jh _
  | imageWrite previous offset words bytes ih jh => exact ih.write jh _ _
  | imageSlice previous offset size ih => exact ih.query _ _
  | empty | word | byte | zero | source | region | returnedPrefix | storageWords => exact ByteNormalize.Same.refl _

def normalize (facts : List Fact) (lookup : Lookup) (value : Value) : Value :=
  ByteNormalize.normalizeUnder facts (expand lookup value)

theorem normalize_sound (env : Environment) (facts : List Fact)
    (ranges : FactsHold env.words facts) (lookup : Lookup)
    (valid : Holds env lookup) (value : Value) :
    ByteNormalize.Same ((normalize facts lookup value).eval env) (value.eval env) :=
  (ByteNormalize.normalizeUnder_sound env facts ranges _).trans
    (expand_sound env lookup valid value)

/-- Scalar aliases are recovered before the byte pass. Keeping the two
    substitutions together matters: a word alias may expose the named
    remainder or rounded length on which a byte rule depends. -/
def prepare (names : ScalarNames.Names) (bind : SSA.Ref → Option Expr)
    (value : Value) : Value :=
  ScalarNames.expandValue names (value.substitute bind)

theorem prepare_eval (env : Environment) (names : ScalarNames.Names)
    (named : ScalarNames.Agrees env.words names) (bind : SSA.Ref → Option Expr)
    (bound : ∀ ref expression, bind ref = some expression →
      expression.eval env.words = some (env.words ref)) (value : Value) :
    (prepare names bind value).eval env = value.eval env := by
  rw [prepare,ScalarNames.expandValue_eval env names named]
  induction value <;> simp_all only [Value.substitute,Value.eval,
    Expr.substitute_sound env.words bind bound]

/-- Prepare the RHS of a source capture equation without adding a saved
    binding. The frontend still checks the equation's checkpoint and all of
    the replacement's dependencies before moving it to a later consumer. -/
def prepareLookup (names : ScalarNames.Names) (bind : SSA.Ref → Option Expr)
    (lookup : Lookup) : Lookup := fun site => (lookup site).map (prepare names bind)

/-- Preparing an archived equation preserves the exact captured bytes,
    including failure and length. The hypotheses are the same source-name
    and snapshot equations required by normal capture forwarding; a table
    entry or a reused physical source PC does not establish them by itself. -/
theorem prepareLookup_holds (env : Environment) (names : ScalarNames.Names)
    (named : ScalarNames.Agrees env.words names) (bind : SSA.Ref → Option Expr)
    (bound : ∀ ref expression, bind ref = some expression →
      expression.eval env.words = some (env.words ref))
    (lookup : Lookup) (captured : Holds env lookup) :
    Holds env (prepareLookup names bind lookup) := by
  intro site replacement found
  cases original : lookup site with
  | none => simp [prepareLookup,original] at found
  | some value =>
    simp only [prepareLookup,original,Option.map_some,Option.some.injEq] at found
    subst replacement
    rw [prepare_eval env names named bind bound]
    exact captured site value original

/-- This is the production order: expose checked scalar aliases, forward
    available captured bytes, then close the mask/slice/normalization rules.
    The caller provides snapshot equations; source-PC equality on its own
    is deliberately not one of those equations. -/
def rewrite (facts : List Fact) (names : ScalarNames.Names)
    (bind : SSA.Ref → Option Expr) (lookup : Lookup)
    (resolve : ByteCanonical.WordBytes) (value : Value) : Value :=
  ByteCanonical.canonicalize facts resolve
    (normalize facts lookup (prepare names bind value))

/-- A refusal retains the input value while exposing the incomplete
    normalization attempt to the cooperative frontend's precision report. -/
def rewriteReport (facts : List Fact) (names : ScalarNames.Names)
    (bind : SSA.Ref → Option Expr) (lookup : Lookup)
    (resolve : ByteCanonical.WordBytes) (value : Value) : Analysis.FixedPoint.Result Value :=
  ByteCanonical.canonicalizeReport facts resolve
    (normalize facts lookup (prepare names bind value))

theorem rewrite_sound (env : Environment) (facts : List Fact)
    (ranges : FactsHold env.words facts) (names : ScalarNames.Names)
    (named : ScalarNames.Agrees env.words names) (bind : SSA.Ref → Option Expr)
    (bound : ∀ ref expression, bind ref = some expression →
      expression.eval env.words = some (env.words ref))
    (lookup : Lookup) (captured : Holds env lookup)
    (resolve : ByteCanonical.WordBytes) (resolved : resolve.Holds env) (value : Value) :
    ByteNormalize.Same ((rewrite facts names bind lookup resolve value).eval env)
      (value.eval env) := by
  unfold rewrite
  have same := (ByteCanonical.canonicalize_same env facts ranges resolve resolved
    (normalize facts lookup (prepare names bind value))).trans
    (normalize_sound env facts ranges lookup captured (prepare names bind value))
  rw [prepare_eval env names named bind bound value] at same
  exact same

/-- Decode only a whole recovered word. The normalization's checked width
    rewrite has already discharged padded-slice boundaries. -/
def word? (facts : List Fact) (lookup : Lookup) (value : Value) : Option Expr :=
  match normalize facts lookup value with
  | .word expression => some expression
  | _ => none

theorem word?_sound (env : Environment) (facts : List Fact)
    (ranges : FactsHold env.words facts) (lookup : Lookup)
    (valid : Holds env lookup) (value : Value) (expression : Expr)
    (found : word? facts lookup value = some expression) :
    expression.eval env.words = (value.eval env).map LayoutRange.decode32 := by
  cases normalized : normalize facts lookup value <;>
    simp only [word?,normalized] at found <;> try contradiction
  case word e =>
    cases found
    have same := LayoutRange.decode32_same (normalize_sound env facts ranges lookup valid value)
    rw [normalized] at same
    cases computed : expression.eval env.words <;>
      simpa [Value.eval,computed,LayoutRange.decode32_word] using same

/-- A layout without resource guards or physical fallbacks is already one
    byte expression. This exact conversion allows algebraic normalization to
    see a prefix and tail together rather than optimizing isolated leaves. -/
def plain? : LayoutFacts.Plan → Option Value
  | .value value => some value
  | .concat left right => return .concat (← plain? left) (← plain? right)
  | .slice bytes offset size => return .slice (← plain? bytes) offset size
  | .select condition yes no => return .select condition (← plain? yes) (← plain? no)
  | .guarded .. | .fallback .. => none

theorem plain?_eval (env : Environment) (plan : LayoutFacts.Plan) (value : Value)
    (found : plain? plan = some value) : value.eval env = plan.eval env := by
  induction plan generalizing value with
  | value bytes => simpa [LayoutFacts.Plan.eval] using congrArg (Value.eval env) (Option.some.inj found).symm
  | concat left right ih jh =>
      cases hl : plain? left <;> cases hr : plain? right <;>
        simp [plain?,hl,hr] at found
      case some.some a b =>
        subst value
        simp only [Value.eval,LayoutFacts.Plan.eval,ih a hl,jh b hr]
  | slice bytes offset size ih =>
      cases hb : plain? bytes <;> simp [plain?,hb] at found
      case some bytes =>
        subst value
        simp only [Value.eval,LayoutFacts.Plan.eval,ih bytes hb]
  | select condition yes no ih jh =>
      cases hy : plain? yes <;> cases hn : plain? no <;>
        simp [plain?,hy,hn] at found
      case some.some y n =>
        subst value
        simp only [Value.eval,LayoutFacts.Plan.eval,ih y hy,jh n hn]
  | guarded | fallback => simp [plain?] at found

/-- Normalize the largest guard-free expression as a unit. Resource choices
    remain explicit, and a physical fallback is never silently rewritten into
    a successful layout. The same plan is consumed by demand and rendering. -/
def rewritePlan (rewrite : Value → Value) (plan : LayoutFacts.Plan) : LayoutFacts.Plan :=
  match plain? plan with
  | some bytes => .raw (rewrite bytes)
  | none => match plan with
      | .concat left right => .concat (rewritePlan rewrite left) (rewritePlan rewrite right)
      | .slice bytes offset size => .slice (rewritePlan rewrite bytes) offset size
      | .select condition yes no => .select condition (rewritePlan rewrite yes) (rewritePlan rewrite no)
      | .guarded tests yes no => .guarded tests (rewritePlan rewrite yes) (rewritePlan rewrite no)
      | other => other

/-- Follow precisely the same maximal guard-free regions as `rewritePlan`.
    A skipped physical fallback is exact and therefore is not itself an
    incomplete normalization attempt. -/
def planStable (stable : Value → Bool) (plan : LayoutFacts.Plan) : Bool :=
  match plain? plan with
  | some bytes => stable bytes
  | none => match plan with
      | .concat left right => planStable stable left && planStable stable right
      | .slice bytes _ _ => planStable stable bytes
      | .select _ yes no | .guarded _ yes no => planStable stable yes && planStable stable no
      | _ => true

/-- Compute the selected bytes and their stability together. Each maximal
    guard-free region invokes `selected` exactly once; the old separate plan
    and stability traversals would independently repeat its normalization.
    Resource guards and physical fallbacks keep precisely the same boundary. -/
def rewritePlanReport (selected : Value → Value × Bool)
    (plan : LayoutFacts.Plan) : LayoutFacts.Plan × Bool :=
  match plain? plan with
  | some bytes =>
      let report := selected bytes
      (.raw report.1,report.2)
  | none => match plan with
      | .concat left right =>
          let a := rewritePlanReport selected left
          let b := rewritePlanReport selected right
          (.concat a.1 b.1,a.2 && b.2)
      | .slice bytes offset size =>
          let report := rewritePlanReport selected bytes
          (.slice report.1 offset size,report.2)
      | .select condition yes no =>
          let a := rewritePlanReport selected yes
          let b := rewritePlanReport selected no
          (.select condition a.1 b.1,a.2 && b.2)
      | .guarded tests yes no =>
          let a := rewritePlanReport selected yes
          let b := rewritePlanReport selected no
          (.guarded tests a.1 b.1,a.2 && b.2)
      | other => (other,true)

/-- This is an exact implementation equality for every selection function,
    including refusals. Sharing the traversal changes neither the selected
    plan nor the conjunction of all existing stability decisions. -/
theorem rewritePlanReport_eq (selected : Value → Value × Bool)
    (plan : LayoutFacts.Plan) :
    rewritePlanReport selected plan =
      (rewritePlan (fun value => (selected value).1) plan,
        planStable (fun value => (selected value).2) plan) := by
  induction plan with
  | value bytes => rfl
  | concat left right ih jh =>
      rw [rewritePlanReport,rewritePlan,planStable]
      cases found : plain? (.concat left right) with
      | some bytes => rfl
      | none => simp only [ih,jh]
  | slice bytes offset size ih =>
      rw [rewritePlanReport,rewritePlan,planStable]
      cases found : plain? (.slice bytes offset size) with
      | some value => rfl
      | none => simp only [ih]
  | select condition yes no ih jh =>
      rw [rewritePlanReport,rewritePlan,planStable]
      cases found : plain? (.select condition yes no) with
      | some bytes => rfl
      | none => simp only [ih,jh]
  | guarded tests yes no ih jh =>
      simp only [rewritePlanReport,rewritePlan,planStable,plain?,ih,jh]
  | fallback window => rfl

@[simp] theorem rewritePlanReport_fst (selected : Value → Value × Bool)
    (plan : LayoutFacts.Plan) :
    (rewritePlanReport selected plan).1 =
      rewritePlan (fun value => (selected value).1) plan :=
  congrArg Prod.fst (rewritePlanReport_eq selected plan)

@[simp] theorem rewritePlanReport_snd (selected : Value → Value × Bool)
    (plan : LayoutFacts.Plan) :
    (rewritePlanReport selected plan).2 =
      planStable (fun value => (selected value).2) plan :=
  congrArg Prod.snd (rewritePlanReport_eq selected plan)

theorem rewritePlan_sound (env : Environment) (rewrite : Value → Value)
    (valid : ∀ value, ByteNormalize.Same ((rewrite value).eval env) (value.eval env))
    (plan : LayoutFacts.Plan) :
    ByteNormalize.Same ((rewritePlan rewrite plan).eval env) (plan.eval env) := by
  induction plan with
  | value bytes =>
      simpa [rewritePlan,plain?,LayoutFacts.Plan.raw_eval,LayoutFacts.Plan.eval] using valid bytes
  | concat left right ih jh =>
      rw [rewritePlan]
      cases found : plain? (.concat left right) with
      | some bytes =>
          simp only [LayoutFacts.Plan.raw_eval]
          rw [← plain?_eval env _ bytes found]
          exact valid bytes
      | none => exact ih.concat jh
  | slice bytes offset size ih =>
      rw [rewritePlan]
      cases found : plain? (.slice bytes offset size) with
      | some value =>
          simp only [LayoutFacts.Plan.raw_eval]
          rw [← plain?_eval env _ value found]
          exact valid value
      | none => exact ih.slice _ _
  | select condition yes no ih jh =>
      rw [rewritePlan]
      cases found : plain? (.select condition yes no) with
      | some bytes =>
          simp only [LayoutFacts.Plan.raw_eval]
          rw [← plain?_eval env _ bytes found]
          exact valid bytes
      | none => exact ih.choose jh _
  | guarded tests yes no ih jh =>
      simp only [rewritePlan,plain?]
      by_cases chosen : tests.all (ByteLift.Test.eval env) = true
      · simpa [LayoutFacts.Plan.eval,chosen] using ih
      · simpa [LayoutFacts.Plan.eval,chosen] using jh
  | fallback window => exact ByteNormalize.Same.refl _

/-- The single traversal inherits the established plan semantics directly;
    no new evaluator, convergence assumption or reduced safety check is used. -/
theorem rewritePlanReport_sound (env : Environment) (selected : Value → Value × Bool)
    (valid : ∀ value, ByteNormalize.Same ((selected value).1.eval env) (value.eval env))
    (plan : LayoutFacts.Plan) :
    ByteNormalize.Same ((rewritePlanReport selected plan).1.eval env) (plan.eval env) := by
  rw [rewritePlanReport_fst]
  exact rewritePlan_sound env (fun value => (selected value).1) valid plan

end Decompiler.Reading.CaptureValues
