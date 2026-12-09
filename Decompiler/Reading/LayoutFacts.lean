import Decompiler.Reading.ByteLiftGuards
import Decompiler.Memory.ByteNormalize
import Decompiler.Reading.BranchFacts

namespace Decompiler.Reading.LayoutFacts

open EvmSemantics MemoryBytes ByteLift

/-- A sampled read equals this expression only when every listed hypothesis
    holds. It is deliberately a different type from an unconditional alias.
    The producer identity remains the original load checkpoint. -/
structure ConditionalAlias where
  when_ : List Test
  read : Expr
  equals : Expr
  deriving Repr, DecidableEq, Inhabited

/-- A consumer's immutable analysis context. `aliases` are already established
    same-sample equalities. Conditional identities enter only the successful
    layout alternative carrying their hypotheses, never the source CFG. -/
structure Context where
  ranges : List Fact := []
  assumptions : List Test := []
  aliases : List (Expr × Expr) := []
  conditional : List ConditionalAlias := []
  deriving Repr, DecidableEq, Inhabited

/-- The recovered byte expression is an analysis result, shared by dependency
    closure and rendering. `guarded` is a pure semantic case split, not a source
    require. Its fallback is still the exact finite original placement. -/
inductive Plan where
  | value (bytes : Value)
  | concat (left right : Plan)
  | slice (bytes : Plan) (offset size : Expr)
  | select (condition : Expr) (yes no : Plan)
  | guarded (tests : List Test) (yes no : Plan)
  | fallback (window : Window)
  deriving Repr, DecidableEq, Inhabited

def Plan.exprs : Plan → List Expr
  | .value bytes => bytes.exprs
  | .concat left right => left.exprs ++ right.exprs
  | .slice bytes offset size => bytes.exprs ++ [offset,size]
  | .select condition yes no => condition :: (yes.exprs ++ no.exprs)
  | .guarded tests yes no => tests.flatMap Test.exprs ++ yes.exprs ++ no.exprs
  | .fallback window => window.source.exprs

def Plan.values : Plan → List Value
  | .value bytes => [bytes]
  | .concat left right => left.values ++ right.values
  | .slice bytes _ _ => bytes.values
  | .select _ yes no => yes.values ++ no.values
  | .guarded tests yes no => tests.flatMap Test.values ++ yes.values ++ no.values
  | .fallback window => [window.source]

def Plan.savedSites (plan : Plan) : List Nat := plan.values.flatMap Value.savedSites
def Plan.sourceSites (plan : Plan) : List Nat := plan.values.flatMap Value.sourceSites
def Plan.regionRefs (plan : Plan) : List RegionRef := plan.values.flatMap Value.regionRefs

/-- Expose every nested choice to the common plan consumer, including values
    retained because a recovery budget is exhausted. No later renderer pass
    invents a different dependency tree for such a value. -/
def Plan.raw : Value → Plan
  | .concat left right => .concat (raw left) (raw right)
  | .slice bytes offset size => .slice (raw bytes) offset size
  | .select condition yes no => .select condition (raw yes) (raw no)
  | bytes@(.imageSlice ..) => match lower? bytes with
      | some window => .fallback window
      | none => .value bytes
  | other => .value other

def Plan.eval (env : Environment) : Plan → Option Sequence
  | .value bytes => bytes.eval env
  | .concat left right => do return (← left.eval env).concat (← right.eval env)
  | .slice bytes offset size => do
      return (← bytes.eval env).slice (← offset.eval env.words).toNat (← size.eval env.words).toNat
  | .select condition yes no => do
      if (← condition.eval env.words).toNat == 0 then no.eval env else yes.eval env
  | .guarded tests yes no => if tests.all (Test.eval env) then yes.eval env else no.eval env
  | .fallback window => window.fallback env

/-- Removing a redundant split does not change strict source evaluation:
    the original branch expression must be total before it is discarded. -/
def choose (condition : Expr) (yes no : Plan) : Plan :=
  if yes == no && ByteQuery.scalarTotal condition then yes else .select condition yes no

theorem choose_eval (env : Environment) (condition : Expr) (yes no : Plan) :
    (choose condition yes no).eval env = (Plan.select condition yes no).eval env := by
  unfold choose
  split
  · rename_i same
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨value,computed⟩ := ByteQuery.scalarTotal_sound env.words condition same.2
    simp [Plan.eval,computed,same.1]
  · rfl

def aliasExpr (aliases : List (Expr × Expr)) (expression : Expr) : Expr :=
  expression.substitute fun ref => (aliases.find? (·.1 == .ref ref)).map (·.2)

def aliasValue (aliases : List (Expr × Expr)) (value : Value) : Value :=
  value.substitute fun ref => (aliases.find? (·.1 == .ref ref)).map (·.2)

/-- An ordinary byte choice contributes a scoped natural hypothesis. These
    are conditions already tested by the original expression, not inferred
    assumptions about storage encodings or gas. -/
def branchTest (condition : Expr) (yes : Bool) : Test :=
  if yes then .atMost (.literal 1) (.word condition)
  else .equal (.word condition) (.literal 0)

def Context.branch (ctx : Context) (condition : Expr) (yes : Bool) : Context :=
  { ctx with
    ranges := BranchFacts.assume ctx.ranges condition yes
    assumptions := branchTest condition yes :: ctx.assumptions }

structure RecoveryReport where
  plan : Plan
  /-- A real optional recovery/normalization allowance was exhausted. This
      never means infeasible or silently upgrades to an internal fixed point. -/
  limited : Bool := false
  deriving Repr, DecidableEq, Inhabited

def guarded (tests : List Test) (yes no : Plan) : Plan :=
  if tests.isEmpty then yes else .guarded tests yes no

def recoverWindow (ctx : Context) (input : Value) : RecoveryReport := Id.run do
  let some original := lower? input | return ⟨.value input,false⟩
  let fallback := Plan.fallback original
  let base := aliasValue ctx.aliases input
  let mut best := fallback
  let mut cost := none
  let mut limited := false
  if let some window := lower? base then
    if let some candidate := window.candidates.head? then
      let tests := ByteLiftGuards.simplifyUnder ctx.ranges ctx.assumptions (candidate.tests window)
      if !tests.any (ByteLiftGuards.refuted ctx.ranges ctx.assumptions) then
        let fast := candidate.fast window
        let normalized := ByteNormalize.normalizeUnderReport ctx.ranges fast
        limited := limited || !normalized.stable
        best := guarded tests (.raw (normalized.accepted fast)) fallback
        cost := some tests.length
  -- A conditional load identity may make the destination of a later query
  -- known. Its own hypotheses remain outside the new successful expression.
  -- The fallback always queries the original image and original destination.
  for identity in ctx.conditional do
    if identity.when_.any (ByteLiftGuards.refuted ctx.ranges ctx.assumptions) then continue
    let substituted := aliasValue [(identity.read,identity.equals)] base
    if substituted == base then continue
    let some window := lower? substituted | continue
    let some candidate := window.candidates.head? | continue
    let needed := ByteLiftGuards.simplifyUnder ctx.ranges ctx.assumptions identity.when_
    let remaining := ByteLiftGuards.simplifyUnder ctx.ranges (needed ++ ctx.assumptions)
      (candidate.tests window)
    if remaining.any (ByteLiftGuards.refuted ctx.ranges (needed ++ ctx.assumptions)) then continue
    let tests := needed ++ remaining
    if cost.isNone || cost.any (tests.length ≤ ·) then
      let fast := candidate.fast window
      let normalized := ByteNormalize.normalizeUnderReport ctx.ranges fast
      limited := limited || !normalized.stable
      best := guarded tests (.raw (normalized.accepted fast)) fallback
      cost := some tests.length
  return ⟨best,limited⟩

def recoverFuel : Nat → Context → Value → RecoveryReport
  | 0,_,input => ⟨.raw input,true⟩
  | fuel+1,ctx,input =>
    match input with
    | .select condition yes no =>
      let condition := aliasExpr ctx.aliases condition
      let range := boundsWith ctx.ranges condition
      if ByteQuery.scalarTotal condition && range.hi == 0 then recoverFuel fuel ctx no
      else if ByteQuery.scalarTotal condition && 0 < range.lo then recoverFuel fuel ctx yes
      else
        let a := recoverFuel fuel (ctx.branch condition true) yes
        let b := recoverFuel fuel (ctx.branch condition false) no
        ⟨choose condition a.plan b.plan,a.limited || b.limited⟩
    | .concat left right =>
        let a := recoverFuel fuel ctx left
        let b := recoverFuel fuel ctx right
        ⟨.concat a.plan b.plan,a.limited || b.limited⟩
    | .slice bytes offset size =>
        let result := recoverFuel fuel ctx bytes
        ⟨.slice result.plan (aliasExpr ctx.aliases offset) (aliasExpr ctx.aliases size),result.limited⟩
    | .imageSlice .. => recoverWindow ctx input
    | other => ⟨.value (aliasValue ctx.aliases other),false⟩

/-- Recovery is finite and deterministic; the returned tree is comparable and
    can be stored in the cooperative analysis snapshot. Each normalization's
    real status is retained, separately from the coordinator's own closure. -/
def recoverReport (ctx : Context) (input : Value) : RecoveryReport :=
  let initial := aliasValue ctx.aliases input
  let normalized := ByteNormalize.normalizeUnderReport ctx.ranges initial
  let input := normalized.accepted initial
  let result := recoverFuel (input.nodes+1) ctx input
  {result with limited := result.limited || !normalized.stable}

def recover (ctx : Context) (input : Value) : Plan := (recoverReport ctx input).plan

/-- Extract only successful, dominating alternatives of a recovered load.
    `decode` resolves captured bytes to their already evaluated source word;
    it must not sample storage or returndata again. Failure alternatives of
    a conjunction are deliberately not promoted to a positive hypothesis. -/
def loadAliasVisit (read : Expr) (decode : Value → Option Expr) (conditions : List Test) :
    Plan → List ConditionalAlias
  | .value bytes => match decode bytes with
    | some value => [{when_ := conditions,read,equals := value}]
    | none => []
  | .select condition yes no =>
      loadAliasVisit read decode (conditions ++ [branchTest condition true]) yes ++
      loadAliasVisit read decode (conditions ++ [branchTest condition false]) no
  | .guarded tests yes _ => loadAliasVisit read decode (conditions ++ tests) yes
  | .concat .. | .slice .. | .fallback .. => []

def loadAliases (read : Expr) (decode : Value → Option Expr) (plan : Plan) : List ConditionalAlias :=
  loadAliasVisit read decode [] plan

end Decompiler.Reading.LayoutFacts
