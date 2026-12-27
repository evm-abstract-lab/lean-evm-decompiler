import Decompiler.Reading.LayoutFacts
import Decompiler.Reading.LayoutSharing
import Decompiler.Reading.Profile

namespace Decompiler.Reading.LayoutCache

open MemoryBytes

/-- Every input used by layout recovery or scope-sensitive sharing belongs to
    the request. Equality is structural equality of these actual values, not a
    source PC, a hash, or a previous closure/precision status. -/
structure Request where
  input : Value
  context : LayoutFacts.Context
  samples : List Nat
  captures : List Nat
  /-- Completed call snapshots, never a call's pre-instruction source state.
      They participate in request identity because sharing can move their
      byte expressions only after the corresponding result binding. -/
  returns : List Nat := []
  /-- Region parameters have their own scope and namespace. A source sample
      at the same numeric header cannot authorize one of these bindings. -/
  regions : List RegionRef := []
  /-- Assumption contexts are part of query identity even when the currently
      recovered plan happens not to use their additional facts. -/
  profile : Profile := .unrestricted
  deriving Repr, DecidableEq, Inhabited

/-- A sampled operation still carries its original checkpoint and printed
    argument. An entry-stack reference is not accepted as an all-path sample. -/
@[specialize] private def availableExpr (samples : Nat → Bool) : Expr → Bool
  | .ref (.word producer) | .sampledHash producer => samples producer
  | .ref _ => false
  | .sampledUnary producer _ argument =>
      samples producer && availableExpr samples argument
  | .lit _ => true
  | .unary _ argument => availableExpr samples argument
  | .binary _ left right => availableExpr samples left && availableExpr samples right
  | .ternary _ a b c =>
      availableExpr samples a && availableExpr samples b && availableExpr samples c

/-- The sharing policy only observes membership in these four namespaces.
    Layout recovery keeps its indexed sets. A single forwarding check can
    instead ask about just the bindings its candidate actually mentions. -/
@[inline] def scopeBy (samples captures returns : Nat → Bool) (regions : RegionRef → Bool) :
    LayoutSharing.Scope :=
  let words := fun expressions => expressions.all (availableExpr samples)
  let bytes := fun values => values.all fun (value : Value) =>
    value.sourceSites.all returns && value.savedSites.all captures &&
      value.regionRefs.all regions
  {tests := fun tests => words (tests.flatMap ByteLift.Test.exprs) &&
      bytes (tests.flatMap ByteLift.Test.values)
   values := fun plan => words plan.exprs && bytes plan.values}

/-- Captured data can move only when its binding exists on every incoming
    path. All policy inputs are included in Request equality. -/
def Request.scope (request : Request) : LayoutSharing.Scope :=
  let samples := Std.HashSet.ofList request.samples
  let captures := Std.HashSet.ofList request.captures
  let returns := Std.HashSet.ofList request.returns
  let regions := Std.HashSet.ofList request.regions
  scopeBy samples.contains captures.contains returns.contains regions.contains

theorem Request.scope_eq (request : Request) :
    request.scope = scopeBy request.samples.contains request.captures.contains
      request.returns.contains request.regions.contains := by
  dsimp only [scope]
  congr 1 <;> funext _ <;> exact Std.HashSet.contains_ofList

/-- Only pure recovery/sharing results are memoized. Capture decoding, derived
    load aliases and numeric bounds are intentionally outside this result and
    must be computed from the caller's current content on every domain round. -/
structure Result where
  plan : LayoutFacts.Plan
  limited : Bool
  deriving Repr, DecidableEq, Inhabited

def Request.run (request : Request) : Result :=
  let recovered := LayoutFacts.recoverReport request.context request.input
  let sharing := LayoutSharing.reportWith request.scope recovered.plan
  {plan := sharing.accepted recovered.plan
   limited := recovered.limited || !sharing.stable}

/-- The cached payload is certified against the complete request that created
    it. Proofs are erased from executable code; the hit branch reuses the
    existing payload without invoking recovery or sharing again. -/
structure Cache where
  request : Request
  result : Result
  correct : result = request.run

def compute (request : Request) : Cache := ⟨request,request.run,rfl⟩

/-- Reuse is permitted only by actual equality of the complete requests. The
    returned cache is indexed by this invocation's request in both branches. -/
def resolve (request : Request) (previous : Option Cache) : Cache :=
  match previous with
  | none => compute request
  | some cached =>
      if equal : cached.request = request then
        ⟨request,cached.result,cached.correct.trans (congrArg Request.run equal)⟩
      else compute request

theorem resolve_request (request : Request) (previous : Option Cache) :
    (resolve request previous).request = request := by
  cases previous with
  | none => rfl
  | some cached => simp only [resolve]; split <;> rfl

/-- Exact equality includes both the chosen Plan and the precision-limit
    result of this invocation. It is the bridge for the production memo path. -/
theorem resolve_result (request : Request) (previous : Option Cache) :
    (resolve request previous).result = request.run := by
  have correct := (resolve request previous).correct
  simpa only [resolve_request] using correct

theorem resolve_hit (request : Request) (cached : Cache) (same : cached.request = request) :
    (resolve request (some cached)).result = cached.result := by
  simp only [resolve,same,↓reduceDIte]

theorem resolve_miss (request : Request) (cached : Cache) (different : cached.request ≠ request) :
    resolve request (some cached) = compute request := by
  simp only [resolve,different,↓reduceDIte]

theorem Request.run_plan (request : Request) :
    request.run.plan = LayoutSharing.shareWith request.scope
      (LayoutFacts.recoverReport request.context request.input).plan := rfl

theorem resolve_plan (request : Request) (previous : Option Cache) :
    (resolve request previous).result.plan = LayoutSharing.shareWith request.scope
      (LayoutFacts.recoverReport request.context request.input).plan := by
  rw [resolve_result,Request.run_plan]

theorem resolve_limited (request : Request) (previous : Option Cache) :
    (resolve request previous).result.limited = request.run.limited := by
  rw [resolve_result]

end Decompiler.Reading.LayoutCache
