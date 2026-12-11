import Decompiler.Reading.ResourcesFacts
import Decompiler.Memory.ByteAccess
import Decompiler.Reading.LayoutFactsSound
import Decompiler.Memory.ByteScalarNames

namespace Decompiler.Reading.ResourceContext

open EvmSemantics EVM MemoryBytes

/-- A completed store observation must refer to an actual dynamic execution,
    not only a bytecode PC or a matching expression spelling. The consumer's
    frozen environment denotes the address of that same executed MSTORE.

    This is the explicit frontend obligation. The resource arithmetic below
    proves what follows from these witnesses; it does not assert that an
    arbitrary ByteFlow result has already established them. -/
inductive Witness (entry : Invocation) (source : ByteArray)
    (env : SSA.Ref → UInt256) (observation : CompletedStore) : Prop where
  | store {before after : State} {offset value : UInt256} {rest : List UInt256}
      (reachable : Steps (entry.start source) before)
      (site : before.pc.toNat = observation.site)
      (running : before.halt = .Running)
      (operation : before.decodedOp = some .MSTORE)
      (stack : before.stack = offset :: value :: rest)
      (step : Step before after)
      (success : after.halt = .Running)
      (actual : observation.address.eval env = some offset) :
      Witness entry source env observation

def Holds (entry : Invocation) (source : ByteArray) (env : SSA.Ref → UInt256)
    (observations : List CompletedStore) : Prop :=
  ∀ observation, observation ∈ observations → Witness entry source env observation

/-- The executable fact producer used by the cooperative reading analysis.
    Unrestricted gas produces no resource bounds. Selecting `evm64` determines
    which proven rule is available; `facts_sound` still requires a witness for
    every completed store used by that rule. -/
def facts (profile : Profile) (prior : List Fact) (observations : List CompletedStore) :
    List Fact :=
  match profile with
  | .unrestricted => []
  | .evm64 => observations.flatMap fun observation =>
      Resources.boundedAddressFacts prior observation.address

@[simp] theorem facts_unrestricted (prior : List Fact) (observations : List CompletedStore) :
    facts .unrestricted prior observations = [] := rfl

theorem Witness.factsHold (entry : Invocation) (source : ByteArray)
    (env : SSA.Ref → UInt256) (prior : List Fact) (observation : CompletedStore)
    (bounded : Profile.evm64.Holds entry.gas) (valid : FactsHold env prior)
    (witness : Witness entry source env observation) :
    FactsHold env (Resources.boundedAddressFacts prior observation.address) := by
  cases witness with
  | store reachable site running operation stack step success actual =>
    exact Resources.successfulMstore_facts entry source env prior observation.address valid
      reachable bounded running operation stack step success actual

/-- Soundness is for the actual production function, with source reachability
    and captured-address identity exposed instead of hidden in a profile flag. -/
theorem facts_sound (entry : Invocation) (source : ByteArray) (env : SSA.Ref → UInt256)
    (profile : Profile) (prior : List Fact) (observations : List CompletedStore)
    (bounded : profile.Holds entry.gas) (valid : FactsHold env prior)
    (witnesses : Holds entry source env observations) :
    FactsHold env (facts profile prior observations) := by
  cases profile with
  | unrestricted =>
    intro e range member
    simp only [facts,List.not_mem_nil] at member
  | evm64 =>
    intro e range member value actual
    obtain ⟨observation,available,inside⟩ := List.mem_flatMap.mp member
    exact Witness.factsHold entry source env prior observation bounded valid
      (witnesses observation available) e range inside value actual

/-- Filtering and path intersection can only discard obligations. This does
    not license unioning observations from mutually exclusive predecessors. -/
theorem Holds.subset (entry : Invocation) (source : ByteArray) (env : SSA.Ref → UInt256)
    {before after : List CompletedStore} (valid : Holds entry source env before)
    (kept : ∀ observation, observation ∈ after → observation ∈ before) :
    Holds entry source env after :=
  fun observation member => valid observation (kept observation member)

/-- A witness follows a consumer environment update only with an equality
    for the exact captured address expression. -/
theorem Witness.transport (entry : Invocation) (source : ByteArray)
    (before after : SSA.Ref → UInt256) (observation : CompletedStore)
    (witness : Witness entry source before observation)
    (unchanged : observation.address.eval before = observation.address.eval after) :
    Witness entry source after observation := by
  cases witness with
  | store reachable site running operation stack step success actual =>
    exact .store reachable site running operation stack step success (unchanged.symm.trans actual)

/-- The production stale-sample filter preserves the witnesses it retains.
    Observations mentioning the resampled source disappear before reuse. -/
theorem Holds.retire (entry : Invocation) (source : ByteArray)
    (before after : SSA.Ref → UInt256) (observations : List CompletedStore) (producer : Nat)
    (valid : Holds entry source before observations)
    (unchanged : ∀ ref, ref ≠ .word producer → before ref = after ref) :
    Holds entry source after (CompletedStore.retire producer observations) := by
  intro observation retained
  have original := (List.mem_filter.mp retained).1
  exact Witness.transport entry source before after observation (valid observation original)
    (CompletedStore.retire_eval producer observations observation retained before after unchanged)

theorem Holds.retireRange (entry : Invocation) (source : ByteArray)
    (before after : SSA.Ref → UInt256) (observations : List CompletedStore) (first stop : Nat)
    (valid : Holds entry source before observations)
    (unchanged : ∀ ref, CompletedStore.definedWithin first stop ref = false → before ref = after ref) :
    Holds entry source after (CompletedStore.retireRange first stop observations) := by
  intro observation retained
  have original := (List.mem_filter.mp retained).1
  exact Witness.transport entry source before after observation (valid observation original)
    (CompletedStore.retireRange_eval first stop observations observation retained before after unchanged)

/-- Only unconditional, already established same-sample identities may align
    an observation common to several paths. A conditional identity cannot
    silently turn one branch's address spelling into a global range bound. -/
def unconditionalAliases (identities : List LayoutFacts.ConditionalAlias) : List (Expr × Expr) :=
  identities.filterMap fun identity =>
    if identity.when_.isEmpty then some (identity.read,identity.equals) else none

theorem unconditionalAliases_sound (env : Environment) (identities : List LayoutFacts.ConditionalAlias)
    (valid : ∀ identity ∈ identities, identity.Holds env) :
    LayoutFacts.AliasesHold env (unconditionalAliases identities) := by
  intro pair member
  obtain ⟨identity,present,chosen⟩ := List.mem_filterMap.mp member
  split at chosen
  · rename_i empty
    have equal : (identity.read,identity.equals) = pair := Option.some.inj chosen
    have noConditions : identity.when_ = [] := List.isEmpty_iff.mp empty
    exact equal ▸ valid identity present (by simp [noConditions])
  · simp at chosen

/-- Expand a stable SSA address using a previously sampled load identity and
    common scalar names. Both substitutions preserve its exact word value;
    they neither re-read memory nor evaluate a new effectful operation. -/
def alignAddress (aliases : List (Expr × Expr)) (names : ScalarNames.Names)
    (expression : Expr) : Expr :=
  (LayoutFacts.aliasExpr aliases expression).substitute (ScalarNames.expandRef names)

theorem alignAddress_eval (env : Environment) (aliases : List (Expr × Expr))
    (names : ScalarNames.Names) (expression : Expr)
    (validAliases : LayoutFacts.AliasesHold env aliases)
    (validNames : ScalarNames.Agrees env.words names) :
    (alignAddress aliases names expression).eval env.words = expression.eval env.words := by
  unfold alignAddress
  rw [Expr.substitute_sound env.words _ (ScalarNames.expandRef_eval env.words names validNames)]
  exact LayoutFacts.aliasExpr_eval env aliases validAliases expression

def align (aliases : List (Expr × Expr)) (names : ScalarNames.Names)
    (observations : List CompletedStore) : List CompletedStore :=
  observations.map fun observation =>
    {observation with address := alignAddress aliases names observation.address}

theorem Holds.align (entry : Invocation) (source : ByteArray) (env : Environment)
    (observations : List CompletedStore) (aliases : List (Expr × Expr)) (names : ScalarNames.Names)
    (valid : Holds entry source env.words observations)
    (validAliases : LayoutFacts.AliasesHold env aliases)
    (validNames : ScalarNames.Agrees env.words names) :
    Holds entry source env.words (align aliases names observations) := by
  intro observation member
  obtain ⟨original,present,rfl⟩ := List.mem_map.mp member
  cases valid original present with
  | store reachable site running operation stack step success actual =>
    exact .store reachable site running operation stack step success
      ((alignAddress_eval env aliases names original.address validAliases validNames).trans actual)

/-- The production composition keeps raw-operand observations available
    across branch joins, then aligns them at the consumer before extracting
    resource bounds. Bounds remain local to this consumer context. -/
def factsWithAliases (profile : Profile) (prior : List Fact)
    (identities : List LayoutFacts.ConditionalAlias) (names : ScalarNames.Names)
    (observations : List CompletedStore) : List Fact :=
  facts profile prior (align (unconditionalAliases identities) names observations)

theorem factsWithAliases_sound (entry : Invocation) (source : ByteArray) (env : Environment)
    (profile : Profile) (prior : List Fact) (identities : List LayoutFacts.ConditionalAlias)
    (names : ScalarNames.Names) (observations : List CompletedStore)
    (bounded : profile.Holds entry.gas) (valid : FactsHold env.words prior)
    (witnesses : Holds entry source env.words observations)
    (validAliases : ∀ identity ∈ identities, identity.Holds env)
    (validNames : ScalarNames.Agrees env.words names) :
    FactsHold env.words (factsWithAliases profile prior identities names observations) :=
  facts_sound entry source env.words profile prior _ bounded valid
    (Holds.align entry source env observations _ names witnesses
      (unconditionalAliases_sound env identities validAliases) validNames)

end Decompiler.Reading.ResourceContext
