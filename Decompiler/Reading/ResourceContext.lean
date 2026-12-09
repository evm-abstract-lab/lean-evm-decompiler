import Decompiler.Reading.ResourcesFacts
import Decompiler.Memory.ByteAccess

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

end Decompiler.Reading.ResourceContext
