import Decompiler.Reading.ResourceContext
import Decompiler.Memory.BytePathFacts

namespace Decompiler.MemoryBytes.ResourceFacts

open EvmSemantics

/-- Extend a consumer's facts only with observations that its current flow
    state still carries. These are completed earlier stores, never a future
    successful operation or the query's own access. The unrestricted profile
    returns the original context, including its already constructed index. -/
def extend (profile : Reading.Profile) (context : FactIndex.Context)
    (observations : List CompletedStore) : FactIndex.Context :=
  match profile with
  | .unrestricted => context
  | .evm64 =>
    let extra := Reading.ResourceContext.facts profile context.facts observations
    ⟨context.facts ++ extra,context.index.append extra⟩

@[simp] theorem extend_unrestricted (context : FactIndex.Context)
    (observations : List CompletedStore) :
    extend .unrestricted context observations = context := rfl

theorem extend_facts (profile : Reading.Profile) (context : FactIndex.Context)
    (observations : List CompletedStore) :
    (extend profile context observations).facts = context.facts ++
      Reading.ResourceContext.facts profile context.facts observations := by
  cases profile <;> simp [extend,Reading.ResourceContext.facts]

/-- The extra precision remains conditional on the real source execution,
    entry gas bound, and current dynamic address identities. Neither selecting
    the profile nor closing the worklist supplies these witnesses by itself. -/
theorem extend_sound (entry : Invocation) (source : ByteArray)
    (env : SSA.Ref → UInt256) (profile : Reading.Profile)
    (context : FactIndex.Context) (observations : List CompletedStore)
    (bounded : profile.Holds entry.gas) (valid : FactsHold env context.facts)
    (witnesses : Reading.ResourceContext.Holds entry source env observations) :
    FactsHold env (extend profile context observations).facts := by
  rw [extend_facts]
  intro expression range member value actual
  rcases List.mem_append.mp member with original | added
  · exact valid expression range original value actual
  · exact Reading.ResourceContext.facts_sound entry source env profile context.facts
      observations bounded valid witnesses expression range added value actual

end Decompiler.MemoryBytes.ResourceFacts
