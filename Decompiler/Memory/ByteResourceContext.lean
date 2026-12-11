import Decompiler.Reading.ResourceContext
import Decompiler.Memory.BytePathFacts

namespace Decompiler.MemoryBytes.ResourceFacts

open EvmSemantics

/-- Follow the original address syntax and no-wrap tests using the consumer's
    existing fact index. Child queries always use that same incoming index:
    extracted resource facts are not fed back into their own justification.
    The resulting list retains the original parent/left/right order. -/
def indexedAddressFacts {facts : List Fact} (index : FactIndex.Index facts) :
    Expr → List Fact
  | expression@(.binary 1 left right) =>
      Reading.Resources.boundedAddressFact expression ::
        if (index.bounds left).hi + (index.bounds right).hi < UInt256.size then
          indexedAddressFacts index left ++ indexedAddressFacts index right
        else []
  | expression => [Reading.Resources.boundedAddressFact expression]

/-- Equality covers every expression and certified incoming index, including
    contradictory or out-of-word fact intervals. It preserves the exact
    ordered facts, not only the validity of the bounds that are emitted. -/
theorem indexedAddressFacts_eq {facts : List Fact} (index : FactIndex.Index facts)
    (expression : Expr) :
    indexedAddressFacts index expression =
      Reading.Resources.boundedAddressFacts facts expression := by
  induction expression with
  | binary op left right ih jh =>
    by_cases add : op = 1
    · subst op
      simp only [indexedAddressFacts,Reading.Resources.boundedAddressFacts,
        index.bounds_eq,ih,jh]
    · simp [indexedAddressFacts,Reading.Resources.boundedAddressFacts,add]
  | _ => rfl

/-- Extend a consumer's facts only with observations that its current flow
    state still carries. These are completed earlier stores, never a future
    successful operation or the query's own access. The unrestricted profile
    returns the original context, including its already constructed index. -/
def extend (profile : Reading.Profile) (context : FactIndex.Context)
    (observations : List CompletedStore) : FactIndex.Context :=
  match profile with
  | .unrestricted => context
  | .evm64 =>
    let extra := observations.flatMap fun observation =>
      indexedAddressFacts context.index observation.address
    ⟨context.facts ++ extra,context.index.append extra⟩

@[simp] theorem extend_unrestricted (context : FactIndex.Context)
    (observations : List CompletedStore) :
    extend .unrestricted context observations = context := rfl

theorem extend_facts (profile : Reading.Profile) (context : FactIndex.Context)
    (observations : List CompletedStore) :
    (extend profile context observations).facts = context.facts ++
      Reading.ResourceContext.facts profile context.facts observations := by
  cases profile <;> simp [extend,Reading.ResourceContext.facts,indexedAddressFacts_eq]

/-- The actual returned context equals the former list-query composition.
    Reusing the index changes neither published evidence nor its certified
    lookup contents, and unrestricted reading remains the identity. -/
theorem extend_eq_reference (profile : Reading.Profile) (context : FactIndex.Context)
    (observations : List CompletedStore) :
    extend profile context observations =
      match profile with
      | .unrestricted => context
      | .evm64 =>
        let extra := Reading.ResourceContext.facts profile context.facts observations
        ⟨context.facts ++ extra,context.index.append extra⟩ := by
  apply FactIndex.Context.eq_of_facts
  cases profile <;> simp [extend_facts,Reading.ResourceContext.facts]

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
