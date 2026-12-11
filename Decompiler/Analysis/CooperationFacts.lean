import Decompiler.Analysis.Cooperation

/-!
Semantic contracts for the cooperation protocol.

The client chooses the concrete input universe and the meaning of every fact.
It proves each reducer against those predicates once; the executable scheduler
does not construct a reachability proof at each node. The theorems below apply
to the same `publish`, `commit`, and bounded `solve` used by production clients.

The ordinary protocol deliberately also accepts candidate-producing queries.
Using that entry point establishes its scheduling/closure properties only.
Semantic soundness is obtained when the actual rules satisfy `Reducer.sound`;
this file does not assume existing frontend checks have that theorem already.
-/

namespace Decompiler.Analysis.Cooperation

variable {Key Value Task Concrete : Type}

/-- Every available payload is a valid guarantee for the whole fixed input
    universe. A different universe requires a new generation and new seeds. -/
def Snapshot.Sound (input : Concrete → Prop)
    (holds : Key → Value → Concrete → Prop) (snapshot : Snapshot Key Value) : Prop :=
  ∀ concrete, input concrete → ∀ key value,
    (snapshot.lookup key).value = some value → holds key value concrete

def WritesSound (input : Concrete → Prop) (holds : Key → Value → Concrete → Prop)
    (writes : List (Key × Value)) : Prop :=
  ∀ concrete, input concrete → ∀ item ∈ writes, holds item.1 item.2 concrete

/-- A reusable semantic rule contract. The runtime payloads stay lightweight;
    the proof is attached to the rule, not copied into every published cell. -/
structure Reducer (Key Value Task Concrete : Type)
    (input : Concrete → Prop) (holds : Key → Value → Concrete → Prop) where
  query : Task → Query Key Value (List (Key × Value) × LocalStatus)
  sound : ∀ task snapshot, snapshot.Sound input holds →
    WritesSound input holds ((query task).evaluate snapshot).1.1

theorem Snapshot.publish_sound [DecidableEq Key]
    (input : Concrete → Prop) (holds : Key → Value → Concrete → Prop)
    (snapshot : Snapshot Key Value) (valid : snapshot.Sound input holds)
    (key : Key) (value : Value)
    (published : ∀ concrete, input concrete → holds key value concrete) :
    (snapshot.publish key value).Sound input holds := by
  intro concrete allowed other result found
  by_cases equal : other = key
  · subst other
    have same : value = result := by simpa [Snapshot.publish] using found
    subst result
    exact published concrete allowed
  · exact valid concrete allowed other result (by
      simpa [Snapshot.publish, equal] using found)

theorem Snapshot.publishAll_sound [DecidableEq Key]
    (input : Concrete → Prop) (holds : Key → Value → Concrete → Prop)
    (snapshot : Snapshot Key Value) (valid : snapshot.Sound input holds)
    (writes : List (Key × Value)) (published : WritesSound input holds writes) :
    (snapshot.publishAll writes).Sound input holds := by
  induction writes generalizing snapshot with
  | nil => exact valid
  | cons item rest ih =>
    have first : ∀ concrete, input concrete → holds item.1 item.2 concrete := by
      intro concrete allowed
      exact published concrete allowed item (by simp)
    have remaining : WritesSound input holds rest := by
      intro concrete allowed later member
      exact published concrete allowed later (by simp [member])
    exact ih (snapshot.publish item.1 item.2)
      (snapshot.publish_sound input holds valid item.1 item.2 first) remaining

theorem State.commit_sound [DecidableEq Key] [DecidableEq Task]
    (input : Concrete → Prop) (holds : Key → Value → Concrete → Prop)
    (state : State Key Value Task) (valid : state.snapshot.Sound input holds)
    (delta : Delta Key Value Task) (published : WritesSound input holds delta.writes) :
    (state.commit delta).state.snapshot.Sound input holds := by
  by_cases accepted : state.accepts delta = true
  · simpa [State.commit, accepted] using
      state.snapshot.publishAll_sound input holds valid delta.writes published
  · have refused : state.accepts delta = false := by simpa using accepted
    simpa [state.stale_delta_not_published delta refused] using valid

/-- Every intermediate or budget-limited result remains sound. Closure and
    termination are independent: this theorem does not require or assert that
    the scheduler managed to reach Closed. -/
theorem State.solve_sound [DecidableEq Key] [DecidableEq Task]
    (input : Concrete → Prop) (holds : Key → Value → Concrete → Prop)
    (reducer : Reducer Key Value Task Concrete input holds)
    (fuel : Nat) (state : State Key Value Task) (valid : state.snapshot.Sound input holds) :
    (state.solve reducer.query fuel).state.snapshot.Sound input holds := by
  induction fuel generalizing state with
  | zero => exact valid
  | succ fuel ih =>
    cases started : state.start? with
    | none => simpa [State.solve, started] using valid
    | some pair =>
      obtain ⟨run,active⟩ := pair
      have snapshots := state.start_snapshots run active started
      have runValid : run.snapshot.Sound input holds := by simpa [snapshots.1] using valid
      have activeValid : active.snapshot.Sound input holds := by simpa [snapshots.2] using valid
      have published : WritesSound input holds
          (run.evaluate (reducer.query run.task)).writes := by
        exact reducer.sound run.task run.snapshot runValid
      have nextValid := active.commit_sound input holds activeValid
        (run.evaluate (reducer.query run.task)) published
      simpa [State.solve, started] using ih _ nextValid

/-- A changed source needs its own seed theorem. Nothing in `restart`
    transports a proof about the previous reaching-execution universe. -/
theorem State.restart_sound
    (input : Concrete → Prop) (holds : Key → Value → Concrete → Prop)
    (state : State Key Value Task) (values : Key → Option Value)
    (valid : ∀ concrete, input concrete → ∀ key value,
      values key = some value → holds key value concrete) :
    (state.restart values).snapshot.Sound input holds := valid

end Decompiler.Analysis.Cooperation
