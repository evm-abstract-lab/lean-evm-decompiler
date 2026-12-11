import Std

/-!
A small, Lean-native cooperation protocol for a fixed analysis input.

Facts are heterogeneous only through the client's `Value` type. The kernel
does not know EVM words, memory, or a registry of abstract domains. A query
reads one immutable snapshot and records both successful and missing reads.
Only a current running ticket may install its delta. Every installed write
gets a fresh version and wakes its actual readers, including the writer when
it read its own output. External input growth starts a fresh generation with
`State.restart`; old narrowed facts are not carried into that generation.

Within one generation publications must preserve the guarantees already
accepted for that fixed input. This is a semantic obligation of reducers,
separate from the scheduling theorems below. A delta contains actual changes:
the domain compares its own canonical values and omits unchanged writes. This
keeps the protocol independent of equality on large domain payloads.

The implementation is sequential but tickets and read versions also reject a
delta retained across another update. Snapshots are persistent lookup functions;
the intended first client has a small, explicitly budgeted set of domain keys.
All tickets belong to one state lineage. Do not recycle a state lineage for a
different source: call `restart` with the new authoritative inputs instead.
-/

namespace Decompiler.Analysis.Cooperation

variable {Key Value Task α : Type}

structure Cell (Value : Type) where
  version : Nat := 0
  value : Option Value := none

structure Snapshot (Key : Type) (Value : Type) where
  generation : Nat := 0
  nextVersion : Nat := 1
  lookup : Key → Cell Value

structure Dependency (Key : Type) where
  key : Key
  version : Nat
  available : Bool
  required : Bool
  deriving Repr, DecidableEq

namespace Snapshot

def initial (generation : Nat) (values : Key → Option Value) : Snapshot Key Value :=
  {generation, lookup := fun key => ⟨0, values key⟩}

def agrees (s : Snapshot Key Value) (dependency : Dependency Key) : Bool :=
  decide ((s.lookup dependency.key).version = dependency.version) &&
    ((s.lookup dependency.key).value.isSome == dependency.available)

/-- A historical receipt can be inspected as history, but this current-value
    query never consumes it after its input generation or fact version changed. -/
def currentValue (s : Snapshot Key Value) (generation : Nat)
    (dependency : Dependency Key) : Option Value :=
  if generation = s.generation ∧ s.agrees dependency = true then
    (s.lookup dependency.key).value
  else none

def publish [DecidableEq Key] (s : Snapshot Key Value) (key : Key) (value : Value) :
    Snapshot Key Value :=
  {s with
    nextVersion := s.nextVersion + 1
    lookup := fun other => if other = key then ⟨s.nextVersion, some value⟩ else s.lookup other}

def publishAll [DecidableEq Key] (s : Snapshot Key Value) :
    List (Key × Value) → Snapshot Key Value
  | [] => s
  | (key,value) :: rest => (s.publish key value).publishAll rest

end Snapshot

/-- Required reads and optional discovery share the same wake dependency.
    Only an unresolved required read prevents closure. -/
abbrev Query (Key : Type) (Value : Type) (α : Type) :=
  ReaderT (Snapshot Key Value) (StateM (List (Dependency Key))) α

namespace Query

def observe (key : Key) (required : Bool) : Query Key Value (Option Value) := do
  let snapshot ← read
  let cell := snapshot.lookup key
  modify fun dependencies =>
    {key, version := cell.version, available := cell.value.isSome, required} :: dependencies
  return cell.value

def require (key : Key) : Query Key Value (Option Value) := observe key true

def discover (key : Key) : Query Key Value (Option Value) := observe key false

def evaluate (query : Query Key Value α) (snapshot : Snapshot Key Value) :
    α × List (Dependency Key) :=
  (query snapshot).run []

end Query

inductive LocalStatus where
  | stable
  /-- A sound coarse result was accepted; this is not an unresolved required read. -/
  | limited
  deriving Repr, DecidableEq

inductive Phase where
  | ready
  | running (ticket : Nat)
  | done (status : LocalStatus)
  deriving Repr, DecidableEq

structure Job (Key : Type) (Task : Type) where
  task : Task
  generation : Nat
  phase : Phase := .ready
  dependencies : List (Dependency Key) := []

structure State (Key : Type) (Value : Type) (Task : Type) where
  snapshot : Snapshot Key Value
  jobs : List (Job Key Task)
  nextTicket : Nat := 0

structure Run (Key : Type) (Value : Type) (Task : Type) where
  task : Task
  ticket : Nat
  snapshot : Snapshot Key Value

structure Delta (Key : Type) (Value : Type) (Task : Type) where
  task : Task
  ticket : Nat
  generation : Nat
  dependencies : List (Dependency Key)
  writes : List (Key × Value)
  status : LocalStatus

namespace Run

/-- All reads performed by this rule are tied to this run's frozen snapshot. -/
def evaluate (run : Run Key Value Task)
    (query : Query Key Value (List (Key × Value) × LocalStatus)) : Delta Key Value Task :=
  let ((writes,status),dependencies) := query.evaluate run.snapshot
  {task := run.task, ticket := run.ticket, generation := run.snapshot.generation,
    dependencies, writes, status}

end Run

namespace Job

def isReady (job : Job Key Task) : Bool := match job.phase with
  | .ready => true
  | _ => false

def isRunning (job : Job Key Task) : Bool := match job.phase with
  | .running _ => true
  | _ => false

def isDone (job : Job Key Task) : Bool := match job.phase with
  | .done _ => true
  | _ => false

def isLimited (job : Job Key Task) : Bool := match job.phase with
  | .done .limited => true
  | _ => false

def affected [DecidableEq Key] (changed : List Key) (job : Job Key Task) : Bool :=
  job.dependencies.any fun dependency => decide (dependency.key ∈ changed)

def wake [DecidableEq Key] (changed : List Key) (job : Job Key Task) : Job Key Task :=
  if job.affected changed then {job with phase := .ready} else job

def current (snapshot : Snapshot Key Value) (job : Job Key Task) : Bool :=
  decide (job.generation = snapshot.generation) &&
    job.dependencies.all snapshot.agrees

def answered (job : Job Key Task) : Bool :=
  job.dependencies.all fun dependency => !dependency.required || dependency.available

def closed (snapshot : Snapshot Key Value) (job : Job Key Task) : Bool :=
  job.isDone && job.current snapshot && job.answered

end Job

inductive Closure where
  | closed
  | open
  deriving Repr, DecidableEq

structure Report where
  closure : Closure
  limited : Bool
  ready : Nat
  running : Nat
  missing : Nat
  stale : Nat
  deriving Repr, DecidableEq

structure CommitResult (Key : Type) (Value : Type) (Task : Type) where
  state : State Key Value Task
  accepted : Bool
  changed : List Key := []

structure SolveResult (Key : Type) (Value : Type) (Task : Type) where
  state : State Key Value Task
  steps : Nat
  /-- True only when a runnable task remains after the step allowance ended.
      Blocked required reads are separately visible in `state.report`. -/
  exhausted : Bool

namespace State

def initial (tasks : List Task) (values : Key → Option Value) : State Key Value Task :=
  {snapshot := .initial 0 values,
    jobs := tasks.map fun task => {task, generation := 0}}

/-- A new authoritative input gets a fresh generation. No old refinement,
    completion marker, read dependency, or running ticket survives. -/
def restart (state : State Key Value Task) (values : Key → Option Value) :
    State Key Value Task :=
  let generation := state.snapshot.generation + 1
  {snapshot := .initial generation values,
    jobs := state.jobs.map fun job => {task := job.task, generation},
    nextTicket := state.nextTicket}

def start? [DecidableEq Task] (state : State Key Value Task) :
    Option (Run Key Value Task × State Key Value Task) := do
  let job ← state.jobs.find? Job.isReady
  let run : Run Key Value Task :=
    {task := job.task
     ticket := state.nextTicket
     snapshot := state.snapshot}
  -- Rotate the selected task behind the other jobs. A task that repeatedly
  -- wakes itself does not monopolize the beginning of the ready list.
  let others := state.jobs.filter fun other => decide (other.task ≠ job.task)
  let active := {job with phase := .running run.ticket}
  return (run, {state with jobs := others ++ [active], nextTicket := state.nextTicket + 1})

def active [DecidableEq Task] (state : State Key Value Task)
    (delta : Delta Key Value Task) : Bool :=
  state.jobs.any fun job => decide (job.task = delta.task) &&
    decide (job.phase = .running delta.ticket)

def accepts [DecidableEq Task] (state : State Key Value Task)
    (delta : Delta Key Value Task) : Bool :=
  decide (delta.generation = state.snapshot.generation) && state.active delta &&
    delta.dependencies.all state.snapshot.agrees

def completed [DecidableEq Task] (state : State Key Value Task)
    (delta : Delta Key Value Task) : List (Job Key Task) :=
  state.jobs.map fun job => if job.task = delta.task then
    {job with
      generation := delta.generation
      phase := .done delta.status
      dependencies := delta.dependencies}
    else job

/-- Rejection never publishes facts. Only this very running ticket may be
    requeued; an older attempt cannot interrupt a newer attempt of that task. -/
def retry [DecidableEq Task] (state : State Key Value Task)
    (delta : Delta Key Value Task) : State Key Value Task :=
  if delta.generation = state.snapshot.generation then
    {state with jobs := state.jobs.map fun job =>
      if job.task = delta.task ∧ job.phase = .running delta.ticket then
        {job with phase := .ready}
      else job}
  else state

def commit [DecidableEq Key] [DecidableEq Task] (state : State Key Value Task)
    (delta : Delta Key Value Task) : CommitResult Key Value Task :=
  if state.accepts delta then
    let changed := delta.writes.map Prod.fst
    {state := {state with
        snapshot := state.snapshot.publishAll delta.writes,
        jobs := (state.completed delta).map (Job.wake changed)},
      accepted := true, changed}
  else {state := state.retry delta, accepted := false}

def report (state : State Key Value Task) : Report :=
  {closure := if state.jobs.all (Job.closed state.snapshot) then .closed else .open,
    limited := state.jobs.any Job.isLimited,
    ready := (state.jobs.filter Job.isReady).length,
    running := (state.jobs.filter Job.isRunning).length,
    missing := (state.jobs.filter fun job => !job.answered).length,
    stale := (state.jobs.filter fun job => !job.current state.snapshot).length}

/-- One bounded scheduler, with no per-task reset of its step allowance.
    A missing required provider can leave an empty ready list and an Open
    report. Exhaustion never changes that report into Closed. -/
def solve [DecidableEq Key] [DecidableEq Task]
    (rule : Task → Query Key Value (List (Key × Value) × LocalStatus)) :
    Nat → State Key Value Task → SolveResult Key Value Task
  | 0, state => {state, steps := 0, exhausted := state.jobs.any Job.isReady}
  | fuel+1, state =>
    match state.start? with
    | none => {state, steps := 0, exhausted := false}
    | some (run, active) =>
      let next := (active.commit (run.evaluate (rule run.task))).state
      let result := solve rule fuel next
      {result with steps := result.steps+1}

end State

/-! The following are properties of the actual executable protocol, not of a
separate ideal scheduler. They make no claim that arbitrary client facts are
semantically sound. Reducer-specific semantic theorems are added separately. -/

theorem Snapshot.currentValue_old_generation (s : Snapshot Key Value)
    (generation : Nat) (dependency : Dependency Key)
    (different : generation ≠ s.generation) :
    s.currentValue generation dependency = none := by
  simp [Snapshot.currentValue, different]

theorem Snapshot.currentValue_stale (s : Snapshot Key Value)
    (generation : Nat) (dependency : Dependency Key)
    (different : s.agrees dependency = false) :
    s.currentValue generation dependency = none := by
  simp [Snapshot.currentValue, different]

theorem Snapshot.publish_generation [DecidableEq Key]
    (s : Snapshot Key Value) (key : Key) (value : Value) :
    (s.publish key value).generation = s.generation := rfl

theorem Snapshot.publish_here [DecidableEq Key]
    (s : Snapshot Key Value) (key : Key) (value : Value) :
    ((s.publish key value).lookup key).value = some value := by
  simp [Snapshot.publish]

theorem Snapshot.publish_other [DecidableEq Key]
    (s : Snapshot Key Value) (key other : Key) (value : Value) (different : other ≠ key) :
    (s.publish key value).lookup other = s.lookup other := by
  simp [Snapshot.publish, different]

theorem Snapshot.publishAll_generation [DecidableEq Key]
    (s : Snapshot Key Value) (writes : List (Key × Value)) :
    (s.publishAll writes).generation = s.generation := by
  induction writes generalizing s with
  | nil => rfl
  | cons item rest ih => exact ih (s.publish item.1 item.2)

theorem Query.observe_records (snapshot : Snapshot Key Value) (key : Key) (required : Bool) :
    (Query.observe key required).evaluate snapshot =
      ((snapshot.lookup key).value,
        [{key, version := (snapshot.lookup key).version,
          available := (snapshot.lookup key).value.isSome, required}]) := rfl

theorem Job.wake_affected [DecidableEq Key] (changed : List Key) (job : Job Key Task)
    (affected : ∃ dependency ∈ job.dependencies, dependency.key ∈ changed) :
    (job.wake changed).phase = .ready := by
  have h : job.affected changed = true := by
    simpa [Job.affected, List.any_eq_true] using affected
  simp [Job.wake, h]

theorem Job.wake_unaffected [DecidableEq Key] (changed : List Key) (job : Job Key Task)
    (unaffected : ∀ dependency ∈ job.dependencies, dependency.key ∉ changed) :
    job.wake changed = job := by
  have h : job.affected changed = false := by
    simpa only [Job.affected, List.any_eq_false, decide_eq_true_eq] using unaffected
  simp [Job.wake, h]

theorem State.retry_snapshot [DecidableEq Task] (state : State Key Value Task)
    (delta : Delta Key Value Task) :
    (state.retry delta).snapshot = state.snapshot := by
  unfold State.retry
  split <;> rfl

theorem State.commit_accepts [DecidableEq Key] [DecidableEq Task]
    (state : State Key Value Task) (delta : Delta Key Value Task) :
    (state.commit delta).accepted = state.accepts delta := by
  simp only [State.commit]
  split <;> simp_all

theorem State.stale_delta_not_published [DecidableEq Key] [DecidableEq Task]
    (state : State Key Value Task) (delta : Delta Key Value Task)
    (stale : state.accepts delta = false) :
    (state.commit delta).state.snapshot = state.snapshot := by
  simp [State.commit, stale, State.retry_snapshot]

theorem State.old_generation_rejected [DecidableEq Task]
    (state : State Key Value Task) (delta : Delta Key Value Task)
    (different : delta.generation ≠ state.snapshot.generation) :
    state.accepts delta = false := by
  simp [State.accepts, different]

theorem State.stale_read_rejected [DecidableEq Task]
    (state : State Key Value Task) (delta : Delta Key Value Task)
    (dependency : Dependency Key) (member : dependency ∈ delta.dependencies)
    (stale : state.snapshot.agrees dependency = false) :
    state.accepts delta = false := by
  have h : delta.dependencies.all state.snapshot.agrees = false := by
    simp only [List.all_eq_false]
    exact ⟨dependency,member,by simp [stale]⟩
  simp [State.accepts, h]

theorem State.commit_wakes_reader [DecidableEq Key] [DecidableEq Task]
    (state : State Key Value Task) (delta : Delta Key Value Task)
    (accepted : state.accepts delta = true)
    (job : Job Key Task) (member : job ∈ state.completed delta)
    (affected : ∃ dependency ∈ job.dependencies,
      dependency.key ∈ delta.writes.map Prod.fst) :
    ∃ current ∈ (state.commit delta).state.jobs,
      current.task = job.task ∧ current.phase = .ready := by
  refine ⟨job.wake (delta.writes.map Prod.fst), ?_, ?_, Job.wake_affected _ _ affected⟩
  · simp only [State.commit, accepted, ↓reduceIte]
    exact List.mem_map.mpr ⟨job,member,rfl⟩
  · simp only [Job.wake]
    split <;> rfl

theorem State.closed_job [DecidableEq Key]
    (state : State Key Value Task) (closed : state.report.closure = .closed)
    (job : Job Key Task) (member : job ∈ state.jobs) :
    job.isDone = true ∧ job.current state.snapshot = true ∧ job.answered = true := by
  have h : state.jobs.all (Job.closed state.snapshot) = true := by
    cases h : state.jobs.all (Job.closed state.snapshot) with
    | false => simp [State.report, h] at closed
    | true => rfl
  have hc := List.all_eq_true.mp h job member
  simpa [Job.closed, Bool.and_eq_true, and_assoc] using hc

theorem State.closed_current_dependency [DecidableEq Key]
    (state : State Key Value Task) (closed : state.report.closure = .closed)
    (job : Job Key Task) (member : job ∈ state.jobs)
    (dependency : Dependency Key) (read : dependency ∈ job.dependencies) :
    job.generation = state.snapshot.generation ∧
      (state.snapshot.lookup dependency.key).version = dependency.version ∧
      (state.snapshot.lookup dependency.key).value.isSome = dependency.available := by
  have current := (state.closed_job closed job member).2.1
  have h : job.generation = state.snapshot.generation ∧
      job.dependencies.all state.snapshot.agrees = true := by
    simpa [Job.current] using current
  have agree := List.all_eq_true.mp h.2 dependency read
  exact ⟨h.1,by simpa [Snapshot.agrees] using agree⟩

theorem State.closed_required_available [DecidableEq Key]
    (state : State Key Value Task) (closed : state.report.closure = .closed)
    (job : Job Key Task) (member : job ∈ state.jobs)
    (dependency : Dependency Key) (read : dependency ∈ job.dependencies)
    (required : dependency.required = true) :
    (state.snapshot.lookup dependency.key).value.isSome = true := by
  have answered := (state.closed_job closed job member).2.2
  have available := List.all_eq_true.mp answered dependency read
  have actual := (state.closed_current_dependency closed job member dependency read).2.2
  simpa [required] using actual.trans (by simpa [required] using available)

theorem State.restart_rejects_previous [DecidableEq Task]
    (state : State Key Value Task) (values : Key → Option Value)
    (delta : Delta Key Value Task)
    (previous : delta.generation = state.snapshot.generation) :
    (state.restart values).accepts delta = false := by
  apply State.old_generation_rejected
  simp [State.restart, Snapshot.initial, previous]

theorem State.restart_hides_previous (state : State Key Value Task)
    (values : Key → Option Value) (dependency : Dependency Key) :
    (state.restart values).snapshot.currentValue state.snapshot.generation dependency = none := by
  apply Snapshot.currentValue_old_generation
  simp [State.restart, Snapshot.initial]

theorem State.start_snapshots [DecidableEq Task] (state : State Key Value Task)
    (run : Run Key Value Task) (active : State Key Value Task)
    (started : state.start? = some (run,active)) :
    run.snapshot = state.snapshot ∧ active.snapshot = state.snapshot := by
  cases found : state.jobs.find? Job.isReady with
  | none => simp [State.start?, found] at started
  | some job =>
    simp [State.start?, found] at started
    rcases started with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem State.solve_steps_le [DecidableEq Key] [DecidableEq Task]
    (rule : Task → Query Key Value (List (Key × Value) × LocalStatus))
    (fuel : Nat) (state : State Key Value Task) :
    (state.solve rule fuel).steps ≤ fuel := by
  induction fuel generalizing state with
  | zero => simp [State.solve]
  | succ fuel ih =>
    cases started : state.start? with
    | none => simp [State.solve, started]
    | some pair =>
      simpa [State.solve, started] using Nat.add_le_add_right
        (ih ((pair.2.commit (pair.1.evaluate (rule pair.1.task))).state)) 1

/-- Version freshness is an invariant of initial/restarted snapshots and every
    publication, rather than an assumption that caller-supplied Nat labels
    happen to differ. -/
def Snapshot.Fresh (snapshot : Snapshot Key Value) : Prop :=
  ∀ key, (snapshot.lookup key).version < snapshot.nextVersion

theorem Snapshot.initial_fresh (generation : Nat) (values : Key → Option Value) :
    (Snapshot.initial generation values).Fresh := by
  intro key
  simp [Snapshot.initial]

theorem Snapshot.publish_fresh [DecidableEq Key]
    (snapshot : Snapshot Key Value) (fresh : snapshot.Fresh) (key : Key) (value : Value) :
    (snapshot.publish key value).Fresh := by
  intro other
  by_cases equal : other = key
  · simp [Snapshot.publish, equal]
  · simpa [Snapshot.publish, equal] using Nat.lt_trans (fresh other)
      (Nat.lt_succ_self snapshot.nextVersion)

theorem Snapshot.publishAll_fresh [DecidableEq Key]
    (snapshot : Snapshot Key Value) (fresh : snapshot.Fresh) (writes : List (Key × Value)) :
    (snapshot.publishAll writes).Fresh := by
  induction writes generalizing snapshot with
  | nil => exact fresh
  | cons item rest ih => exact ih _ (snapshot.publish_fresh fresh item.1 item.2)

theorem Snapshot.publish_invalidates_read [DecidableEq Key]
    (snapshot : Snapshot Key Value) (fresh : snapshot.Fresh)
    (dependency : Dependency Key) (current : snapshot.agrees dependency = true)
    (value : Value) :
    (snapshot.publish dependency.key value).agrees dependency = false := by
  have version : (snapshot.lookup dependency.key).version = dependency.version := by
    simpa [Snapshot.agrees] using (show
      (snapshot.lookup dependency.key).version = dependency.version ∧
        (snapshot.lookup dependency.key).value.isSome = dependency.available by
      simpa [Snapshot.agrees] using current).1
  have different : snapshot.nextVersion ≠ dependency.version := by
    have := fresh dependency.key
    omega
  simp [Snapshot.publish, Snapshot.agrees, different]

theorem State.commit_fresh [DecidableEq Key] [DecidableEq Task]
    (state : State Key Value Task) (fresh : state.snapshot.Fresh)
    (delta : Delta Key Value Task) :
    (state.commit delta).state.snapshot.Fresh := by
  by_cases accepted : state.accepts delta = true
  · simpa [State.commit, accepted] using state.snapshot.publishAll_fresh fresh delta.writes
  · have refused : state.accepts delta = false := by simpa using accepted
    simpa [state.stale_delta_not_published delta refused] using fresh

end Decompiler.Analysis.Cooperation
