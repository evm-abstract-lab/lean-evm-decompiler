import Decompiler.High.Track.TailAssign.Plan

/-!
The assignment moves through a chain of pending lexical scopes. Store
only their names and pop counts. Assignments in the preceding statements
may change the values, and a call may temporarily replace all locals.
-/
namespace Decompiler.High.Track.TailAssign
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured

abbrev names (x : Locals) := x.map Prod.fst

structure Pending where
  job : Action
  keys : List Nat
  pops : List Nat
  clear : job.clear keys
  count : pops.sum = keys.length

namespace Pending
variable (p : Pending)

def root (job : Action) : Pending :=
  ⟨job,[],[],by cases job <;> simp [Action.clear],rfl⟩

def extend (ids : List Nat) (free : p.job.clear ids) : Pending :=
  ⟨p.job,ids ++ p.keys,ids.length :: p.pops,by
    have old := p.clear
    cases eq : p.job <;> rw [eq] at free old <;> simp [Action.clear] at free old ⊢ <;> grind,
    by simp [p.count]⟩

def saved := Kont.bind p.job.temps p.job.emit
def left (a : List Kont) := p.pops.map Kont.pop ++ p.saved::a
def right (b : List Kont) := p.pops.map Kont.pop ++ b

end Pending

inductive Mode : Iteration → Iteration → Prop where
  | body {u v} : Change u v → Mode (.repeatBody u) (.repeatBody v)
  | range {n i m e} : Mode (.range n i m e) (.range n i m e)

inductive Frame : Kont → Kont → Prop where
  | bind {ns u v} : Change u v → Frame (.bind ns u) (.bind ns v)
  | ignore {ns} {fs : List Fee} : fs.all fixed →
      Frame (.bind ns (billedUnit fs)) (.next (billedUnit fs))
  | assign {n} : Frame (.assign n) (.assign n)
  | setBuffer : Frame .setBuffer .setBuffer
  | next {u v} : Change u v → Frame (.next u) (.next v)
  | choose {e f u v} : Change e f → Change u v → Frame (.choose e u) (.choose f v)
  | collect {t vs es} : Frame (.collect t vs es) (.collect t vs es)
  | boundary {l r} : Mode l r → Frame (.boundary l) (.boundary r)
  | leave : Frame .leave .leave
  | range {n e} : Frame (.range n e) (.range n e)
  | build {n e} : Frame (.build n e) (.build n e)

/-- Before a pending assignment, the stack carries a proof about the
    result position of the remaining source and target. A preceding call
    or effect may still produce an arbitrary list of results. -/
inductive Frames : List Nat → List Kont → List Kont → Prop where
  | empty : Frames [] [] []
  | push {ks a b k l} : Frames ks a b → Frame k l → Frames ks (k::a) (l::b)
  | block {ks a b} (ids : List Nat) : Frames ks a b →
      Frames (ids ++ ks) (.pop ids.length::a) (.pop ids.length::b)
  | restore {env a b ks} : Frames (names env) a b →
      Frames ks (.restore env::a) (.restore env::b)
  | freeze {ks a b n} : Frames ks a b → Frames (n::ks) (.freeze n::a) (.freeze n::b)
  | pendingNext {ks a b u v} (p : Pending) : Frames ks a b → Finish p.job u v →
      Frames (p.keys ++ ks) (.next u::p.left a) (.next v::p.right b)
  | pendingBind {ks a b u v ns} (p : Pending) : Frames ks a b →
      p.job.clear (List.filterMap id ns) → Finish p.job u v →
      Frames (p.keys ++ ks) (.bind ns u::p.left a) (.bind ns v::p.right b)
  | pendingChoose {ks a b u v e f} (p : Pending) : Frames ks a b →
      Finish p.job u v → Finish p.job e f →
      Frames (p.keys ++ ks) (.choose u e::p.left a) (.choose v f::p.right b)
  | pendingLeave {ks a b} (p : Pending) : Frames ks a b →
      Frames (p.keys ++ ks) (.leave::p.left a) (.leave::p.right b)

inductive Related (d : Document) : Nat → Machine → Machine → Prop where
  | start {s u v} : Change u v →
      Related d 0 (machine s [] [] (.start u)) (machine s [] [] (.start v))
  | eval {s x a b u v} : Frames (names x) a b → Change u v →
      Related d 1 (machine s x a (.eval u)) (machine s x b (.eval v))
  | prepaid {s x a b w ns e u v fs gs} (job : Action) :
      Frames (names x) a b → job.clear (List.filterMap id ns) → Finish job u v →
      Related d 3
        (machine s x (.bind job.temps job.emit::a) (.eval (.meter fs (.bind w ns (.meter gs e) u))))
        (machine s x (.bind ns v::b) (.eval (.meter (fs ++ gs) e)))
  | trailing {s x a b} (extra : Locals) {fs : List Fee} :
      Frames (names x) a b → fs.all fixed →
      Related d 0 (machine s (extra++x) (.pop extra.length::a) (.eval (billedUnit fs)))
        (machine s x b (.eval (billedUnit fs)))
  | tail {s x ks a b u v} (p : Pending) : Frames ks a b →
      names x = p.keys ++ ks → Finish p.job u v →
      Related d 0 (machine s x (p.left a) (.eval u)) (machine s x (p.right b) (.eval v))
  | values {s x a b vs} : Frames (names x) a b →
      Related d 0 (machine s x a (.values vs)) (machine s x b (.values vs))
  | transfer {s x a b r} : Frames (names x) a b →
      Related d 0 (machine s x a (.transfer r)) (machine s x b (.transfer r))
  | args {s x a b t vs es} : Frames (names x) a b →
      Related d 0 (machine s x a (.args t vs es)) (machine s x b (.args t vs es))
  | run {s x a b l r} : Frames (names x) a b → Mode l r →
      Related d 0 (machine s x a (.runLoop l)) (machine s x b (.runLoop r))
  | child {s x a b op} : Frames (names x) a b →
      Related d 0 (machine s x a (.child op)) (machine s x b (.child op))
  | closed {l r} : l.done = r.done → d.step l = none → Related d 0 l r
  | silent {l r t n k} : r.done = false → Steps (language d) (n+1) l [] t →
      Related d k t r → Related d (k+n+1) l r

variable {d : Document} {l r t t' : Machine} {k j n : Nat} {es : List Event}

def Next (d : Document) (k : Nat) (r t : Machine) (es : List Event) : Prop :=
  ∃ j u n, Steps (language d) n r es u ∧ Related d j t u ∧ (n = 0 → j < k)

def Moves (d : Document) (k : Nat) (l r : Machine) : Prop :=
  ∀ ⦃t es⦄, d.step l = some (t,es) → Next d k r t es

theorem Next.one (step : d.step r = some (t',es)) (more : Related d j t t') :
    Next d k r t es := ⟨_,_,1,Steps.one step,more,by omega⟩

theorem Moves.stuck (bad : d.step l = none) : Moves d k l r := by
  intro _ _ step
  rw [bad] at step
  contradiction

theorem Moves.halt (done : l.done = true) : Moves d k l r := Moves.stuck (Document.halted done)

theorem Moves.pair {s x a b u v} (live : State.isDone s = false)
    (first : transition d (machine s x a u) = some (t,es))
    (other : transition d (machine s x b v) = some (t',es)) (next : Related d j t t') :
    Moves d k (machine s x a u) (machine s x b v) := by
  intro y events step
  rw [step_live live,first] at step
  cases step
  exact .one ((step_live live).trans other) next

private theorem silentRest (path : Steps (language d) (n+1) l [] t)
    (step : d.step l = some (t',es)) : es = [] ∧ Steps (language d) n t' [] t := by
  suffices aux : ∀ {events}, Steps (language d) (n+1) l events t →
      ∃ rest, events = es ++ rest ∧ Steps (language d) n t' rest t by
    obtain ⟨rest,eq,left⟩ := aux path
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨rfl,left⟩
  intro _ run
  cases run with
  | cons first later =>
    cases Option.some.inj (step.symm.trans first)
    exact ⟨_,rfl,later⟩

theorem Moves.silent (live : r.done = false) (path : Steps (language d) (n+1) l [] t)
    (last : Related d k t r) : Moves d (k+n+1) l r := by
  intro z ev step
  obtain ⟨rfl,rest⟩ := silentRest path step
  cases n with
  | zero =>
    cases rest
    exact ⟨_,_,0,.nil _,last,by omega⟩
  | succ n => exact ⟨_,_,0,.nil _,.silent live rest last,by omega⟩

/-- Match two nonempty silent segments and count down the outstanding
    source steps. A repeated loop visit must advance both machines. -/
theorem Moves.segments (left : Segment (language d) l [] t)
    (right : Segment (language d) r [] t') (live : t'.done = false)
    (last : Related d j t t') : Moves d k l r := by
  obtain ⟨n,source⟩ := left
  obtain ⟨m,target⟩ := right
  intro z ev step
  obtain ⟨rfl,rest⟩ := silentRest source step
  cases n with
  | zero =>
    cases rest
    exact ⟨_,_,_,target,last,by omega⟩
  | succ n => exact ⟨_,_,_,target,.silent live rest last,by omega⟩

end Decompiler.High.Track.TailAssign
