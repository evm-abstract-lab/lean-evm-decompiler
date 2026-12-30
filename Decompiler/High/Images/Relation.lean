import Decompiler.High.Images.Syntax

namespace Decompiler.High.Images
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

/-- Only the frame bytes can differ during the consumer's evaluation.
    In particular the active memory extent and the gas ledger agree. -/
inductive States : Bool → State → State → Prop where
  | same {s} : States false s s
  | delayed (m : ByteArray) {s} : States true (Outline.withMemory s m) s

theorem States.done {h : Bool} {s t : State} (st : States h s t) : s.isDone = t.isDone := by cases st <;> rfl

inductive Mode (d : Document) (h : Bool) : Iteration → Iteration → Prop where
  | body {u v} : Edit d h u v → Mode d h (.repeatBody u) (.repeatBody v)
  | range {n i m u v} : Edit d h u v → Mode d h (.range n i m u) (.range n i m v)

inductive Frame (d : Document) (h : Bool) : Kont → Kont → Prop where
  | bind {ns u v} : Edit d h u v → Frame d h (.bind ns u) (.bind ns v)
  | assign {n} : Frame d h (.assign n) (.assign n)
  | pop {n} : Frame d h (.pop n) (.pop n)
  | store : h = false → Frame d h .setBuffer .setBuffer
  | next {u v} : Edit d h u v → Frame d h (.next u) (.next v)
  | choose {u v a b} : Edit d h u v → Edit d h a b → Frame d h (.choose u a) (.choose v b)
  | collect {t vs es} : Trusted h t → Arguments h es →
      Frame d h (.collect t vs es) (.collect t vs es)
  | restore {x} : h = false → Frame d h (.restore x) (.restore x)
  | boundary {a b} : Mode d h a b → Frame d h (.boundary a) (.boundary b)
  | leave : Frame d h .leave .leave
  | range {n u v} : Edit d h u v → Frame d h (.range n u) (.range n v)
  | build {n u v} : Edit d h u v → Frame d h (.build n u) (.build n v)
  | freeze {n} : Frame d h (.freeze n) (.freeze n)

inductive Stack (d : Document) : Bool → List Kont → List Kont → Prop where
  | nil : Stack d false [] []
  | push {h k l a b} : Frame d h k l → Stack d h a b → Stack d h (k::a) (l::b)
  | barrier {x u v a b} (dest : Install) : Edit d false u v → Stack d false a b →
      Stack d true (.restore x :: dest.frames u a) (.restore x :: dest.frames v b)

def Site.stack {d : Document} (p : Site d) (u : Expr) (ks : List Kont) :=
  Kont.collect (.fn p.id) [] p.args :: p.dest.frames u ks

/-- Unmatched source transitions are possible only inside a known
    finite silent prefix. The rank is reset at every matched step. -/
inductive Rel (d : Document) : Nat → Machine → Machine → Prop where
  | start {s x a b u v} : Stack d false a b → Edit d false u v →
      Rel d 0 (machine s x a (.start u)) (machine s x b (.start v))
  | eval {h s t x a b u v} : States h s t → Stack d h a b → Edit d h u v →
      Rel d 0 (machine s x a (.eval u)) (machine t x b (.eval v))
  | values {h s t x a b vs} : States h s t → Stack d h a b →
      Rel d 0 (machine s x a (.values vs)) (machine t x b (.values vs))
  | args {h s t x a b tag vs es} : States h s t → Stack d h a b →
      Trusted h tag → Arguments h es →
      Rel d 0 (machine s x a (.args tag vs es)) (machine t x b (.args tag vs es))
  | transfer {h s t x a b result} : States h s t → Stack d h a b →
      Rel d 0 (machine s x a (.transfer result)) (machine t x b (.transfer result))
  | run {h s t x a b l r} : States h s t → Stack d h a b → Mode d h l r →
      Rel d 0 (machine s x a (.runLoop l)) (machine t x b (.runLoop r))
  | child {s x a b name} : Stack d false a b →
      Rel d 0 (machine s x a (.child name)) (machine s x b (.child name))
  | feed {s x a b u v data fs} (p : Site d) : Stack d false a b → Edit d false u v →
      x.lookup p.image = some (.bytes data) →
      Rel d 0 (machine (Outline.withMemory s ⟨data.toArray⟩) x (p.stack u a) (.eval (.meter fs .buffer)))
        (machine s x (p.stack v b) (.eval (.meter fs (.var p.image))))
  | update {s x a b u v data fs n e f} : Stack d false a b → Edit d false u v →
      x.lookup n = some (.bytes data) → Operand.Same n e f →
      Rel d 0 (machine (Outline.withMemory s ⟨data.toArray⟩) x (.next u::a) (.eval (.meter fs (.setBuffer e))))
        (machine s x (.next v::b) (.eval (.meter fs (.setBuffer f))))
  | commit {s t x a b u v vs} (dest : Install) : States true s t → Stack d false a b → Edit d false u v →
      Rel d 0 (machine s x (dest.frames u a) (.values vs)) (machine t x (dest.frames v b) (.values vs))
  | closed {x y} : x.done = y.done → d.step x = none → Rel d 0 x y
  | lag {x y t k} : y.done = false → d.step x = some (t,[]) → Rel d k t y → Rel d (k+1) x y

variable {h : Bool} {d : Document} {k : Nat} {x y z w : Machine} {es : List Event}
  {s t : State} {env : Locals} {a b : List Kont} {lhs rhs : Control}

def Advances (d : Document) (x y : Machine) : Prop :=
  ∀ z es, d.step x = some (z,es) → ∃ j w n, Steps (language d) (n+1) y es w ∧ Rel d j z w

theorem live (step : d.step x = some (z,es)) : x.done = false := by
  cases p : x.done
  · rfl
  rw [Document.halted p] at step
  contradiction

theorem Rel.done (r : Rel d k x y) : x.done = y.done := by
  cases r <;> try rfl
  case closed => assumption
  case lag =>
    exact (live (d := d) (by assumption)).trans (by symm; assumption)
  all_goals first | exact States.done (by assumption) | solve_by_elim [States.done]

theorem Advances.one (left : d.step x = some (z,es)) (right : d.step y = some (w,es))
    (more : Rel d k z w) : Advances d x y := by
  intro u out step
  cases Option.some.inj (left.symm.trans step)
  exact ⟨_,_,0,Steps.one right,more⟩

theorem Advances.both (ls : s.isDone = false) (rt : t.isDone = false)
    (left : transition d (machine s env a lhs) = some (z,es))
    (right : transition d (machine t env b rhs) = some (w,es))
    (more : Rel d k z w) : Advances d (machine s env a lhs) (machine t env b rhs) :=
  Advances.one ((step_live ls).trans left) ((step_live rt).trans right) more

theorem Advances.stuck (stuck : d.step x = none) : Advances d x y := by
  intro _ _ step
  rw [stuck] at step
  contradiction

theorem Advances.inactive (halt : x.done = true) : Advances d x y :=
  Advances.stuck (Document.halted halt)

private theorem lagPrefix {n : Nat} (active : y.done = false)
    (path : Steps (language d) n x [] z) (last : Rel d k z y) :
    ∃ i, Rel d i x y := by
  induction n generalizing x with
  | zero => cases path; exact ⟨_,last⟩
  | succ n ih =>
    generalize eq : ([] : List Event) = out at path
    cases path with
    | cons first rest =>
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
      obtain ⟨_,r⟩ := ih rest
      exact ⟨_,.lag active first r⟩

theorem Advances.segments (left : Segment (language d) x [] z)
    (right : Segment (language d) y [] w) (active : w.done = false) (last : Rel d k z w) :
    Advances d x y := by
  obtain ⟨_,path⟩ := left
  generalize eq : ([] : List Event) = out at path
  cases path with
  | cons one rest =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    obtain ⟨i,r⟩ := lagPrefix active rest last
    intro u events step
    cases Option.some.inj (one.symm.trans step)
    exact ⟨_,_,right.choose,right.choose_spec,r⟩

theorem Advances.before (left : d.step x = some (z,[]))
    (right : d.step y = some (w,[])) {p q}
    (lp : Silent d z p) (rp : Silent d w q) (active : q.done = false) (last : Rel d k p q) :
    Advances d x y := by
  obtain ⟨n,l⟩ := lp
  obtain ⟨m,r⟩ := rp
  exact Advances.segments ⟨n,.cons left l⟩ ⟨m,.cons right r⟩ active last

end Decompiler.High.Images
