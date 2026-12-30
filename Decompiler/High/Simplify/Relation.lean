import Decompiler.High.Simplify.CounterStep
import Decompiler.High.Track.Registers

/-!
The correspondence includes both the point before entering the next
statement and the point just inside its first operand. This distinction
lets a moved price precede a binding or a sequence without introducing
an extra block. A finite silent prefix accounts for evaluating the old
pure term and installing its value in the old lexical environment.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured

/-- A normal omission may join the next price list and resume with
    a lexical substitution. A terminal join finishes inside the binding
    with no outstanding substitution. Both preserve each individual charge. -/
inductive AfterFees (q : Scope) (n : Nat) (e u : Expr) (b : List Kont) :
    List Kont → List Fee → Expr → Prop where
  | move {e' v more inner} : q.limit ≤ n → simple n e = true → simple n e' = true →
      Code q e e' → Code (q.define n e') u v →
      ((more = [] ∧ feeOperand v = inner) ∨ feeOperand v = .meter more inner) →
      AfterFees q n e u b (feeStack v b) more inner
  | inlineLocal {v more inner} : LocalEvaluation q n e u v →
      ((more = [] ∧ v = inner) ∨ v = .meter more inner) →
      AfterFees q n e u b b more inner

inductive Related (d d' : Document) : Nat → Machine → Machine → Prop where
  | start {q s x y a b u v} : Stacks d'.functions q x y a b → Code q u v →
      Related d d' 0 (machine s x a (.start u)) (machine s y b (.start v))
  | eval {q s x y a b u v} : Stacks d'.functions q x y a b → Code q u v →
      Related d d' 1 (machine s x a (.eval u)) (machine s y b (.eval v))
  /-- Until the selected value is delivered, both machines keep
      the same locals above the pending result binder. -/
  | finish {s x y a b u v} (p : Pending) (front : Locals) :
      Stacks d'.functions p.outer.scope x y a b → front.length = p.pops.sum → Finish p.outer.scope p.kind u v →
      (∀ items, u = .tuple items → readTerms (image s true) (front++x) items ≠ none) →
      Related d d' 1 (machine s (front++x) (p.left a) (.eval u))
        (machine s (front++y) (p.right b) (.eval v))
  | landing {s x y a b c t} (p : Pending) (front : Locals) :
      Stacks d'.functions p.outer.scope x y a b → front.length = p.pops.sum → Landing p.kind c t →
      Related d d' 0 (machine s (front++x) (p.left a) c) (machine s (front++y) (p.right b) t)
  | discard {q s x y a b e e' u v} : Stacks d'.functions q x y a b → Discard q e e' → Code q u v →
      Related d d' 1 (machine s x (.next u::a) (.eval e)) (machine s y (.next v::b) (.eval e'))
  | inside {q s x y a b u v} : Stacks d'.functions q x y a b → Code q u v → meterInOperand v = true → 0 < q.limit →
      Related d d' 2 (machine s x a (.eval u)) (machine s y (feeStack v b) (.eval (feeOperand v)))
  | values {q s x y a b vs} : Stacks d'.functions q x y a b →
      Related d d' a.length (machine s x a (.values vs)) (machine s y b (.values vs))
  | transfer {q s x y a b vs} : Stacks d'.functions q x y a b →
      Related d d' a.length (machine s x a (.transfer vs)) (machine s y b (.transfer vs))
  | counter {p : Counter} {n s x y a b u v} (w : Scalar) :
      Stacks d'.functions {} x y a b → p.Checked → Code p.scope p.body p.body →
      Code (Scope.hide n) u v →
      Related d d' 0
        (machine s ((p.index,w)::x) (.pop 1::.bind [some n] u::a) (.runLoop (.repeatBody p.original)))
        (machine s ((p.index,w)::y) (.pop 1::.next v::b) (.runLoop (.repeatBody p.iterationBody)))
  | run {q s x y a b u v} : Stacks d'.functions q x y a b → Code q u v →
      Related d d' 0 (machine s x a (.runLoop (.repeatBody u))) (machine s y b (.runLoop (.repeatBody v)))
  | repeats {q next x y a b u v} {l r : Machine} : Stacks d'.functions q x y a b → Code next u v →
      l.done = false → r.done = false → Repeats (LoopExit q next x y a b u v) l r → Related d d' 0 l r
  | together {q next x y a b u v} {l r : Machine} : Stacks d'.functions q x y a b → Code next u v →
      l.done = false → r.done = false → Together (LoopExit q next x y a b u v) l r → Related d d' 0 l r
  | args {q s x y a b t vs us us'} : Stacks d'.functions q x y a b → Direct t → Codes q us us' →
      Related d d' 0 (machine s x a (.args t vs us)) (machine s y b (.args t vs us'))
  | child {q s x y a b name} : Stacks d'.functions q x y a b →
      Related d d' 0 (machine s x a (.child name)) (machine s y b (.child name))
  | charging {q : Scope} {s x y a b n f fs g gs u e more inner ks} :
      Stacks d'.functions q x y a b → Bill q (f::fs) (g::gs) →
      AfterFees q n e u b ks more inner →
      Related d d' 0 (machine s x (.bind [some n] u::a) (.eval (.meter (f::fs) e)))
        (machine s y ks (.eval (.meter (g::(gs++more)) inner)))
  | silent {k m n x y x' y'} : y.done = false →
      Steps (language d) (n+1) x [] x' → Steps (language d') m y [] y' →
      Related d d' k x' y' → Related d d' (k+n+1) x y
  | exit {x y a b events} : x.done = false → y.done = false → d.step x = some (a,events) →
      d'.step y = some (b,events) → a.done = true → b.done = true → Related d d' 0 x y
  | closed {x y} : x.done = y.done → d.step x = none → Related d d' 0 x y
  /-- A lockstep change to the target preserves the silent rank. -/
  | followed {k x y z} {R : Machine → Machine → Prop} :
      Related d d' k x y → Track.Run.Lockstep d' R → R y z → Related d d' k x z

variable {d d' : Document} {k : Nat} {x y z : Machine} {es : List Event}

open private Decompiler.High.Track.Registers.Related Decompiler.High.Track.Registers.Related.here
  Decompiler.High.Track.Registers.Related.done Decompiler.High.Track.Registers.Related.move
  from Decompiler.High.Track.Registers in
/-- Replace the target's scratch PC and stack at top level. The register
    simulation carries the saved caller's PC difference through child calls. -/
theorem Related.changeScratch {s env ks c} (r : Related d d' k x (machine s env ks c))
    (pc : UInt256) (vs : List UInt256) (top : s.callStack = []) :
    Related d d' k x (machine (Flow.raw s pc vs) env ks c) :=
  r.followed (R := Decompiler.High.Track.Registers.Related)
    (fun _ _ h => ⟨h.done,fun _ _ => h.move d'⟩)
    (Decompiler.High.Track.Registers.Related.here pc vs top)

def Follows (d d' : Document) (k : Nat) (y z : Machine) (es : List Event) : Prop :=
  ∃ j w n, Steps (language d') n y es w ∧ Related d d' j z w ∧ (n = 0 → j < k)

def Advances (d d' : Document) (k : Nat) (x y : Machine) : Prop :=
  ∀ {z es}, d.step x = some (z,es) → Follows d d' k y z es

theorem Related.done (ok : Related d d' k x y) : x.done = y.done := by
  induction ok <;> try rfl
  case repeats _ _ left right _ => exact left.trans right.symm
  case together _ _ left right _ => exact left.trans right.symm
  case exit left right _ _ _ _ => exact left.trans right.symm
  case closed => assumption
  case followed _ stable current ih => exact ih.trans (stable _ _ current).1
  case silent notDone path _ _ _ =>
    rw [notDone]
    apply Bool.eq_false_iff.mpr
    intro halt
    have active {a b events n} (h : Steps (language d) (n+1) a events b) (bad : a.done = true) : False := by
      cases h with
      | cons first _ =>
        change d.step a = _ at first
        rw [Document.halted bad] at first; contradiction
    exact active path halt

theorem Follows.one {w j} (step : d'.step y = some (w,es)) (more : Related d d' j z w) :
    Follows d d' k y z es :=
  ⟨j,w,1,Steps.one step,more,by omega⟩

theorem Follows.wait {j} (more : Related d d' j z y) (lt : j < k) :
    Follows d d' k y z [] := ⟨j,y,0,.nil _,more,fun _ => lt⟩

theorem Advances.ofStep {s a b c} (live : State.isDone s = false)
    (first : d.step x = some (z,es)) {j w}
    (step : transition d' (machine s a b c) = some (w,es)) (more : Related d d' j z w) :
    Advances d d' k x (machine s a b c) := by
  intro last events actual
  cases Option.some.inj (first.symm.trans actual)
  exact Follows.one ((step_live live).trans step) more

theorem Advances.pair {s a b c t u v z' es'} (live : State.isDone s = false)
    (first : transition d (machine s a b c) = some (z',es')) {j next}
    (step : transition d' (machine s t u v) = some (next,es')) (more : Related d d' j z' next) :
    Advances d d' k (machine s a b c) (machine s t u v) :=
  Advances.ofStep live ((step_live live).trans first) step more

theorem Advances.idle {s a b c z' j} (live : State.isDone s = false)
    (first : transition d (machine s a b c) = some (z',[])) (more : Related d d' j z' y) (lt : j < k) :
    Advances d d' k (machine s a b c) y := by
  intro last events actual
  rw [step_live live,first] at actual
  cases actual
  exact Follows.wait more lt

theorem Advances.inactive (h : x.done = true) : Advances d d' k x y := by
  intro _ _ first
  rw [Document.halted h] at first; contradiction

theorem Advances.stuck (h : d.step x = none) : Advances d d' k x y := by
  intro _ _ first
  rw [h] at first; contradiction

private theorem split_silent {n x' z'} (path : Steps (language d) (n+1) x [] x')
    (step : d.step x = some (z',es)) : es = [] ∧ Steps (language d) n z' [] x' := by
  suffices aux : ∀ {events}, Steps (language d) (n+1) x events x' →
      ∃ rest, events = es ++ rest ∧ Steps (language d) n z' rest x' by
    obtain ⟨rest,eq,left⟩ := aux path
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨rfl,left⟩
  intro _ run
  cases run with
  | cons first later =>
    cases Option.some.inj (step.symm.trans first)
    exact ⟨_,rfl,later⟩

theorem Advances.silent {n m x' y'} (notDone : y.done = false)
    (path : Steps (language d) (n+1) x [] x') (moved : Steps (language d') m y [] y')
    (more : Related d d' k x' y') : Advances d d' (k+n+1) x y := by
  intro z es first
  obtain ⟨rfl,steps⟩ := split_silent path first
  cases n with
  | zero => cases steps; exact ⟨k,y',m,moved,more,by omega⟩
  | succ n => exact Follows.wait (.silent notDone steps moved more) (by omega)

/-- Two nonempty silent prefixes can be compared independently of their
    lengths. The first target step provides progress for this source step. -/
theorem Advances.segments {x' y' : Machine} {j} (target : y'.done = false)
    (path : Segment (language d) x [] x') (moved : Segment (language d') y [] y')
    (last : Related d d' j x' y') : Advances d d' k x y := by
  obtain ⟨n,path⟩ := path
  obtain ⟨m,moved⟩ := moved
  intro z es first
  obtain ⟨rfl,left⟩ := split_silent path first
  cases n with
  | zero =>
    cases left
    exact ⟨j,_,_,moved,last,by omega⟩
  | succ n =>
    exact ⟨_,_,_,moved,.silent target left (.nil y') last,by omega⟩

private theorem Advances.both {resume : Machine → Machine → Prop} (run : Both d d' resume x y)
    (success : ∀ {p r : Machine}, p.done = false → r.done = false → resume p r →
      ∃ j, Related d d' j p r) : Advances d d' k x y := by
  obtain ⟨p,r,path,moved,active,open',out⟩ := run
  have nextStep : ∃ j, Related d d' j p r := by
    cases out with
    | stuck bad => exact ⟨_,.closed (active.trans open'.symm) bad⟩
    | exit l t lo hi => exact ⟨_,.exit active open' l t lo hi⟩
    | success ok => exact success active open' ok
  obtain ⟨j,nextStep⟩ := nextStep
  exact fun {_ _} step => Advances.segments open' path moved nextStep step

/-- Consume one pair of nonempty segments. The same invariant can then
    justify another visit at rank zero, however many visits occur. -/
theorem Advances.repeats {q next : Scope} {x y : Locals} {a b : List Kont} {l r : Machine} {u v}
    (stack : Stacks d'.functions q x y a b) (body : Code next u v)
    (h : Repeats (LoopExit q next x y a b u v) l r) :
    Advances d d' k l r := by
  obtain ⟨R,here,run⟩ := h
  refine Advances.both (run d d' l r here) ?_
  intro p t active ready ok
  rcases ok with again | complete
  · exact ⟨_,.repeats stack body active ready ⟨R,again,run⟩⟩
  · cases complete with
    | returned => exact ⟨_,.values stack⟩
    | commit ext => exact ⟨_,.eval (.fragment stack ext) body⟩
    | grouped ext => exact ⟨_,.eval (.grouped stack ext) body⟩

theorem Advances.together {q next : Scope} {x y : Locals} {a b : List Kont} {l r : Machine} {u v}
    (stack : Stacks d'.functions q x y a b) (body : Code next u v)
    (h : Together (LoopExit q next x y a b u v) l r) :
    Advances d d' k l r := by
  obtain ⟨R,here,run⟩ := h
  rcases run d d' l r here with same | silent
  · intro z es step
    obtain ⟨w,matchStep,done,next⟩ := same z es step
    cases live : z.done with
    | true => exact Follows.one matchStep (.closed done (Document.halted live))
    | false =>
      exact Follows.one matchStep
        (.together stack body live (done.symm.trans live) ⟨R,next live,run⟩)
  · refine Advances.both silent ?_
    intro p t active ready ok
    rcases ok with again | complete
    · exact ⟨_,.together stack body active ready ⟨R,again,run⟩⟩
    · cases complete with
      | returned => exact ⟨_,.values stack⟩
      | commit ext => exact ⟨_,.eval (.fragment stack ext) body⟩
      | grouped ext => exact ⟨_,.eval (.grouped stack ext) body⟩

theorem entered {q : Scope} {s : State} {x y : Locals} {a b : List Kont} {u v : Expr}
    (stack : Stacks d'.functions q x y a b) (body : Code q u v)
    (prior : 0 < q.limit) :
    ∃ k, Related d d' k (machine s x a (.eval u)) (machine s y (feeStack v b) (.eval (feeOperand v))) := by
  cases v <;> first | exact ⟨1,.eval stack body⟩ | exact ⟨2,.inside stack body rfl prior⟩

/-- A tuple is neither a fragment boundary nor a reduction. Its code
    proof checks each suspended expression in the same scope. -/
private theorem Stacks.choose {decls q x y a b yes no yes' no'} {tail tail' : Option Expr}
    (stack : Stacks decls q x y a b)
    (code : Code q (.tuple (yes::no::tail.toList)) (.tuple (yes'::no'::tail'.toList))) :
    Stacks decls q x y (.choose yes no::afterChoice tail a) (.choose yes' no'::afterChoice tail' b) := by
  cases code with
  | extract h _ => have bad := h.statement; contradiction
  | tuple args =>
    cases args with | cons left rest =>
    cases rest with | cons right more =>
    apply Stacks.push _ (.choose left right)
    cases tail <;> cases tail' <;> cases more
    · exact stack
    · exact .push stack (.next (by assumption))

private theorem Stacks.statement {decls q x y a b yes no yes' no' k u v}
    (stack : Stacks decls q x y a b)
    (code : Code q (.tuple [yes,no,u]) (.tuple [yes',no',v]))
    (frame : StatementChoice yes no yes' no' k) :
    Stacks decls q x y (.choose yes no::.next u::a) (k::.next v::b) := by
  cases code with
  | extract h _ => have bad := h.statement; contradiction
  | tuple args =>
    cases args with | cons left rest =>
    cases rest with | cons right more =>
    cases more with | cons tail _ =>
    cases frame with
    | both => exact .push (.push stack (.next tail)) (.choose left right)
    | orElse => exact .guard true stack right tail
    | andThen => exact .guard false stack left tail

theorem Advances.fragment {q next : Scope} {x y : Locals} {a b : List Kont} {s : State}
    {u v src dst} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (h : Fragment q next src dst u v) (body : Code next u v) (pre : Bool) (prior : pre = true → 0 < q.limit) :
    Advances d d' k (machine s x a (.eval src)) (Prepared s y b dst pre) := by
  refine Advances.both (h.runs d d' stack.library s live x y stack.agree a b pre prior) ?_
  intro p r active ready ok
  cases ok with
  | repeats loop => exact ⟨_,.repeats stack body active ready loop⟩
  | together pair => exact ⟨_,.together stack body active ready pair⟩
  | returned => exact ⟨_,.values stack⟩
  | retainBlocks clean target frames =>
    subst q next
    exact ⟨_,.eval (stack.retainBlocks frames) body⟩
  | nextExpr ext =>
    cases ext with
    | same => exact ⟨_,.eval stack body⟩
    | frame ext => exact ⟨_,.eval (.fragment stack ext) body⟩
  | defined same safe simple read =>
    subst next
    exact ⟨_,.eval (.remove stack safe simple read) body⟩
  | choose ext left right =>
    rw [left,right] at body
    exact ⟨_,.values ((Stacks.fragment stack ext).choose body)⟩
  | statement ext left right frame =>
    rw [left,right] at body
    exact ⟨_,.values ((Stacks.fragment stack ext).statement body frame)⟩
  | hiddenBlock hidden suffix => exact ⟨_,.eval (.fragment (.hidden stack hidden) suffix) body⟩
  | aroundTuple front hidden suffix =>
    exact ⟨_,.eval (.fragment (.hidden (.fragment stack front) hidden) suffix) body⟩
  | hiddenTuple ext => exact ⟨_,.eval (.hidden stack ext) body⟩
  | grouped ext => exact ⟨_,.eval (.grouped stack ext) body⟩
  | prepaidBlocks n m ext len pos => exact entered (.twoBlocks n m stack ext len) body pos
  | assembled n m pc ext len top =>
    exact ⟨_,(Related.eval (.twoBlocks n m stack ext len) body).changeScratch pc [] top⟩
  | operand ext =>
    cases ext with
    | same => exact ⟨_,.values (.push stack (.collect .prim .nil))⟩
    | frame ext => exact ⟨_,.values (.push (.fragment stack ext) (.collect .prim .nil))⟩

/-- Enter the control relation only after both initializers have
    produced the same counter, including the price of the entry edge. -/
theorem Advances.startCounter {p : Counter} {n src dst u v s x y a b}
    (live : State.isDone s = false) (stack : Stacks d'.functions {} x y a b)
    (init : p.Starts n src dst) (check : p.Checked) (body : Code p.scope p.body p.body)
    (tail : Code (Scope.hide n) u v) :
    Advances d d' k (machine s x a (.eval (.bind false [some n] src u)))
      (machine s y b (.eval (.seq dst v))) := by
  refine Advances.both (init live stack.agree a b u v) ?_
  intro l r _ _ atLoop
  cases atLoop with
  | start => exact ⟨_,.counter _ stack check body tail⟩

theorem Advances.updateCounter {p : Counter} {n s x y a b u v vs} (w : Scalar)
    (live : State.isDone s = false) (stack : Stacks d'.functions {} x y a b) (check : p.Checked)
    (body : Code p.scope p.body p.body) (tail : Code (Scope.hide n) u v) :
    Advances d d' k
      (machine s ((p.index,w)::x) (p.frame p.original (.pop 1::.bind [some n] u::a)) (.values vs))
      (machine s ((p.index,w)::y) (p.advanceFrame (.pop 1::.next v::b)) (.values vs)) := by
  rcases p.advance (d := d) (d' := d') (x := x) (y := y) (a := .pop 1::.bind [some n] u::a)
      (b := .pop 1::.next v::b) (w := w) (vs := vs) live with bad | run
  · exact fun {_ _} step => Advances.stuck bad step
  refine Advances.both run ?_
  intro l r _ _ hit
  cases hit with
  | @start _ z => exact ⟨_,.counter z stack check body tail⟩

private theorem Stacks.privateTest {decls x y a b next xs}
    (base : Stacks decls {} x y a b) (add : Completion {} next xs []) :
    Stacks decls next (xs++x) y (popMany xs a) b := by
  cases add with
  | same => exact base
  | frame h => exact .fragment base h

/-- A successful test resumes in the same body. Both back edges lead to
    this relation again. An exit pops the private register and masks the
    ignored result, even when the test introduced a temporary. -/
theorem Advances.counter {p : Counter} {n s x y a b u v} (w : Scalar)
    (stack : Stacks d'.functions {} x y a b) (check : p.Checked)
    (body : Code p.scope p.body p.body) (tail : Code (Scope.hide n) u v) :
    Advances d d' k
      (machine s ((p.index,w)::x) (.pop 1::.bind [some n] u::a) (.runLoop (.repeatBody p.original)))
      (machine s ((p.index,w)::y) (.pop 1::.next v::b) (.runLoop (.repeatBody p.iterationBody))) := by
  by_cases live : s.isDone = false
  · refine Advances.both (check live stack.agree _ _ w) ?_
    intro l r _ ready hit
    cases hit with
    | @stop t =>
      have active : t.isDone = false := ready
      have left : Steps (language d) 2
          (machine t ((p.index,w)::x) (.pop 1::.bind [some n] u::a) (.values [w])) []
          (machine t ((n,w)::x) (.pop 1::a) (.eval u)) := by
        refine Steps.cons (a := []) (y := machine t x (.bind [some n] u::a) (.values [w])) ?_ (Steps.one ?_)
        all_goals change Document.step _ _ = _; rw [step_live active]; cases w <;> rfl
      have right : Steps (language d') 2
          (machine t ((p.index,w)::y) (.pop 1::.next v::b) (.values [.unit])) []
          (machine t y b (.eval v)) := by
        refine Steps.cons (a := []) (y := machine t y (.next v::b) (.values [.unit])) ?_ (Steps.one ?_)
        all_goals change Document.step _ _ = _; rw [step_live active]; rfl
      exact ⟨_,.silent (n := 1) ready left right (.eval (.fragment stack (Extension.hide n w)) tail)⟩
    | enter ext =>
      have again := Stacks.counter w stack check body tail
      exact ⟨_,.eval (again.privateTest ext) body⟩
    | prepaid ext pos =>
      have again := Stacks.counter w stack check body tail
      exact entered (again.privateTest ext) body pos
  · have halt : s.isDone = true := Bool.not_eq_false .. |>.mp live
    apply Advances.inactive
    exact halt

end Decompiler.High.Simplify
