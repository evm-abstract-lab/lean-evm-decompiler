import Decompiler.High.Images.Enter
import Decompiler.High.Images.Deliver
import Decompiler.High.Images.Move

namespace Decompiler.High.Images
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {h : Bool} {d : Document} {s t : State} {a b : List Kont}
  {u v e : Expr} {x : Locals}

private theorem evalMeter {fs} (st : States h s t) (stack : Stack d h a b)
    (edit : Edit d h u v) (live : s.isDone = false) :
    Advances d (machine s x a (.eval (.meter fs u))) (machine t x b (.eval (.meter fs v))) := by
  cases fs with
  | nil => exact Advances.both live (st.done.symm.trans live) rfl rfl (.eval (x := x) st stack edit)
  | cons =>
    apply meterStep st live
    intro p q same _ _
    exact .eval same stack (.meter edit)

private theorem unchanged (st : States h s t) (stack : Stack d h a b)
    (ok : Allowed h e) (live : s.isDone = false) :
    Advances d (machine s x a (.eval e)) (machine t x b (.eval e)) := by
  have rt := st.done.symm.trans live
  cases e <;> simp only [Allowed,privateBody,Bool.and_eq_true] at ok
  case literal v =>
    exact Advances.both live rt rfl rfl (.values (x := x) (vs := [v]) st stack)
  case var n =>
    cases hit : x.lookup n with
    | none => exact Advances.stuck (by rw [readStep live,hit]; rfl)
    | some w =>
      exact Advances.one (es := []) (by rw [readStep live,hit]; rfl) (by rw [readStep rt,hit]; rfl)
        (.values (x := x) (vs := [w]) st stack)
  case buffer =>
    have free : h = false := by cases h <;> simp_all
    subst h
    cases st
    exact Advances.both live rt rfl rfl (.values (s := s) (x := x)
      (vs := [.bytes s.memory.data.toList]) .same stack)
  case setBuffer e =>
    have free : h = false := by cases h <;> simp_all
    subst h
    exact Advances.both live rt rfl rfl
      (.eval (x := x) st (.push (.store rfl) stack) (.refl d e))
  case bind w ns e body =>
    exact Advances.both live rt rfl rfl
      (.eval (x := x) st (.push (.bind (ns := ns) (.same (e := body) fun p => (ok p).2)) stack)
        (.same (e := e) fun p => (ok p).1))
  case assign n val =>
    exact Advances.both live rt rfl rfl
      (.eval (x := x) st (.push (.assign (n := n)) stack) (.same (e := val) ok))
  case seq e f =>
    exact Advances.both live rt rfl rfl
      (.eval (x := x) st (.push (.next (.same (e := f) fun p => (ok p).2)) stack)
        (.same (e := e) fun p => (ok p).1))
  case tuple es =>
    exact Advances.both live rt rfl rfl
      (.args (x := x) (tag := .tuple) (vs := []) (es := es) st stack trivial ok)
  case branch c e f =>
    exact Advances.both live rt rfl rfl
      (.eval (x := x) st (.push (.choose (.same (e := e) fun p => (ok p).1.2)
        (.same (e := f) fun p => (ok p).2)) stack) (.same (e := c) fun p => (ok p).1.1))
  case andThen e f =>
    exact Advances.both live rt rfl rfl
      (.eval (x := x) st (.push (.choose (.same (e := f) fun p => (ok p).2)
        (.same (e := .literal (.boolean false)) fun _ => rfl)) stack) (.same (e := e) fun p => (ok p).1))
  case orElse e f =>
    exact Advances.both live rt rfl rfl
      (.eval (x := x) st (.push (.choose (.same (e := .literal (.boolean true)) fun _ => rfl)
        (.same (e := f) fun p => (ok p).2)) stack) (.same (e := e) fun p => (ok p).1))
  case loop _ body =>
    exact Advances.both live rt rfl rfl (.run (x := x) st stack (.body (.same (e := body) ok)))
  case whileDo c body =>
    have test : Allowed h (.branch c body (.exitLoop (.literal .unit))) := by
      intro p
      simp [privateBody,ok p]
    exact Advances.both live rt rfl rfl (.run (x := x) st stack (.body (.same test)))
  case forIn n count body =>
    exact Advances.both live rt rfl rfl
      (.eval (x := x) st (.push (.range (n := n) (.same (e := body) fun p => (ok p).2)) stack)
        (.same (e := count) fun p => (ok p).1))
  case exitLoop val =>
    exact Advances.both live rt rfl rfl (.eval (x := x) st (.push .leave stack) (.same (e := val) ok))
  case nextIter =>
    exact Advances.both live rt rfl rfl (.transfer (x := x) (result := none) st stack)
  case builder n init body =>
    exact Advances.both live rt rfl rfl
      (.eval (x := x) st (.push (.build (n := n) (.same (e := body) fun p => (ok p).2)) stack)
        (.same (e := init) fun p => (ok p).1))
  case apply op fs args =>
    exact Advances.both live rt rfl rfl
      (.args (x := x) (tag := .prim op fs) (vs := []) (es := args) st stack
        (fun p => (ok p).1) (fun p => (ok p).2))
  case invoke id args =>
    have free : h = false := by cases h <;> simp_all
    subst h
    exact Advances.both live rt rfl rfl
      (.args (x := x) (tag := .fn id) (vs := []) (es := args) st stack rfl (by intro p; contradiction))
  case meter fs e => exact evalMeter st stack (.same ok) live

theorem evaluate (st : States h s t) (stack : Stack d h a b) (edit : Edit d h u v) :
    Advances d (machine s x a (.eval u)) (machine t x b (.eval v)) := by
  cases live : s.isDone with
  | true => exact Advances.inactive live
  | false =>
    have rt := st.done.symm.trans live
    cases edit with
    | same ok => exact unchanged st stack ok live
    | @bind _ w ns _ _ _ _ first rest =>
      exact Advances.both live rt rfl rfl (.eval (x := x) st (.push (.bind (ns := ns) rest) stack) first)
    | seq first rest =>
      exact Advances.both live rt rfl rfl (.eval (x := x) st (.push (.next rest) stack) first)
    | branch test yes no =>
      exact Advances.both live rt rfl rfl (.eval (x := x) st (.push (.choose yes no) stack) test)
    | loop body => exact Advances.both live rt rfl rfl (.run (x := x) st stack (.body body))
    | whileDo cond body =>
      exact Advances.both live rt rfl rfl (.run (x := x) st stack
        (.body (.branch cond body (.same (e := .exitLoop (.literal .unit)) (fun _ => rfl)))))
    | meter inner => exact evalMeter st stack inner live
    | feed p more =>
      cases st
      exact startFeed p live stack more
    | update proof more =>
      cases st
      exact startUpdate proof live stack more

theorem simulation (d : Document) : Simulation (language d) (language d) (Rel d) where
  finished := fun r => Rel.done r
  advance := by
    intro k m n z es rel step
    have move {p q : Machine} (ok : Advances d p q) (go : d.step p = some (z,es)) :
        ∃ j w l, Steps (language d) l q es w ∧ Rel d j z w ∧ (l = 0 → j < 0) := by
      obtain ⟨i,t,l,steps,last⟩ := ok _ _ go
      exact ⟨i,t,l+1,steps,last,by omega⟩
    cases rel with
    | start stack code => exact move (start stack code) step
    | eval st stack code => exact move (evaluate st stack code) step
    | values st stack => exact move (deliver st stack) step
    | args st stack ok rest => exact move (arguments st stack ok rest) step
    | transfer st stack => exact move (transfer st stack) step
    | run st stack mode => exact move (runLoop st stack mode) step
    | child stack => exact move (child stack) step
    | feed p stack code hit => exact move (feed p stack code hit) step
    | update stack code hit proof => exact move (update stack code hit proof) step
    | commit sink st stack code => exact move (install sink st stack code) step
    | closed _ blocked =>
      change d.step _ = _ at step
      rw [blocked] at step; contradiction
    | lag _ first tail =>
      cases Option.some.inj (first.symm.trans step)
      exact ⟨_,_,0,.nil _,tail,by omega⟩

/-- Changing the document body leaves the executable machine step
    function fixed, including the exact original function table. -/
def preserve {src} (valid : Certificate src d) (edit : Edit d false d.body v) :
    Certificate src {d with body := v} := by
  apply transport valid (show Simulation (language d) (language {d with body := v}) (Rel d) from simulation d)
  intro i
  exact ⟨0,.start .nil edit⟩

end Decompiler.High.Images
