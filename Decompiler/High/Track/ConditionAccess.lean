import Decompiler.High.Track.ConditionTest
import Decompiler.High.Simplify.Deliver

/-!
A conditional operand can load a storage word before evaluating its
predicate. Synchronize the actual native transitions, including the
storage event and every possible exceptional result. No assumption about
the value or price of a future load is used.
-/
namespace Decompiler.High.Track.Condition
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before stuck beginBoth)

variable {inv : Bool} {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {n i : Nat} {u v : Expr} {op : String} {vs : List Scalar}

structure Tail (inv : Bool) where
  fees : List Fee
  check : Comparison inv

def Tail.left (t : Tail inv) := Expr.meter t.fees t.check.materialized
def Tail.right (t : Tail inv) := Expr.meter t.fees t.check.changed

structure Access where
  id : Nat
  fees : List Fee
  name : String
  key : Expr
  arg : admissible true 65536 key = true
  native : pureTypes name [] = none

def Access.wrap (r : Access) (e : Expr) :=
  Expr.bind false [some r.id] (.meter r.fees (.apply r.name [] [r.key])) e

private abbrev Exit (n : Nat) (inv : Bool) (x y : Locals) (a b : List Kont) (u v : Expr) :=
  LoopExit {} (saved n inv) x y a b u v

private def frames (i n : Nat) (e u : Expr) (ks : List Kont) :=
  Kont.bind [some i] e :: continuation n u :: ks

private theorem restore {w : Scalar} {val : Scalar} (live : s.isDone = false) :
    Silent d (machine s ((i,w)::x) (.pop 1::a) (.values [val]))
      (machine s x a (.values [val])) := by
  apply Silent.one; rw [step_live live]; rfl

private theorem post (t : Tail inv) (live : s.isDone = false) (ag : Scope.agree {} x y) (w : Scalar)
    {R : Machine → Machine → Prop} :
    Pair d d' (fun p q => R p q ∨ Exit n inv x y a b u v p q)
      (machine s ((i,w)::x) (.pop 1::continuation n u::a) (.eval t.left))
      (machine s ((i,w)::y) (.pop 1::continuation n v::b) (.eval t.right)) := by
  have still := push ag i w
  apply Repeat.priced live still
  intro z running _
  apply t.check.unpack running still
  intro bit
  apply before (restore running) (restore running)
  apply install running inv bit
  exact .inr (.grouped (extension n inv bit))

/-- The single-result binding is interpreted by the fixed language,
    including its rule for packaging a reply. -/
private theorem accept (doc : Document) (env : Locals) (ks : List Kont) (f : Expr)
    {w : Scalar} (live : s.isDone = false) (one : valuesFor [some i] vs = [w]) :
    doc.step (machine s env (.bind [some i] f::ks) (.values vs)) =
      some (machine s ((i,w)::env) (.pop 1::ks) (.eval f),[]) := by
  rw [step_live live,bindStep,one]
  rfl

private theorem reject (doc : Document) (env : Locals) (ks : List Kont) (f : Expr)
    (live : s.isDone = false) (miss : (valuesFor [some i] vs).length ≠ 1) :
    doc.step (machine s env (.bind [some i] f::ks) (.values vs)) = none := by
  rw [step_live live,bindStep]
  simp [guard,Ne.symm miss]

private inductive Pending (name : String) : Control → Prop where
  | invoke (w : Scalar) : Pending name (.args (.prim name []) [w] [])
  | child : Pending name (.child name)
  | result (vals : List Scalar) : Pending name (.values vals)

private inductive Wait (op : String) (i n : Nat) (t : Tail inv)
    (x y : Locals) (a b : List Kont) (u v : Expr) : Machine → Machine → Prop where
  | atStep {s : State} {c : Control} : s.isDone = false → Pending op c →
      Wait op i n t x y a b u v (machine s x (frames i n t.left u a) c)
        (machine s y (frames i n t.right v b) c)

private theorem follow {t : Tail inv} {c : Control} {reply}
    (live : s.isDone = false)
    (effect : ∀ doc env ks, transition doc (machine s env ks c) =
      afterNative (machine s env ks c) op reply)
    (z es) (step : d.step (machine s x (frames i n t.left u a) c) = some (z,es)) :
    ∃ w, d'.step (machine s y (frames i n t.right v b) c) = some (w,es) ∧
      z.done = w.done ∧ (z.done = false → Wait op i n t x y a b u v z w) := by
  rw [step_live live,effect] at step
  rcases reply with _|⟨state,values,events⟩
  · contradiction
  · cases step
    refine ⟨machine state y (frames i n t.right v b)
      (if state.callStack.isEmpty then .values values else .child op),?_,rfl,?_⟩
    · rw [step_live live,effect]; rfl
    · intro running
      cases same : state.callStack.isEmpty with
      | false => exact .atStep running .child
      | true => exact .atStep running (.result _)

private theorem invoke (s : State) (w : Scalar) (effect : pureTypes op [] = none)
    (d : Document) (x : Locals) (a : List Kont) :
    let c := Control.args (.prim op []) [w] []
    transition d (machine s x a c) = afterNative (machine s x a c) op (native op [w] s) := by
  let c := Control.args (.prim op []) [w] []
  change (match pureTypes op [] with
    | some _ => do
      let z ← pureValues op [] [w]
      some (machine s x a (.values z),[])
    | none => do
      guard (([] : List Field).isEmpty)
      afterNative (machine s x a c) op (native op [w] s)) = _
  rw [effect]
  rfl

private theorem linked (t : Tail inv) (ag : Scope.agree {} x y)
    (live : s.isDone = false) (effect : pureTypes op [] = none) (w : Scalar) :
    Together (Exit n inv x y a b u v)
      (machine s x (frames i n t.left u a) (.args (.prim op []) [w] []))
      (machine s y (frames i n t.right v b) (.args (.prim op []) [w] [])) := by
  refine ⟨Wait op i n t x y a b u v,.atStep live (.invoke w),?_⟩
  intro doc doc' old new same
  cases same with
  | @atStep start c active head =>
    cases head with
    | invoke z => exact .inl (follow active (invoke start z effect))
    | child =>
      left
      apply follow (c := .child op) (reply := nested op start) active
      intro d env ks
      rfl
    | result vals =>
      by_cases fit : (valuesFor [some i] vals).length = 1
      · obtain ⟨z,one⟩ := List.length_eq_one_iff.mp fit
        right
        exact beginBoth (accept doc x _ _ active one) (accept doc' y _ _ active one) (post t active ag z)
      · left
        intro z es step
        rw [show doc.step (machine start x (frames i n t.left u a) (.values vals)) = none from
          reject doc x _ _ active fit] at step
        contradiction

theorem Access.run (r : Access) (t : Tail inv) (ag : Scope.agree {} x y) (live : s.isDone = false) :
    Pair d d' (Resume {} (saved n inv) x y a b u v)
      (machine s x (continuation n u::a) (.eval (r.wrap t.left)))
      (machine s y (continuation n v::b) (.eval (r.wrap t.right))) := by
  unfold Access.wrap
  apply before (.one ((step_live live).trans rfl)) (.one ((step_live live).trans rfl))
  apply Repeat.priced live ag
  intro z running _
  let c := Target.prim r.name []
  have beginCall (doc : Document) (env : Locals) (ks : List Kont) :
      Silent doc (machine z env ks (.eval (.apply r.name [] [r.key])))
        (machine z env (.collect c [] []::ks) (.eval r.key)) := by
    have e : doc.step (machine z env ks (.eval (.apply r.name [] [r.key]))) =
        some (machine z env ks (.args c [] [r.key]),[]) := by rw [step_live running]; rfl
    apply Silent.then (.one e)
    apply Silent.one; rw [step_live running]; rfl
  apply before (beginCall _ _ _) (beginCall _ _ _)
  apply Choice.scalar r.arg running (fun k _ => locals ag k)
  intro w _
  have collected (doc : Document) (env : Locals) (ks : List Kont) :
      doc.step (machine z env (.collect c [] []::ks) (.values [w])) =
        some (machine z env ks (.args c [w] []),[]) := by rw [step_live running]; rfl
  refine before (.one (collected _ _ _)) (.one (collected _ _ _)) ?_
  exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,running,running,.success
    (.together (linked (i := r.id) t ag running r.native w))⟩

end Decompiler.High.Track.Condition
