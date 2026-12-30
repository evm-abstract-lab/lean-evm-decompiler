import Decompiler.High.Track.RepeatSpec
import Decompiler.High.Simplify.Deliver

/-!
Compact failure arms can have their own prices and immutable locals.
Neither machine needs to consult its surrounding continuation, even if
an operand is ill-typed or a suspended caller prevents a top-level exit.
-/
namespace Decompiler.High.Track.Repeat
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

/-- Paired payment can hand control to the bodies only with memory preserved. -/
abbrev PriceRule := ∀ {fs : List Fee} {e f : EvmLang.High.Expr} {d d' : Document}
    {s : State} {x y : Locals} {a b : List Kont} {R : Machine → Machine → Prop},
    s.isDone = false → Scope.agree {} x y →
    (∀ {t : State}, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.eval e)) (machine t y b (.eval f))) →
    Pair d d' R (machine s x a (.eval (.meter fs e))) (machine s y b (.eval (.meter fs f)))

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {R : Machine → Machine → Prop}

/-- The two native exits halt the current frame. With a suspended caller
    their silent child controls cannot dispatch a nested operation. -/
private theorem terminal {name : String} {args : List Scalar} {t : State}
    (live : s.isDone = false) (kind : name = "revert" ∨ name = "invalid")
    (act : native name args.reverse s = some (t,[],observeExit t)) (halted : t.isHalted = true) :
    Pair d d' R (machine s x a (.args (.prim name []) args []))
      (machine s y b (.args (.prim name []) args [])) := by
  let c := Control.args (.prim name []) args []
  have go (doc env ks) : Document.step doc (machine s env ks c) =
      some (machine t env ks (if t.callStack.isEmpty then .values [] else .child name),
        observeExit t) := by
    have enter : transition doc (machine s env ks c) =
        afterNative (machine s env ks c) name (native name args.reverse s) := by
      rcases kind with rfl | rfl <;> rfl
    rw [step_live live,enter,act]
    rfl
  cases top : t.callStack.isEmpty with
  | true =>
    have done : t.isDone = true := by simp [State.isDone,halted,top]
    exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit (go d x a) (go d' y b) done done⟩
  | false =>
    have active : t.isDone = false := by simp [State.isDone,top]
    have silent : observeExit t = [] := by simp [observeExit,active]
    have blocked : nested name t = none := by
      unfold nested
      rw [top]
      rcases kind with rfl | rfl <;> rfl
    rw [ite_eq_right (Bool.eq_false_iff.mp top),silent] at go
    apply Outline.before (.one (go d x a)) (.one (go d' y b))
    refine Outline.stuck active active ?_
    rw [step_live active]
    change afterNative (machine t x a (.child name)) name (nested name t) = none
    rw [blocked]
    rfl

private theorem revertArgs (live : s.isDone = false) (v : Scalar) :
    Pair d d' R (machine s x a (.args (.prim "revert" []) [v] []))
      (machine s y b (.args (.prim "revert" []) [v] [])) := by
  cases v with
  | bytes data =>
    exact terminal (t := {s with halt := .Reverted, hReturn := ⟨data.toArray⟩})
      live (.inl rfl) rfl rfl
  | _ => exact Outline.stuck live live (by rw [step_live live]; rfl)

private theorem startApply {name : String} {args : List Expr} (live : s.isDone = false)
    (next : Pair d d' R (machine s x a (.args (.prim name []) [] args))
      (machine s y b (.args (.prim name []) [] args))) :
    Pair d d' R (machine s x a (.eval (.apply name [] args)))
      (machine s y b (.eval (.apply name [] args))) := by
  refine Outline.before (.one ?_) (.one ?_) next <;> rw [step_live live] <;> rfl

private theorem closesInvalid : Closes (.apply "invalid" [] []) := by
  intro d d' s x y a b R live _
  apply startApply live
  exact terminal (t := {s with halt := .Exception .InvalidInstruction}) live (.inr rfl) rfl rfl

/-- Revert and bind each push a continuation to receive one scalar.
    The evaluator accounts for any fees on the operand itself. -/
private theorem pushScalar {c : Control} {e : Expr} (k : Kont) (value : Evaluates e 1)
    (live : s.isDone = false) (agree : Scope.agree {} x y)
    (push : ∀ doc env ks, transition doc (machine s env ks c) =
      some (machine s env (k::ks) (.eval e),[]))
    (next : ∀ {t : State} (v : Scalar), t.isDone = false →
      Pair d d' R (machine t x (k::a) (.values [v])) (machine t y (k::b) (.values [v]))) :
    Pair d d' R (machine s x a c) (machine s y b c) := by
  apply Outline.before (.one ((step_live live).trans (push d x a)))
    (.one ((step_live live).trans (push d' y b)))
  apply value.run live agree
  intro t vs active _ _ len
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
  exact next v active

private theorem closesRevert {arg : Expr} (value : Evaluates arg 1) :
    Closes (.apply "revert" [] [arg]) := by
  intro d d' s x y a b R live agree
  apply startApply live
  let k := Kont.collect (.prim "revert" []) [] []
  refine pushScalar k value live agree (fun _ _ _ => rfl) ?_
  intro t v active
  have collect (doc env ks) : Document.step doc (machine t env (k::ks) (.values [v])) =
      some (machine t env ks (.args (.prim "revert" []) [v] []),[]) := by
    rw [step_live active]
    rfl
  exact Outline.before (.one (collect d x a)) (.one (collect d' y b)) (revertArgs active v)

private theorem closesBind {n : Nat} {rhs body : Expr} (value : Evaluates rhs 1)
    (rest : Closes body) : Closes (.bind false [some n] rhs body) := by
  intro d d' s x y a b R live agree
  refine pushScalar (.bind [some n] body) value live agree (fun _ _ _ => rfl) ?_
  intro t v active
  have install (doc env ks) : Document.step doc
      (machine t env (.bind [some n] body::ks) (.values [v])) =
      some (machine t ((n,v)::env) (.pop 1::ks) (.eval body),[]) := by
    rw [step_live active,Simplify.bindStep]
    cases v <;> rfl
  apply Outline.before (.one (install d x a)) (.one (install d' y b))
  exact rest active (agree.push [(n,v)] (fun i _ => Nat.zero_le i))

private theorem closesMeter {fs : List Fee} {e : Expr} (pay : PriceRule) (rest : Closes e) :
    Closes (.meter fs e) := by
  intro d d' s x y a b R live agree
  exact pay live agree (fun active _ => rest active agree)

private def checkExit (values : Recognize) (pay : PriceRule) :
    Nat → (e : EvmLang.High.Expr) → Option (PLift (Closes e))
  | _+1, .apply "invalid" [] [] => some ⟨closesInvalid⟩
  | _+1, .apply "revert" [] [arg] => do
    let value ← values arg 1
    return ⟨closesRevert value.down⟩
  | fuel+1, .meter _ body => do
    let rest ← checkExit values pay fuel body
    return ⟨closesMeter pay rest.down⟩
  | fuel+1, .bind false [some _] rhs body => do
    -- Reject unsupported tails before scanning their bindings.
    let rest ← checkExit values pay fuel body
    let value ← values rhs 1
    return ⟨closesBind value.down rest.down⟩
  | _, _ => none
termination_by structural fuel => fuel

/-- Recognize a guard's failure arm through at most 32 nodes, counting
    the exit itself. The supplied evaluator checks each complete operand. -/
def closes? (values : Recognize) (pay : PriceRule) (e : EvmLang.High.Expr) :
    Option (PLift (Closes e)) :=
  checkExit values pay 32 e

end Decompiler.High.Track.Repeat
