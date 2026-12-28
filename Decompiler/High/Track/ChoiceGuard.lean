import Decompiler.High.Track.ChoiceFees
import Decompiler.High.Track.RepeatExits
import Decompiler.High.Track.RepeatGuards

/-!
A failing guard can allocate locals of its own. Its code cannot consult
the extra choice bit on the successful path. A private binding of that
very name restores full agreement for the remaining failure block.
-/
namespace Decompiler.High.Track.Choice
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before stuck)
open private Decompiler.High.Track.Repeat.valuesArrive from Decompiler.High.Track.RepeatValues
open private Decompiler.High.Track.Repeat.terminal Decompiler.High.Track.Repeat.revertArgs
  Decompiler.High.Track.Repeat.startApply from Decompiler.High.Track.RepeatExits
open private Decompiler.High.Track.Repeat.passFrame Decompiler.High.Track.Repeat.beginTest
  Decompiler.High.Track.Repeat.accept Decompiler.High.Track.Repeat.reject
  from Decompiler.High.Track.RepeatGuards

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {R : Machine → Machine → Prop} {e c exit u v : Expr} {k : Nat} {flag : Bool} {fs : List Fee}

mutual
theorem read_eq (im : Option Scalar) (eq : ∀ i < k, x.lookup i = y.lookup i) (e : Expr)
    (ok : admissible true k e = true) : readTerm im x e = readTerm im y e := by
  cases e <;> try rfl
  case var i => exact eq i (of_decide_eq_true ok)
  case apply op fields args =>
    rw [readTerm, readTerm, reads_eq im eq args ((Bool.and_eq_true _ _).mp ok).2]
termination_by structural e

theorem reads_eq (im : Option Scalar) (eq : ∀ i < k, x.lookup i = y.lookup i) (es : List Expr)
    (ok : admissibleList true k es = true) : readTerms im x es = readTerms im y es := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ok
    rw [readTerms,readTerms,read_eq im eq e l,reads_eq im eq es r]
termination_by structural es
end

theorem scalar (ok : admissible true k e = true)
    (active : s.isDone = false) (eq : ∀ i < k, x.lookup i = y.lookup i)
    (next : ∀ w, readTerm (image s true) x e = some w →
      Pair d d' R (machine s x a (.values [w])) (machine s y b (.values [w]))) :
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e)) := by
  have left := evaluateWith (d := d) true x a active e ok
  have right := evaluateWith (d := d') true y b active e ok
  rw [← read_eq _ eq e ok] at right
  exact Decompiler.High.Track.Repeat.valuesArrive left right active next

theorem Apart.below (eq : Apart k x y) : ∀ i < k, x.lookup i = y.lookup i :=
  fun i h => eq i (Nat.ne_of_lt h)

theorem Apart.shadow (eq : Apart k x y) (w : Scalar) :
    Scope.agree {} ((k,w)::x) ((k,w)::y) := by
  intro i
  by_cases h : i = k
  · subst i; simp [List.lookup,Scope.tracks]
  · simp [List.lookup,eq i h,Scope.tracks]

private def Atom (k : Nat) (e : Expr) : Prop :=
  ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {R : Machine → Machine → Prop}, s.isDone = false → Apart k x y →
    (∀ {t : State} (w : Scalar), t.isDone = false →
      Pair d d' R (machine t x a (.values [w])) (machine t y b (.values [w]))) →
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e))

private def atom? (k : Nat) : (e : Expr) → Option (PLift (Atom k e))
  | .meter fs e => do
    if ok : fs.all (independent k) then
      let some ⟨rhs⟩ := atom? k e | none
      return ⟨by
        intro d d' s x y a b R live eq next
        exact (Prices.keep eq ok).run live (fun active _ => rhs active eq next)⟩
    else none
  | e =>
    if ok : admissible true k e then
      some ⟨by
        intro d d' s x y a b R live eq next
        exact scalar ok live eq.below (fun w _ => next w live)⟩
    else none
termination_by structural e => e

def Closed (k : Nat) (e : Expr) : Prop :=
  ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {R : Machine → Machine → Prop}, s.isDone = false → Apart k x y →
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e))

private theorem refuse {arg : Expr} (value : Atom k arg) : Closed k (.apply "revert" [] [arg]) := by
  intro d d' s x y a b R live eq
  apply Decompiler.High.Track.Repeat.startApply live
  let frame := Kont.collect (.prim "revert" []) [] []
  have enter (doc env ks) : Document.step doc
      (machine s env ks (.args (.prim "revert" []) [] [arg])) =
      some (machine s env (frame::ks) (.eval arg),[]) := by
    rw [step_live live]; rfl
  apply before (.one (enter d x a)) (.one (enter d' y b))
  apply value live eq
  intro t w active
  have collect (doc env ks) : Document.step doc (machine t env (frame::ks) (.values [w])) =
      some (machine t env ks (.args (.prim "revert" []) [w] []),[]) := by
    rw [step_live active]; rfl
  exact before (.one (collect d x a)) (.one (collect d' y b)) (Decompiler.High.Track.Repeat.revertArgs active w)

private theorem bound {n : Nat} {rhs body : Expr} (value : Atom k rhs)
    (rest : Closed k body ∨ (n = k ∧ Repeat.Closes body)) :
    Closed k (.bind false [some n] rhs body) := by
  intro d d' s x y a b R live eq
  have enter (doc env ks) : Document.step doc (machine s env ks (.eval (.bind false [some n] rhs body))) =
      some (machine s env (.bind [some n] body::ks) (.eval rhs),[]) := by rw [step_live live]; rfl
  apply before (.one (enter d x a)) (.one (enter d' y b))
  apply value live eq
  intro t w active
  have install (doc env ks) : Document.step doc
      (machine t env (.bind [some n] body::ks) (.values [w])) =
      some (machine t ((n,w)::env) (.pop 1::ks) (.eval body),[]) := by
    rw [step_live active,Simplify.bindStep]
    cases w <;> rfl
  apply before (.one (install d x a)) (.one (install d' y b))
  rcases rest with rest | ⟨rfl,rest⟩
  · exact rest active (eq.push n w)
  · exact rest active (eq.shadow w)

def closed? (k : Nat) : Nat → (e : Expr) → Option (PLift (Closed k e))
  | _+1, .apply "invalid" [] [] => some ⟨by
    intro d d' s x y a b R live _
    apply Decompiler.High.Track.Repeat.startApply live
    exact Decompiler.High.Track.Repeat.terminal (t := {s with halt := .Exception .InvalidInstruction}) live (.inr rfl) rfl rfl⟩
  | _+1, .apply "revert" [] [arg] => do return ⟨refuse (← atom? k arg).down⟩
  | fuel+1, .meter fs e => do
    if ok : fs.all (independent k) then
      let some ⟨rest⟩ := closed? k fuel e | none
      return ⟨by
        intro d d' s x y a b R live eq
        exact (Prices.keep eq ok).run live (fun active _ => rest active eq)⟩
    else none
  | fuel+1, .bind false [some n] rhs body => do
    let term ← atom? k rhs
    if hit : n = k then
      let rest ← Repeat.closes? Repeat.recognize Repeat.priced body
      return ⟨bound term.down (.inr ⟨hit,rest.down⟩)⟩
    let rest ← closed? k fuel body
    return ⟨bound term.down (.inl rest.down)⟩
  | _,_ => none
termination_by structural fuel => fuel

/-- Agreement on the one passing path is sufficient because the
    opposite arm was independently shown to close both executions. -/
theorem guarded (ok : admissible true k c = true) (stop : Closed k exit)
    (paid : fs.all (independent k) = true) (live : s.isDone = false) (eq : Apart k x y)
    (next : ∀ {t : State}, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.eval u)) (machine t y b (.eval v))) :
    Pair d d' R (machine s x a (.eval (.seq (.meter fs (guardArm c flag exit)) u)))
      (machine s y b (.eval (.seq (.meter fs (guardArm c flag exit)) v))) := by
  apply before (.one ((step_live live).trans rfl)) (.one ((step_live live).trans rfl))
  apply (Prices.keep eq paid).run live
  intro t active mem
  apply before (Decompiler.High.Track.Repeat.beginTest active) (Decompiler.High.Track.Repeat.beginTest active)
  apply scalar ok active eq.below
  intro w _
  cases w with
  | boolean actual =>
    by_cases hit : actual = flag
    · subst actual
      apply before (Decompiler.High.Track.Repeat.accept active) (Decompiler.High.Track.Repeat.accept active)
      exact before (.one ((step_live active).trans rfl)) (.one ((step_live active).trans rfl))
        (next active mem)
    · have other : actual = !flag := by cases flag <;> cases actual <;> simp_all
      subst actual
      exact before (Decompiler.High.Track.Repeat.reject active) (Decompiler.High.Track.Repeat.reject active) (stop active eq)
  | _ => exact stuck active active (by cases flag <;> rw [step_live active] <;> rfl)

end Decompiler.High.Track.Choice
