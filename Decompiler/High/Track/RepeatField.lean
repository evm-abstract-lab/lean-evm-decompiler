import Decompiler.High.Track.RepeatSteps
import Decompiler.High.Track.RepeatFacts
import Decompiler.High.Track.RepeatValues
import Decompiler.High.Track.Independent

/-!
Carry earlier guard facts through an unchanged native read. Both machines
execute the read and bind its result. The table learns nothing about the
new word, so even reads of mutable fields can be crossed.
-/
namespace Decompiler.High.Track.Repeat
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before beginBoth stuck)
open private Decompiler.High.Track.reads from Decompiler.High.Track.Independent

/-- Unlike the source translation, a repeat fragment has no `Ready`
    hypothesis. Use the current fork's cost and the actual native guard. -/
private theorem readNative (r : Flow.Read) {s : State} (live : s.isDone = false)
    (top : s.callStack = []) :
    let input := {s with stack := []}
    let cost := Gas.baseCost s.fork r.op
    native r.name [] s =
      if cost ≤ s.gasAvailable then
        some (raw (deduct s cost) (s.pc+1) [],[.uint (r.value s)],[])
      else some (fault input,[],observeExit (fault input)) := by
  have running : s.halt = .Running := by
    cases h : s.halt <;> simp_all [State.isDone,State.isHalted,State.isRunning]
  let input := {s with stack := []}
  let cost := Gas.baseCost s.fork r.op
  let paid := (deduct input cost).replaceStackAndIncrPC [r.value s]
  have dispatch : native r.name [] s =
      collect r.op (applyOperation r.op input) (observeExit (applyOperation r.op input)) := by
    cases s
    simp only at top running
    subst_vars
    cases r <;> rfl
  have execute : applyOperation r.op input =
      if cost ≤ s.gasAvailable then paid else fault input := by
    change applyOperation r.op input =
      if Gas.baseCost input.fork r.op ≤ input.gasAvailable then paid else fault input
    unfold applyOperation
    dsimp only
    split
    · cases r <;> rfl
    · rfl
  dsimp only
  rw [dispatch,execute]
  split
  · have active : paid.isRunning = true := by
      change s.isRunning = true
      simp [State.isRunning,running]
    have quiet : observeExit paid = [] := by simp [observeExit,show paid.isDone = false from live]
    have stack : paid.callStack = [] := top
    have got : collect r.op paid [] = some ({paid with stack := []},[.uint (r.value s)],[]) := by
      simp only [collect,stack,List.isEmpty_nil,active,Bool.true_and,ite_true]
      cases r <;> rfl
    rw [quiet,got]
    rfl
  · have stopped : (fault input).isRunning = false := rfl
    simp only [collect,stopped,Bool.and_false,Bool.false_eq_true,ite_false]
    rfl

private def Field (e : EvmLang.High.Expr) : Prop :=
  ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont} {R : Machine → Machine → Prop},
    s.isDone = false → Scope.agree {} x y →
    (∀ {t : State} {w : UInt256}, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.values [.uint w])) (machine t y b (.values [.uint w]))) →
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval e))

/-- The primitive itself reads no lexical names. Any prices on the
    path to it are checked in their own scope. -/
private theorem getter (r : Flow.Read) {d d' : Document} {s : State}
    {x y : Locals} {a b : List Kont} {R : Machine → Machine → Prop}
    (live : s.isDone = false)
    (next : ∀ {t : State} {w : UInt256}, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.values [.uint w])) (machine t y b (.values [.uint w]))) :
    Pair d d' R (machine s x a (.eval (.apply r.name [] [])))
      (machine s y b (.eval (.apply r.name [] []))) := by
  let c := Control.args (.prim r.name []) [] []
  have start (doc env ks) : Document.step doc (machine s env ks (.eval (.apply r.name [] []))) =
      some (machine s env ks c,[]) := by rw [step_live live]; rfl
  apply before (.one (start d x a)) (.one (start d' y b))
  have step (doc env ks) : Document.step doc (machine s env ks c) =
      afterNative (machine s env ks c) r.name (native r.name [] s) :=
    (step_live live).trans (r.rule.enters doc s env ks [])
  cases top : s.callStack with
  | cons frame rest =>
    have refused : native r.name [] s = none := by
      cases s
      simp only at top
      subst_vars
      cases r <;> rfl
    exact stuck live live (by rw [step,refused]; rfl)
  | nil =>
    have returned {t : State} {vs es} (call : native r.name [] s = some (t,vs,es))
        (stack : t.callStack = []) (doc env ks) : Document.step doc (machine s env ks c) =
          some (machine t env ks (.values vs),es) := by
      rw [step,call]
      simp [afterNative,stack,machine]
    have call := readNative r live top
    dsimp only at call
    split at call
    · apply before (.one (returned call top d x a)) (.one (returned call top d' y b))
      exact next live rfl
    · have done : (fault {s with stack := []}).isDone = true := by
        simp [fault,State.isDone,State.isHalted,State.isRunning,top]
      exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,
        .exit (returned call top d x a) (returned call top d' y b) done done⟩

private def readNames := Decompiler.High.Track.reads.map Flow.Read.name

private def isField : EvmLang.High.Expr → Bool
  | .meter _ body => isField body
  | .apply name [] [] => readNames.contains name
  | _ => false
termination_by structural e => e

private theorem field_ok {e : EvmLang.High.Expr} (ok : isField e = true) : Field e := by
  cases e <;> try contradiction
  case meter fs body =>
    intro d d' s x y a b R live eq next
    apply priced live eq
    intro t active mem
    apply field_ok (e := body) ok active eq
    intro z w running same
    exact next running (same.trans mem)
  case apply name fields args =>
    cases fields <;> try contradiction
    cases args <;> try contradiction
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp ok)
    intro d d' s x y a b R live _ next
    exact getter r live next
termination_by structural e

private theorem keep {q : Facts.Context} {n : Nat} {m : ByteArray} {x : Locals}
    (fresh : n ∉ q.used) (pre : Facts.Holds q m x) (v : Scalar) :
    Facts.Holds q m ((n,v)::x) := by
  intro y same
  apply pre y
  intro i used
  have ne : i ≠ n := fun h => fresh (h ▸ used)
  simpa [List.lookup,beq_eq_false_iff_ne.mpr ne] using same i used

/-- Preserve the context only when the binding leaves all protected
    names visible. Keep every meter on the original right-hand side. -/
def readThrough? (q : Facts.Context) (n : Nat) (e : EvmLang.High.Expr) :
    Option (PLift (Delivers (Facts.Holds q) (Facts.Holds q) [n] e)) :=
  if ok : isField e = true ∧ n ∉ q.used then
    some ⟨⟨by
      intro d d' s x y a b R live eq pre next
      apply field_ok ok.1 live eq
      intro t w active mem
      exact next (vs := [.uint w]) active rfl (by rw [mem]; exact keep ok.2 pre _)⟩⟩
  else none

/-- Every nullary read is recognized under zero or more price lists,
    exactly when its destination is unprotected. -/
private theorem readThrough?_read (q : Facts.Context) (n : Nat) (r : Flow.Read)
    (prices : List (List Fee)) :
    (readThrough? q n (prices.foldr Expr.meter (.apply r.name [] []))).isSome = true ↔
      n ∉ q.used := by
  have hit : isField (prices.foldr Expr.meter (.apply r.name [] [])) = true := by
    induction prices with
    | nil => cases r <;> rfl
    | cons _ _ ih => exact ih
  unfold readThrough?
  split <;> simp_all

end Decompiler.High.Track.Repeat
