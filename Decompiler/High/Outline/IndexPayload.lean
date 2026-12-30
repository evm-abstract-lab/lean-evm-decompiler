import Batteries.Tactic.OpenPrivate
import Decompiler.High.Simplify.Stack
import Decompiler.High.Outline.IndexLoop

namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {d d' : Document} {s : State} {m : ByteArray} {x y : Locals} {a b : List Kont}
    {rel : Machine → Machine → Prop}

/-- Release each private binding while keeping the result for the enclosing loop. -/
private theorem release {z : Locals} {vs : List Scalar} (live : s.isDone = false) (k : Nat) :
    Silent d (machine s z (List.replicate k (.pop 1) ++ a) (.values vs))
      (machine s (z.drop k) a (.values vs)) := by
  induction k generalizing z with
  | zero => exact ⟨0,.nil _⟩
  | succ k ih =>
    have step : d.step (machine s z (List.replicate (k+1) (.pop 1) ++ a) (.values vs)) =
        some (machine s (z.drop 1) (List.replicate k (.pop 1) ++ a) (.values vs),[]) := by
      rw [step_live live,List.replicate_succ]; rfl
    simpa only [List.drop_drop,Nat.one_add] using (Silent.one step).then (ih (z := z.drop 1))

open private Decompiler.High.Simplify.otherNames from Decompiler.High.Simplify.Stack

private theorem apart {ls rs out prev ρ} (code : Lowering prev ρ ls out rs)
    (k : Nat) (small : k < ρ.next) (diff : ρ.current ≠ k) : out.current ≠ k := by
  induction code with
  | nil => exact diff
  | @cons prev ρ out line ls rs t _ ih =>
    obtain ⟨name,fs,e⟩ := line
    cases name with
    | some => exact ih (Nat.lt_succ_of_lt small) diff
    | none => exact ih (Nat.lt_succ_of_lt small) (Nat.ne_of_lt small).symm

private theorem writeBelow {n : Nat} {v : Scalar} {z z' : Locals} (xs : Locals)
    (fresh : ∀ p ∈ xs, n < p.1) (write : Simplify.update.run n v z = some z') :
    Simplify.update.run n v (xs ++ z) = some (xs ++ z') := by
  induction xs with
  | nil => exact write
  | cons p rest ih =>
    obtain ⟨k,w⟩ := p
    have diff : n ≠ k := Nat.ne_of_lt (fresh _ List.mem_cons_self)
    rw [List.cons_append,Simplify.update.cons,beq_eq_false_iff_ne.mpr diff,ite_eq_right (by decide),
      ih (fun p hp => fresh p (List.mem_cons_of_mem _ hp))]
    rfl

private def imageSet (k i : Nat) := Expr.assign (k+1) (.var i)

private theorem written {k i : Nat} {old : Scalar} {out : ByteArray} (next : Scalar)
    (privateVars : Locals) (live : s.isDone = false)
    (fresh : ∀ p ∈ privateVars, k+1 < p.1) (distinct : i ≠ k)
    (hit : (privateVars ++ locals k old m y).lookup i = some (contents out)) :
    Silent d (machine s (privateVars ++ locals k old m y) (.assign k::.next (imageSet k i)::b)
      (.values [next]))
      (machine s (privateVars ++ locals k next out y) b (.values [.unit])) := by
  let word := privateVars ++ locals k next m y
  have first : Simplify.update.run k next (privateVars ++ locals k old m y) = some word := by
    apply writeBelow privateVars (fun p hp => Nat.lt_of_succ_lt (fresh p hp))
    simp [locals,Simplify.update.cons]
  have read : word.lookup i = some (contents out) :=
    (Decompiler.High.Simplify.otherNames first distinct).symm.trans hit
  have second : Simplify.update.run (k+1) (contents out) word =
      some (privateVars ++ locals k next out y) := by
    apply writeBelow privateVars fresh
    simp [locals,Simplify.update.cons]
  let rest := Kont.next (imageSet k i)::b
  have put : d.step (machine s (privateVars ++ locals k old m y) (.assign k::rest) (.values [next])) =
      some (machine s word rest (.values [.unit]),[]) := by
    rw [step_live live,Simplify.update.step,first]; rfl
  have take : d.step (machine s word (.assign (k+1)::b) (.eval (.var i))) =
      some (machine s word (.assign (k+1)::b) (.values [contents out]),[]) := by
    rw [step_live live]
    change (do let v ← word.lookup i
               some (machine s word (.assign (k+1)::b) (.values [v]),[])) = _
    rw [read]; rfl
  refine (Silent.one put).then ((Silent.one (b := machine s word b (.eval (imageSet k i))) ?_).then
    ((Silent.one ?_).then ((Silent.one take).then (.one ?_))))
  · rw [step_live live]; rfl
  · rw [step_live live]; rfl
  · rw [step_live live,Simplify.update.step,second]; rfl

/-- Pay the back-edge charges before computing the next index. Keep
    the latest image in a separate local until that computation succeeds.
    Pop all private bindings, leaving both updates in the outer scope. -/
theorem payload {ρ out : Names} {ls rs : List Line} {fs gs : List Fee} {e : Expr}
    {k : Nat} {old : Scalar} (code : Lowers ρ ls out rs) (prices : Prices out fs gs)
    (v : Value out e) (image : out.image = true) (live : s.isDone = false)
    (h : Matches ρ x (locals k old m y) m) (small : k+1 < ρ.next) (diff : ρ.current ≠ k)
    (done : ∀ t : State, t.isDone = false → ∀ (w : Scalar) (mem : ByteArray), Pair d d' rel
      (machine (withMemory t mem) x a (.values [w]))
      (machine t (locals k w mem y) b (.values [.unit]))) :
    Pair d d' rel (machine (withMemory s m) x a (.eval (block ls (Meters fs e))))
      (machine s (locals k old m y) b (.eval (block rs (change k out.current (Meters gs v.term))))) := by
  apply code.freshFrames live h false (by simp)
  intro t active _ xs z mem fresh _ _ matched
  let ks := List.replicate rs.length (Kont.pop 1) ++ b
  let rhs := Meters gs v.term
  let rest := Kont.next (imageSet k out.current)::ks
  have begin : d'.step (machine t z ks (.eval (change k out.current rhs))) =
      some (machine t z rest (.eval (.assign k rhs)),[]) := by rw [step_live active]; rfl
  have assign : d'.step (machine t z rest (.eval (.assign k rhs))) =
      some (machine t z (.assign k::rest) (.eval rhs),[]) := by rw [step_live active]; rfl
  apply before ⟨0,.nil _⟩ ((Silent.one begin).then (.one assign))
  apply prices.run matched.lookup active
  intro u ready _
  apply Outline.value ready matched v
  intro next
  obtain ⟨more,rfl,count,above⟩ := fresh
  have free : ∀ p ∈ more, k+1 < p.1 := fun p hp => Nat.lt_of_lt_of_le small (above p hp)
  have separate := apart code k (Nat.lt_of_succ_lt small) diff
  have set := written (d := d') (b := ks) next more ready free separate (matched.buffer image)
  apply before (release (s := withMemory u mem) ready xs.length) (set.then (release ready rs.length))
  rw [List.drop_left,← count,List.drop_left]
  exact done u ready next mem

end Decompiler.High.Outline.IndexLoop
