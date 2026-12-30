import Decompiler.High.Simplify.Counter
import Decompiler.High.Simplify.Stack

/-!
A successful assignment at the end of a while body already reaches the
next iteration. Preserve the binding's reply packing and the original
stuck state for every other result shape.
-/
namespace Decompiler.High.Simplify.Counter
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured

variable (p : Counter) {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {w z : Scalar} {vs : List Scalar}

inductive AnyStart (p : Counter) (x y : Locals) (a b : List Kont) : Machine → Machine → Prop where
  | start {s : State} {w : Scalar} : AnyStart p x y a b
      (machine s ((p.index,w)::x) a (.runLoop (.repeatBody p.original)))
      (machine s ((p.index,w)::y) b (.runLoop (.repeatBody p.iterationBody)))

def boundValue : List Scalar → Option Scalar
  | [v] => some v
  | [.boolean ok,.bytes data] => some (.reply ok data)
  | _ => none

private theorem binding {e : Expr} (live : s.isDone = false) :
    d.step (machine s x (.bind [some p.temp] e::a) (.values vs)) =
      (boundValue vs).map (fun v => (machine s ((p.temp,v)::x) (.pop 1::a) (.eval e),[])) := by
  rw [step_live live]
  rcases vs with _|⟨v,_|⟨u,_|⟨_,_⟩⟩⟩
  · rfl
  · cases v <;> rfl
  · cases v <;> first | rfl | cases u <;> rfl
  · cases v <;> first | rfl | cases u <;> rfl

private theorem now {c : Control} {m : Machine} (live : s.isDone = false)
    (step : transition d (machine s x a c) = some (m,[])) :
    Silent d (machine s x a c) m := .one ((step_live live).trans step)

/-- In a shadowing binding the assignment updates the temporary itself.
    Dropping it then exposes the original counter. -/
def nextValue (w z : Scalar) := if p.index == p.temp then w else z

private theorem set (live : s.isDone = false) :
    Silent d (machine s ((p.temp,z)::(p.index,w)::x) a (.eval p.assign))
      (machine s ((p.temp,z)::(p.index,p.nextValue w z)::x) a (.values [.unit])) := by
  apply Silent.then (now live rfl)
  have get : d.step (machine s ((p.temp,z)::(p.index,w)::x)
      (.assign p.index::a) (.eval (.var p.temp))) =
      some (machine s ((p.temp,z)::(p.index,w)::x) (.assign p.index::a) (.values [z]),[]) := by
    rw [step_live live]
    have read : List.lookup p.temp ((p.temp,z)::(p.index,w)::x) = some z := by simp
    change (do let u ← List.lookup p.temp ((p.temp,z)::(p.index,w)::x)
               some (machine s ((p.temp,z)::(p.index,w)::x) (.assign p.index::a) (.values [u]),[])) = _
    rw [read]; rfl
  apply Silent.then (.one get)
  apply now live
  rw [Simplify.update.step,Simplify.update.cons,nextValue]
  split
  · rfl
  · rw [Simplify.update.cons,beq_self_eq_true]
    rfl

private theorem explicit (live : s.isDone = false) :
    Silent d (machine s ((p.temp,z)::(p.index,w)::x)
        (.pop 1::.boundary (.repeatBody p.original)::a) (.eval p.update))
      (machine s ((p.index,p.nextValue w z)::x) a (.runLoop (.repeatBody p.original))) := by
  apply Silent.then (now live rfl)
  apply Silent.then (p.set live)
  apply Silent.then (now live rfl)
  apply Silent.then (now live rfl)
  exact (now live rfl).then (now live rfl)

private theorem implicitStep (live : s.isDone = false) :
    Silent d (machine s ((p.temp,z)::(p.index,w)::y)
        (.pop 1::.boundary (.repeatBody p.iterationBody)::b) (.eval p.assign))
      (machine s ((p.index,p.nextValue w z)::y) b (.runLoop (.repeatBody p.iterationBody))) := by
  apply Silent.then (p.set live)
  exact (now live rfl).then (now live rfl)

/-- The binding supplies progress on both machines. Neither back edge
    changes the EVM state or emits an event. -/
theorem advanceSteps (live : s.isDone = false) (read : boundValue vs = some z) :
    Segment (language d)
      (machine s ((p.index,w)::x) (p.frame p.original a) (.values vs)) []
      (machine s ((p.index,p.nextValue w z)::x) a (.runLoop (.repeatBody p.original))) ∧
    Segment (language d')
      (machine s ((p.index,w)::y) (p.advanceFrame b) (.values vs)) []
      (machine s ((p.index,p.nextValue w z)::y) b (.runLoop (.repeatBody p.iterationBody))) := by
  have put (doc env ks e) :
      Document.step doc (machine s env (.bind [some p.temp] e::ks) (.values vs)) =
        some (machine s ((p.temp,z)::env) (.pop 1::ks) (.eval e),[]) := by
    rw [p.binding live,read]; rfl
  obtain ⟨n,left⟩ := p.explicit (d := d) (a := a) (x := x) (w := w) (z := z) live
  obtain ⟨m,right⟩ := p.implicitStep (d := d') (b := b) (y := y) (w := w) (z := z) live
  exact ⟨⟨n,.cons (put ..) left⟩,⟨m,.cons (put ..) right⟩⟩

theorem advance (live : s.isDone = false) :
    d.step (machine s ((p.index,w)::x) (p.frame p.original a) (.values vs)) = none ∨
    Both d d' (p.AnyStart x y a b)
      (machine s ((p.index,w)::x) (p.frame p.original a) (.values vs))
      (machine s ((p.index,w)::y) (p.advanceFrame b) (.values vs)) := by
  cases read : boundValue vs with
  | none =>
    left
    rw [frame,p.binding live,read]; rfl
  | some z =>
    obtain ⟨left,right⟩ := p.advanceSteps (d := d) (d' := d') (x := x) (y := y)
      (a := a) (b := b) (w := w) live read
    exact .inr ⟨_,_,left,right,live,live,.success .start⟩

end Decompiler.High.Simplify.Counter
