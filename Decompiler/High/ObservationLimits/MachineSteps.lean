import Decompiler.High.ObservationLimits.PrimitiveSteps
import EvmLang.Machine

/-!
The invariant constrains only which control can make progress. It does
not discard child transitions or assume that a child obeys the high
language. A real child must be preceded by a recorded attempt.
-/
namespace Decompiler.High.ObservationLimits
open EvmSemantics EVM EvmLang EvmLang.High
open private EvmLang.High.operation from EvmLang.Native
open private EvmLang.High.silent EvmLang.High.applyTarget EvmLang.High.beginExpr
  EvmLang.High.deliver EvmLang.High.transfer from EvmLang.Machine

/-- Until an attempt is seen, a child control can only carry an
    operation that the nested interpreter rejects immediately. -/
def Initial : Control → Prop
  | .child name => Blocked (EvmLang.High.operation name)
  | _ => True

def CheckedStep : Transition → Prop
  | none => True
  | some (m,es) => Checked (Initial m.control) es

private theorem silent_checked {m : Machine} (h : Initial m.control) : CheckedStep (EvmLang.High.silent m) :=
  Checked.empty h

private theorem bind_checked {α : Type} {x : Option α} {f : α → Transition}
    (all : ∀ a, CheckedStep (f a)) : CheckedStep (x >>= f) := by
  cases x with
  | none => trivial
  | some a => exact all a

private theorem prim_checked (m : Machine) (name : String) (vs : List Scalar) :
    CheckedStep (afterNative m name (native name vs m.evm)) := by
  cases answer : native name vs m.evm with
  | none => trivial
  | some r =>
    obtain ⟨s,values,es⟩ := r
    change Checked (Initial (if s.callStack.isEmpty then .values values else .child name)) es
    apply (native_checked answer).map
    intro guard
    split
    · trivial
    · exact guard

private theorem target_checked (d : Document) (m : Machine) (t : Target) (vs : List Scalar) :
    CheckedStep (EvmLang.High.applyTarget d m t vs) := by
  cases t with
  | tuple => exact silent_checked (by trivial)
  | prim name fields =>
    simp only [EvmLang.High.applyTarget]
    split
    · apply bind_checked
      intro v
      exact silent_checked (by trivial)
    · apply bind_checked
      intro _
      exact prim_checked ..
  | fn n =>
    simp only [EvmLang.High.applyTarget]
    apply bind_checked
    intro fn
    apply bind_checked
    intro _
    exact silent_checked (by trivial)

private theorem begin_checked (m : Machine) (e : Expr) : CheckedStep (EvmLang.High.beginExpr m e) := by
  unfold EvmLang.High.beginExpr
  split
  all_goals first
    | exact silent_checked (by trivial)
    | (apply bind_checked
       intro x
       exact silent_checked (by trivial))
    | (apply bind_checked
       intro x
       exact Checked.exit x True.intro)

private theorem deliver_checked (m : Machine) (k : Kont) (vs : List Scalar) :
    CheckedStep (EvmLang.High.deliver m k vs) := by
  unfold EvmLang.High.deliver
  split
  all_goals first
    | exact silent_checked (by trivial)
    | (apply bind_checked
       intro _
       exact silent_checked (by trivial))
    | skip
  all_goals
    split
    all_goals first
      | trivial
      | exact silent_checked (by trivial)
      | (apply bind_checked
         intro _
         exact silent_checked (by trivial))

private theorem transfer_checked (m : Machine) (h : Initial m.control) (k : Kont)
    (result : Option (List Scalar)) : CheckedStep (EvmLang.High.transfer m k result) := by
  cases k <;> cases result <;> first
    | trivial
    | exact silent_checked (by trivial)
    | exact silent_checked (by exact h)

private theorem dispatch_checked (m : Machine) :
    CheckedStep (do
      let (s,events) ← dispatchPrecompile m.evm
      return ({m with evm := s, control := .values []},events)) := by
  unfold dispatchPrecompile
  split
  · exact Checked.exit _ True.intro
  · trivial

private theorem transition_checked (d : Document) (m : Machine) (h : Initial m.control) :
    CheckedStep (transition d m) := by
  cases c : m.control with
  | start e =>
    simp only [transition,c]
    split
    · exact dispatch_checked m
    · exact silent_checked (by trivial)
  | eval e => simpa only [transition,c] using begin_checked m e
  | values vs =>
    simp only [transition,c]
    cases m.stack with
    | nil => trivial
    | cons k ks => exact deliver_checked {m with stack := ks} k vs
  | args t rev args =>
    simp only [transition,c]
    cases args with
    | nil => exact target_checked d m t rev.reverse
    | cons => exact silent_checked (by trivial)
  | runLoop mode =>
    simp only [transition,c]
    cases mode with
    | repeatBody => exact silent_checked (by trivial)
    | range =>
      simp only
      split <;> exact silent_checked (by trivial)
  | transfer result =>
    simp only [transition,c]
    cases m.stack with
    | nil => trivial
    | cons k ks => exact transfer_checked {m with stack := ks,control := .transfer result} True.intro k result
  | child name =>
    simp only [transition,c]
    rw [c] at h
    change Blocked (EvmLang.High.operation name) at h
    rw [nested_blocked _ h]
    trivial

theorem step_checked {d : Document} {m t : Machine} {es : List Event}
    (h : Initial m.control) (step : d.step m = some (t,es)) :
    Checked (Initial t.control) es := by
  have valid := transition_checked d m h
  unfold Document.step at step
  split at step
  · contradiction
  · rw [step] at valid
    exact valid

end Decompiler.High.ObservationLimits
