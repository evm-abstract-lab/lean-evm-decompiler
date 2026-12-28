import Decompiler.High.Track.LoopScan
import Decompiler.High.Track.Messages

/-!
Resume forward tracking across an unchanged computation with any number
of results. A scoped loop may replace the buffer but cannot assign an
outer local. A tuple of admissible terms also preserves the buffer.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

variable {q : Context} {e : EvmLang.High.Expr}

/-- The two final memories agree with one another. Neither need agree
    with the initial memory. The restored locals still satisfy both
    directions of the incoming lookup invariant, including snapshots. -/
theorem Scoped.Cert.forward (ok : Scoped.Cert false [] e) :
    Prefix q.holds e e (fun m x _ => ({q with buffer := [],sources := [],pristine := false} : Context).holds m x) := by
  intro src d s x a b r pre after
  refine ok.keep (m := s.memory) r rfl (by simp) ?_
  intro t m vs _ ready eq
  subst m
  exact after ready ⟨by simp [represents],pre.2,by simp [sourcesHold],by simp⟩

/-- Collect the actual operands in order. No claim about their number
    or type is needed until the binding frame consumes them. -/
theorem Prefix.tuple {es k} (ok : admissibleList true k es = true) :
    Prefix q.holds (.tuple es) (.tuple es) (fun m x _ => q.holds m x) := by
  intro src d s x a b r pre after
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply Scoped.Follows.complete
  intro n
  apply Scoped.arguments r ok
  intro vs _
  exact .ofRun (Run.step (liveStep r rfl) (liveStep r rfl) (after r pre))

namespace Transfer
open private forget from Decompiler.High.Track.Messages
open private Context.get_push from Decompiler.High.Track.Facts

/-- Install from the right, matching the order in which the leftmost
    named result shadows later results and any outer definition. -/
private theorem holds_added {m x} (pre : q.holds m x) (ns : List (Option Nat)) (vs : List Scalar)
    (fits : ns.length = vs.length) : (forget q ns).holds m (added ns vs ++ x) := by
  induction ns generalizing vs with
  | nil => exact pre
  | cons key ns ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have rest := ih vs (Nat.succ.inj fits)
      cases key with
      | none => exact rest
      | some n => exact Context.add rest n (i := .unknown) trivial

/-- Reuse the language's reply packing, arity check, ignored positions
    and pop count. The new names hide old facts even for duplicate keys. -/
def bindMany (ns : List (Option Nat)) (post : Context)
    (first : Prefix q.holds e e (fun m x _ => post.holds m x)) : Binding q ns e :=
  ⟨forget post ns,e,by
    intro dead u v tail src d s x a b r pre same
    apply Run.step (liveStep r rfl) (liveStep r rfl)
    apply first r pre
    intro t vs ready held
    by_cases fits : ns.length == (valuesFor ns vs).length
    · let extra := added ns (valuesFor ns vs)
      have enter (ks body) : d.step (machine t x (.bind ns body::ks) (.values vs)) =
          some (machine t (extra++x) (.pop extra.length::ks) (.eval body),[]) := by
        rw [step_live ready.live,bindStep]
        simp [fits,guard,extra]
      exact Run.step (enter a u) (enter b v)
        (tail ready (holds_added held ns _ (eq_of_beq fits)) (fun h => by rw [same h]))
    · refine Run.stuck ready.live ready.live ?_
      rw [step_live ready.live,bindStep]
      simp [fits,guard]⟩

/-- The executable transfer retains exactly the supplied buffer and all
    facts for names outside this binding, including immutable snapshots. -/
theorem bindMany_shape (ns : List (Option Nat)) (post : Context)
    (first : Prefix q.holds e e (fun m x _ => post.holds m x)) :
    let b := bindMany ns post first
    b.term = e ∧ b.next.buffer = post.buffer ∧
      ∀ n, b.next.get n = if some n ∈ ns then .unknown else post.get n := by
  simp only [bindMany, true_and]
  induction ns with
  | nil => simp [forget]
  | cons key ns ih =>
    cases key with
    | none => simpa [forget] using ih
    | some k =>
      constructor
      · exact ih.1
      · intro n
        rw [forget,Context.get_push,ih.2]
        by_cases eq : n = k <;> simp [eq]

end Transfer
end Decompiler.High.Track
