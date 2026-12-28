import Decompiler.High.Track.EnvGroup
import Decompiler.High.Simplify.Deliver

namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

variable {q : Names} {u v e f : EvmLang.High.Expr} {out : Option Key} {ns : List (Option Nat)}

/-- A discarded slot consumes a value without adding a local. Every named
    slot misses the tracked names, so the same facts hold across the pop
    even when the body returns in a different state. -/
private theorem holds_added {s : State} {x : Locals} (unused : free q ns = true)
    (vs : List Scalar) : Holds q s (added ns vs ++ x) ↔ Holds q s x := by
  induction ns generalizing vs with
  | nil => rfl
  | cons name ns ih =>
    obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp unused
    cases vs with
    | nil => rfl
    | cons w ws =>
      cases name with
      | none => exact ih rest ws
      | some i =>
        change q.all (fun p => p.1 != i) = true at head
        have miss (n k) (mem : (n,k) ∈ q) : (n == i) = false :=
          beq_eq_false_iff_ne.mpr (bne_iff_ne.mp (List.all_eq_true.mp head _ mem))
        change Holds q s ((i,w)::(added ns ws ++ x)) ↔ Holds q s x
        rw [← ih rest ws]
        constructor <;> intro h n k mem <;> simpa [List.lookup,miss n k mem] using h n k mem

/-- Install the actual results on each side. Only a successful arity
    check can reach the body, with a pop for exactly the named slots. -/
private theorem groupRun {src : ByteArray} {d : Document} {s : State} {x : Locals}
    {a b : List Kont} (unused : free q ns = true) (first : Yields q e f)
    (r : Ready src s) (h : Holds q s x)
    (body : ∀ {t} {extra : Locals}, Ready src t → Holds q t (extra ++ x) →
      (∀ {z}, Holds q z (extra ++ x) → Holds q z x) →
      Run d (machine t (extra ++ x) (.pop extra.length::a) (.eval u))
        (machine t (extra ++ x) (.pop extra.length::b) (.eval v))) :
    Run d (machine s x a (.eval (.bind false ns e u)))
      (machine s x b (.eval (.bind false ns f v))) := by
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first r h
  intro t vs ready kept
  by_cases fits : ns.length == (valuesFor ns vs).length
  · let extra := added ns (valuesFor ns vs)
    have enter (ks term) : d.step (machine t x (.bind ns term::ks) (.values vs)) =
        some (machine t (extra ++ x) (.pop extra.length::ks) (.eval term),[]) := by
      rw [step_live ready.live,bindStep]
      simp [fits,guard,extra]
    have frame (z : State) : Holds q z (extra ++ x) ↔ Holds q z x := holds_added unused _
    exact Run.step (enter a u) (enter b v)
      (body ready ((frame t).mpr kept) (fun held => (frame _).mp held))
  · refine Run.stuck ready.live ready.live ?_
    rw [step_live ready.live,bindStep]
    simp [fits,guard]

theorem Safe.group (unused : free q ns = true) (first : Yields q e f) (tail : Safe q u v) :
    Safe q (.bind false ns e u) (.bind false ns f v) := by
  intro src d s x ks r h
  exact groupRun unused first r h (fun ready kept _ => tail ready kept)

theorem Yields.group (unused : free q ns = true) (first : Yields q e f) (tail : Yields q u v) :
    Yields q (.bind false ns e u) (.bind false ns f v) := by
  intro src d s x a b r h next
  apply groupRun unused first r h
  intro t extra ready kept restore
  apply tail ready kept
  intro z vs live held
  apply Run.step (liveStep live rfl) (liveStep live rfl)
  rw [List.drop_left]
  exact next live (restore held)

theorem Gives.group (unused : free q ns = true) (first : Yields q e f) (tail : Gives q u v out) :
    Gives q (.bind false ns e u) (.bind false ns f v) out := by
  intro src d s x a b r h next
  apply groupRun unused first r h
  intro t extra ready kept restore
  apply tail ready kept
  intro z w live held word
  apply Run.step (liveStep live rfl) (liveStep live rfl)
  rw [List.drop_left]
  exact next live (restore held) word

end Decompiler.High.Track.Decisions
