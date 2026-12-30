import Decompiler.High.Track.Common
import Decompiler.High.Track.LoopScan

namespace Decompiler.High.Track.Common
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

variable {q : Table} {e u v : EvmLang.High.Expr} {names : List (Option Nat)}

/-- The scoped computation restores the outer locals. Both runs resume
    with the same memory, which may differ from the initial memory. -/
private theorem unchanged (h : Scoped.Cert false [] e) :
    Prefix (available q) e e (fun m x _ => available q m x) := by
  intro src d s x a b r pre after
  refine h.keep (m := s.memory) r rfl (by simp) ?_
  intro t m vs _ ready eq
  subst m
  exact after ready pre

/-- Every installed name is above the retained key and all its operands.
    Lookup equality also preserves a failed computation. -/
private theorem kept {m : ByteArray} {x : Locals} (pre : available q m x) (vs : List Scalar) :
    available (keep q names) m (added names vs ++ x) := by
  intro k rhs mem
  obtain ⟨old,above⟩ := List.mem_filter.mp mem
  obtain ⟨pure,value⟩ := pre k rhs old
  have lookup (i : Nat) (low : i ≤ k) : (added names vs ++ x).lookup i = x.lookup i := by
    clear mem
    induction names generalizing vs with
    | nil => rfl
    | cons name ns ih =>
      obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp above
      cases vs with
      | nil => rfl
      | cons w ws =>
        cases name with
        | none => exact ih ws rest
        | some n =>
          have high : k < n := of_decide_eq_true head
          have miss : (i == n) = false :=
            beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_le_of_lt low high))
          change ((n,w)::(added ns ws ++ x)).lookup i = x.lookup i
          simpa [List.lookup,miss] using ih ws rest
  refine ⟨pure,?_⟩
  rw [lookup k (Nat.le_refl k),value]
  exact Simplify.compute_congr (fun i lt => (lookup i (Nat.le_of_lt lt)).symm) rhs pure

section
/-- On return, both continuations receive the same values and state
    with the caller's exact locals. -/
abbrev Gives (q : Table) (e f : EvmLang.High.Expr) :=
  Prefix (available q) e f (fun _ _ _ => True)

variable {ns : List (Option Nat)} {f : EvmLang.High.Expr}

theorem Gives.same (h : Scoped.Cert false [] e) : Gives q e e := by
  intro src d s x a b r pre after
  exact unchanged h r pre (fun ready _ => after ready trivial)

/-- Availability depends only on the restored locals, even when the
    prefix changes memory. -/
private theorem Gives.preserves (head : Gives q e f) :
    Prefix (available q) e f (fun m x _ => available q m x) := by
  intro src d s x a b r pre after
  exact head r pre (fun ready _ => after ready pre)

/-- Both bodies start after reply packing and the arity check, with a
    pending pop for exactly the named results. -/
private theorem bindingRun {src : ByteArray} {d : Document} {s : State} {x : Locals}
    {a b : List Kont} (head : Gives q e f) (r : Ready src s) (pre : available q s.memory x)
    (body : ∀ {t} {extra : Locals}, Ready src t → available (keep q ns) t.memory (extra ++ x) →
      Run d (machine t (extra ++ x) (.pop extra.length::a) (.eval u))
        (machine t (extra ++ x) (.pop extra.length::b) (.eval v))) :
    Run d (machine s x a (.eval (.bind false ns e u)))
      (machine s x b (.eval (.bind false ns f v))) := by
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply head.preserves r pre
  intro t vs ready held
  by_cases fits : ns.length == (valuesFor ns vs).length
  · let extra := added ns (valuesFor ns vs)
    have enter (ks term) : d.step (machine t x (.bind ns term::ks) (.values vs)) =
        some (machine t (extra ++ x) (.pop extra.length::ks) (.eval term),[]) := by
      rw [step_live ready.live,bindStep]
      simp [fits,guard,extra]
    exact Run.step (enter a u) (enter b v) (body ready (kept held _))
  · refine Run.stuck ready.live ready.live ?_
    rw [step_live ready.live,bindStep]
    simp [fits,guard]

theorem Gives.binding (head : Gives q e f) (tail : Gives (keep q ns) u v) :
    Gives q (.bind false ns e u) (.bind false ns f v) := by
  intro src d s x a b r pre after
  apply bindingRun head r pre
  intro t extra ready held
  apply tail ready held
  intro z vs live result
  apply Run.step (liveStep live rfl) (liveStep live rfl)
  rw [List.drop_left]
  exact after live result

theorem Gives.seq (head : Gives q e f) (tail : Gives q u v) :
    Gives q (.seq e u) (.seq f v) := by
  intro src d s x a b r pre after
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply head.preserves r pre
  intro t vs ready held
  exact Run.step (liveStep ready rfl) (liveStep ready rfl) (tail ready held after)

theorem Safe.binding (head : Gives q e f) (tail : Safe (keep q ns) u v) :
    Safe q (.bind false ns e u) (.bind false ns f v) := by
  intro src d s x a b r pre same
  apply bindingRun head r pre
  intro t extra ready held
  exact tail ready held (fun eq => by rw [same eq])

theorem Safe.seq (head : Gives q e f) (tail : Safe q u v) :
    Safe q (.seq e u) (.seq f v) := by
  exact Tail.seq (R := available q) head.preserves (fun held => held) tail

end

end Decompiler.High.Track.Common
