import Decompiler.High.Track.LoopFrame
import Decompiler.High.Simplify.Deliver

namespace Decompiler.High.Track.Scoped
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Simplify.names_added from Decompiler.High.Simplify.Deliver

/-- The body may update any owned local. Drop only the newly bound names
    and forward the current values of the enclosing locals on either exit. -/
private theorem Resume.pop {d n src x a b inside names}
    (next : Resume d n src x a b inside names) (extra : Names) :
    Resume d n src x (.pop extra.length::a) (.pop extra.length::b) inside (extra++names) := by
  have drop {ys : Locals} (h : ys.map Prod.fst = extra++names) :
      (ys++x).drop extra.length = ys.drop extra.length ++ x ∧
      (ys.drop extra.length).map Prod.fst = names := by
    have len := congrArg List.length h
    simp only [List.length_map,List.length_append] at len
    refine ⟨List.drop_append_of_le_length (by rw [len]; exact Nat.le_add_right ..),?_⟩
    rw [List.map_drop,h,List.drop_left]
  constructor
  · intro s ys vs r h
    apply Follows.step (liveStep r rfl) (liveStep r rfl)
    rw [(drop h).1]
    exact next.values r (drop h).2
  · intro s ys result active r h
    apply Follows.step (liveStep r rfl) (liveStep r rfl)
    rw [(drop h).1]
    exact next.transfer active r (drop h).2

theorem Cert.bind {inside names e u w} {ns : List (Option Nat)} (first : Cert inside names e)
    (body : Cert inside (ns.filterMap id ++ names) u) : Cert inside names (.bind w ns e u) := by
  intro d n src s x ys a b r h next
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  refine first r h ⟨?_,?_⟩
  · intro t zs vs rt hz
    by_cases fits : ns.length == (valuesFor ns vs).length
    · let extra := added ns (valuesFor ns vs)
      have enter (ks) : d.step (machine t (zs++x) (.bind ns u::ks) (.values vs)) =
          some (machine t ((extra++zs)++x) (.pop extra.length::ks) (.eval u),[]) := by
        rw [step_live rt.live,bindStep]
        simp [fits,guard,extra]
      apply Follows.step (enter a) (enter b)
      have keys : extra.map Prod.fst = ns.filterMap id :=
        Decompiler.High.Simplify.names_added _ _ (eq_of_beq fits)
      rw [← keys] at body
      refine body (ys := extra++zs) rt (by rw [List.map_append,hz]) ?_
      simpa only [List.length_map] using next.pop (extra.map Prod.fst)
    · refine Follows.ofRun (Run.stuck rt.live rt.live ?_)
      rw [step_live rt.live,bindStep]
      simp [fits,guard]
  · intro t zs result active rt hz
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (next.transfer active rt hz)

theorem Cert.seq {inside names e u} (first : Cert inside names e) (body : Cert inside names u) :
    Cert inside names (.seq e u) := by
  intro d n src s x ys a b r h next
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  refine first r h ⟨?_,?_⟩
  · intro t zs vs rt hz
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (body rt hz next)
  · intro t zs result active rt hz
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (next.transfer active rt hz)

private theorem Cert.choice {inside names c e u source} (cond : Cert inside names c)
    (yes : Cert inside names e) (no : Cert inside names u) (enter : Erase.Chooses source c e u) :
    Cert inside names source := by
  intro d n src s x ys a b r h next
  apply Follows.step (liveStep r (enter ..)) (liveStep r (enter ..))
  refine cond r h ⟨?_,?_⟩
  · intro t zs vs rt hz
    rcases vs with _|⟨val,_|⟨_,_⟩⟩ <;>
      try exact Follows.ofRun (Run.stuck rt.live rt.live (liveStep rt rfl))
    all_goals cases val <;> try exact Follows.ofRun (Run.stuck rt.live rt.live (liveStep rt rfl))
    rename_i flag
    cases flag
    · exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (no rt hz next)
    · exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (yes rt hz next)
  · intro t zs result active rt hz
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (next.transfer active rt hz)

theorem Cert.branch {inside names c e u} (cond : Cert inside names c)
    (yes : Cert inside names e) (no : Cert inside names u) : Cert inside names (.branch c e u) :=
  cond.choice yes no (fun _ _ _ _ => rfl)

private theorem shortCircuit {inside names} (flag : Bool) :
    Cert inside names (.literal (.boolean flag)) := by
  intro d n src s x ys a b r h next
  exact Follows.step (liveStep r rfl) (liveStep r rfl) (next.values r h)

theorem Cert.andThen {inside names c e} (cond : Cert inside names c) (rhs : Cert inside names e) :
    Cert inside names (.andThen c e) :=
  cond.choice rhs (shortCircuit false) (fun _ _ _ _ => rfl)

theorem Cert.orElse {inside names c e} (cond : Cert inside names c) (rhs : Cert inside names e) :
    Cert inside names (.orElse c e) :=
  cond.choice (shortCircuit true) rhs (fun _ _ _ _ => rfl)

theorem Cert.meter {inside names fees e} (part : Cert inside names e) :
    Cert inside names (.meter fees e) := by
  intro d n src s x ys a b r h next
  induction fees generalizing s with
  | nil => exact Follows.step (liveStep r rfl) (liveStep r rfl) (part r h next)
  | cons fee fs ih =>
    have go (ks) : d.step (machine s (ys++x) ks (.eval (.meter (fee::fs) e))) =
        (do let t ← charge (ys++x) s fee
            some (machine t (ys++x) ks (.eval (.meter fs e)),observeExit t)) := liveStep r rfl
    cases hit : charge (ys++x) s fee with
    | none => exact Follows.ofRun (Run.stuck r.live r.live (by rw [go,hit]; rfl))
    | some t =>
      have left := go a
      have right := go b
      rw [hit] at left right
      apply Follows.step left right
      cases live : t.isDone with
      | true => exact Follows.ofRun (Run.endAt live live)
      | false => exact ih ((priceFrame r hit).2 live).1

end Decompiler.High.Track.Scoped
