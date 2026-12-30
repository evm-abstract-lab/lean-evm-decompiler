import Decompiler.High.Track.Segment

/-!
Compose unchanged expressions while tracking the memory and locals at each
return. A transfer crosses ordinary frames until a loop handles it.
-/
namespace Decompiler.High.Track.Segment
open EvmLang EvmLang.High EvmSemantics EVM Flow Scoped
open Simplify (added valuesFor bindStep update step_live)

variable {m : ByteArray} {x : Locals} {Q : Post} {K : OnTransfer}
    {e u c : EvmLang.High.Expr}

theorem seq {R : Post} (head : Segment m x e R K)
    (rest : ∀ {t y vs}, R t y vs → Segment t y u Q K) : Segment m x (.seq e u) Q K := by
  intro src d n s a b r mem next transfer
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  refine head r mem ?_ ?_
  · intro t y vs rt post
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (rest post rt rfl next transfer)
  · intro t y v rt post
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (transfer rt post)

/-- Pop the named slots on either return path, keeping changes to outer locals. -/
theorem bind {R : Post} {ns : List (Option Nat)} {w} (head : Segment m x e R K)
    (rest : ∀ {t y vs}, R t y vs → (ns.length == (valuesFor ns vs).length) = true →
      let extra := added ns (valuesFor ns vs)
      Segment t (extra ++ y) u (fun p z vs => Q p (z.drop extra.length) vs)
        (fun p z res => K p (z.drop extra.length) res)) :
    Segment m x (.bind w ns e u) Q K := by
  intro src d n s a b r mem next transfer
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  refine head r mem ?_ ?_
  · intro t y vs rt post
    by_cases fits : ns.length == (valuesFor ns vs).length
    · let extra := added ns (valuesFor ns vs)
      have enter (ks) : d.step (machine t y (.bind ns u::ks) (.values vs)) =
          some (machine t (extra ++ y) (.pop extra.length::ks) (.eval u),[]) := by
        rw [step_live rt.live,bindStep]
        simp [fits,guard,extra]
      apply Follows.step (enter a) (enter b)
      refine rest post fits rt rfl ?_ ?_
      · intro p z vals rp h
        exact Follows.step (liveStep rp rfl) (liveStep rp rfl) (next rp h)
      · intro p z res rp h
        exact Follows.step (liveStep rp rfl) (liveStep rp rfl) (transfer rp h)
    · refine Follows.ofRun (Run.stuck rt.live rt.live ?_)
      rw [step_live rt.live,bindStep]
      simp [fits,guard]
  · intro t y v rt post
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (transfer rt post)

theorem meter (fs : List Fee) (part : Segment m x e Q K) : Segment m x (.meter fs e) Q K := by
  intro src d n s a b r mem next transfer
  induction fs generalizing s with
  | nil => exact Follows.step (liveStep r rfl) (liveStep r rfl) (part r mem next transfer)
  | cons fee fs ih =>
    have go (ks) : d.step (machine s x ks (.eval (.meter (fee::fs) e))) =
        (do let t ← charge x s fee
            some (machine t x ks (.eval (.meter fs e)),observeExit t)) := liveStep r rfl
    cases hit : charge x s fee with
    | none => exact Follows.ofRun (Run.stuck r.live r.live (by rw [go,hit]; rfl))
    | some t =>
      have left := go a
      have right := go b
      rw [hit] at left right
      apply Follows.step left right
      cases live : t.isDone with
      | true => exact Follows.ofRun (Run.endAt live live)
      | false =>
        obtain ⟨rt,kept⟩ := (priceFrame r hit).2 live
        exact ih rt (kept.trans mem)

theorem branch {R : Post} (cond : Segment m x c R K)
    (yes : ∀ {t y}, R t y [.boolean true] → Segment t y e Q K)
    (no : ∀ {t y}, R t y [.boolean false] → Segment t y u Q K) :
    Segment m x (.branch c e u) Q K := by
  intro src d n s a b r mem next transfer
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  refine cond r mem ?_ ?_
  · intro t y vs rt post
    rcases vs with _|⟨v,_|⟨_,_⟩⟩ <;>
      try exact Follows.ofRun (Run.stuck rt.live rt.live (liveStep rt rfl))
    all_goals cases v <;> try exact Follows.ofRun (Run.stuck rt.live rt.live (liveStep rt rfl))
    rename_i flag
    cases flag
    · exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (no post rt rfl next transfer)
    · exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (yes post rt rfl next transfer)
  · intro t y v rt post
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (transfer rt post)

theorem assign {R : Post} {key : Nat} (rhs : Segment m x e R K)
    (set : ∀ {t y v z}, R t y [v] → update.run key v y = some z → Q t z [.unit]) :
    Segment m x (.assign key e) Q K := by
  intro src d n s a b r mem next transfer
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  refine rhs r mem ?_ ?_
  · intro t y vs rt post
    rcases vs with _|⟨v,_|⟨_,_⟩⟩ <;>
      try exact Follows.ofRun (Run.stuck rt.live rt.live (liveStep rt rfl))
    cases write : update.run key v y with
    | none =>
      refine Follows.ofRun (Run.stuck rt.live rt.live ?_)
      rw [step_live rt.live,update.step,write]
      rfl
    | some z =>
      have step (ks) : d.step (machine t y (.assign key::ks) (.values [v])) =
          some (machine t z ks (.values [.unit]),[]) := by
        rw [step_live rt.live,update.step,write]
        rfl
      exact Follows.step (step a) (step b) (next rt (set post write))
  · intro t y v rt post
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (transfer rt post)

theorem nextIter (done : K m x none) : Segment m x .nextIter Q K := by
  intro src d n s a b r mem _ transfer
  subst m
  exact Follows.step (liveStep r rfl) (liveStep r rfl) (transfer r done)

theorem exitLoop {R : Post} (args : Segment m x e R K)
    (done : ∀ {t y vs}, R t y vs → K t y (some vs)) : Segment m x (.exitLoop e) Q K := by
  intro src d n s a b r mem _ transfer
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  refine args r mem ?_ ?_
  · intro t y vs rt post
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (transfer rt (done post))
  · intro t y v rt post
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (transfer rt post)

/-- Entering the body consumes one step of the finite observation.
    Falling through and continuing both reestablish the loop invariant. -/
theorem loop {I : Pre} {types} (initial : I m x)
    (body : ∀ {t y}, I t y → Segment t y e (fun p z _ => I p z)
      (fun p z v => match v with | none => I p z | some vs => Q p z vs)) :
    Segment m x (.loop types e) Q K := by
  intro src d n s a b r mem next transfer
  clear transfer
  subst m
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  induction n generalizing s x with
  | zero => trivial
  | succ n ih =>
    have again {t y} (rt : Ready src t) (inv : I t.memory y) :=
      ih rt (fun ready post => (next ready post).down) inv
    refine Follows.succ (liveStep r rfl) (liveStep r rfl) ?_
    refine body initial r rfl ?_ ?_
    · intro t y vs rt inv
      exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (again rt inv)
    · intro t y v rt post
      cases v with
      | none => exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (again rt post)
      | some vs => exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (next rt post).down

/-- A segment that restores the initial locals and handles all transfers
    can resume any pair of continuations satisfying the prefix contract. -/
theorem «prefix» {P : Pre}
    (checked : ∀ {m x}, P m x → Segment m x e (fun p y vs => y = x ∧ Q p x vs)
      (fun _ _ _ => False)) : Prefix P e e Q := by
  intro src d s x a b r pre next
  apply Follows.complete
  intro n
  refine checked pre r rfl ?_ ?_
  · rintro t y vs rt ⟨rfl,post⟩
    exact Follows.ofRun (next rt post)
  · intro t y v _ impossible
    exact impossible.elim

end Decompiler.High.Track.Segment
