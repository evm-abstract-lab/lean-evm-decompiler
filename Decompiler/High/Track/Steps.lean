import Decompiler.High.Track.Run

/-!
A prefix can return to two different continuations, with a checked
postcondition on memory, locals and delivered values. A tail instead
starts with either equal continuations or a proof obligation to stop
before consulting them. This permits a failed guard to have its own
bindings and prices without leaking facts into the passing arm.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

abbrev Pre := ByteArray → Locals → Prop
abbrev Post := ByteArray → Locals → List Scalar → Prop

def Prefix (P : Pre) (u v : Expr) (Q : Post) : Prop :=
  ∀ {src d s x a b}, Ready src s → P s.memory x →
    (∀ {t vs}, Ready src t → Q t.memory x vs →
      Run d (machine t x a (.values vs)) (machine t x b (.values vs))) →
    Run d (machine s x a (.eval u)) (machine s x b (.eval v))

def Tail (dead : Bool) (P : Pre) (u v : Expr) : Prop :=
  ∀ {src d s x a b}, Ready src s → P s.memory x → (dead = false → a = b) →
    Run d (machine s x a (.eval u)) (machine s x b (.eval v))

variable {P R : Pre} {Q : Post} {u v e f : Expr} {dead : Bool} {fees : List Fee}
  {src : ByteArray} {d : Document} {s : State} {x : Locals} {a b : List Kont}

/-- All context-free prices leave the saved words available. For a
    contextual price, leave the remaining code alone unless a rule
    below has also accounted for its contextual checks. -/
def ordinary : Fee → Bool
  | .returnRange .. | .accountRange .. => false
  | _ => true

private theorem price {fee t} (r : Ready src s) (simple : ordinary fee = true)
    (paid : charge x s fee = some t) (active : t.isDone = false) :
    Ready src t ∧ t.memory = s.memory := by
  unfold charge at paid
  cases q : fee.quote x s.activeWords.toNat with
  | none =>
    rw [q] at paid
    cases fee <;> contradiction
  | some cost =>
    obtain ⟨n,words⟩ := cost
    simp [q] at paid
    subst t
    by_cases ok : n ≤ s.gasAvailable
    · rw [pay,if_pos ok]
      exact ⟨⟨r.running,r.top,r.code,r.osaka,r.inactive⟩,rfl⟩
    · rw [pay,if_neg ok] at active
      simp [State.isDone,State.isHalted,State.isRunning,r.top] at active

theorem metered (adjust : Fee → Fee) (cost : ∀ fee t, charge x t (adjust fee) = charge x t fee)
    (r : Ready src s) (safe : fees.all ordinary = true)
    (resume : ∀ {t}, Ready src t → t.memory = s.memory →
      Run d (machine t x a (.eval u)) (machine t x b (.eval v))) :
    Run d (machine s x a (.eval (.meter fees u))) (machine s x b (.eval (.meter (fees.map adjust) v))) := by
  induction fees generalizing s with
  | nil => exact Run.step (liveStep r rfl) (liveStep r rfl) (resume r rfl)
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp safe
    have go (g : Fee) (gs : List Fee) (ks e) : d.step (machine s x ks (.eval (.meter (g::gs) e))) =
        (do let t ← charge x s g
            some (machine t x ks (.eval (.meter gs e)),observeExit t)) := liveStep r rfl
    cases h : charge x s g with
    | none => exact Run.stuck r.live r.live (by rw [go,h]; rfl)
    | some t =>
      have first := go g gs a u
      have second := go (adjust g) (gs.map adjust) b v
      rw [h] at first
      rw [cost,h] at second
      apply Run.step first second
      cases live : t.isDone with
      | true => exact Run.endAt live live
      | false =>
        obtain ⟨ready,eq⟩ := price r head h live
        exact ih ready tail (fun later same => resume later (same.trans eq))

theorem Tail.keep (P : Pre) (e : Expr) : Tail false P e e := by
  intro src d s x a b _ _ eq
  cases eq rfl
  exact Run.same _

theorem Tail.bind {n : Nat} (first : Prefix P e f Q)
    (install : ∀ {m env vs}, Q m env vs → ∃ val, vs = [val] ∧ R m ((n,val)::env))
    (body : Tail dead R u v) :
    Tail dead P (.bind false [some n] e u) (.bind false [some n] f v) := by
  intro src d s x a b r pre endAt
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first r pre
  intro t vs rt facts
  obtain ⟨val,rfl,kept⟩ := install facts
  have go (ks more) : d.step (machine t x (.bind [some n] more::ks) (.values [val])) =
      some (machine t ((n,val)::x) (.pop 1::ks) (.eval more),[]) := by
    apply liveStep rt; cases val <;> rfl
  exact Run.step (go a u) (go b v) (body rt kept (fun h => by rw [endAt h]))

theorem Tail.seq (first : Prefix P e f Q)
    (install : ∀ {m env vs}, Q m env vs → R m env)
    (body : Tail dead R u v) : Tail dead P (.seq e u) (.seq f v) := by
  intro src d s x a b r pre endAt
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first r pre
  intro t vs rt facts
  exact Run.step (liveStep rt rfl) (liveStep rt rfl) (body rt (install facts) endAt)

theorem Tail.stop (last : Prefix P u v (fun _ _ _ => False)) : Tail dead P u v := by
  intro src d s x a b r pre _
  exact last r pre (fun _ bad => False.elim bad)

abbrev fetch (m : ByteArray) := readTerm (some (.bytes m.data.toList))

/-- Either partial computation can be left in a paid expression. If
    the old read succeeds, the proposed expression must yield that
    same scalar. No assumption is needed when the old program sticks. -/
theorem evaluated {limit limit'} (r : Ready src s)
    (old : admissible true limit u = true) (fresh : admissible true limit' v = true)
    (same : ∀ w, fetch s.memory x u = some w → fetch s.memory x v = some w)
    (resume : ∀ w, fetch s.memory x u = some w →
      Run d (machine s x a (.values [w])) (machine s x b (.values [w]))) :
    Run d (machine s x a (.eval u)) (machine s x b (.eval v)) := by
  have first := evaluateWith (d := d) true x a r.live u old
  cases h : readTerm (image s true) x u with
  | none =>
    rw [h] at first
    obtain ⟨_,stopped,live,bad⟩ := first
    exact Run.stopped r.live stopped live bad
  | some w =>
    have second := evaluateWith (d := d) true x b r.live v fresh
    have eq : readTerm (image s true) x v = some w := same w h
    rw [h] at first
    rw [eq] at second
    exact Run.silent (a := machine s x a (.values [w])) (b := machine s x b (.values [w]))
      r.live r.live first second (resume w h)

theorem Prefix.pure {limit limit'} (old : admissible true limit u = true)
    (fresh : admissible true limit' v = true)
    (valid : ∀ m env w, P m env → fetch m env u = some w → fetch m env v = some w ∧ Q m env [w]) :
    Prefix P u v Q := by
  intro src d s x a b r pre after
  exact evaluated r old fresh (fun w hit => (valid _ _ _ pre hit).1)
    (fun w hit => after r (valid _ _ _ pre hit).2)

end Decompiler.High.Track
