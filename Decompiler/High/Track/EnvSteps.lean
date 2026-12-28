import Decompiler.High.Track.EnvFacts

/-!
A successful prefix preserves every tracked name and optionally returns
a known word. A decision in tail position can instead stop reasoning at
any unsupported instruction and resume the original machine from there.
-/
namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Decompiler.High.Track.choose from Decompiler.High.Track.Control

def Gives (q : Names) (u v : EvmLang.High.Expr) (out : Option Key) : Prop :=
  ∀ {src d s x a b}, Ready src s → Holds q s x →
    (∀ {t w}, Ready src t → Holds q t x → Match t out w →
      Run d (machine t x a (.values [w])) (machine t x b (.values [w]))) →
    Run d (machine s x a (.eval u)) (machine s x b (.eval v))

def Safe (q : Names) (u v : EvmLang.High.Expr) : Prop :=
  ∀ {src d s x ks}, Ready src s → Holds q s x →
    Run d (machine s x ks (.eval u)) (machine s x ks (.eval v))

variable {q : Names} {u v e f c : EvmLang.High.Expr} {out : Option Key} {fees : List Fee}
  {src : ByteArray} {d : Document} {s : State} {x : Locals} {a b : List Kont} {cap : Nat}

theorem Gives.term (q : Names) (simple : admissible true cap u = true) :
    Gives q u u (atom q u) := by
  intro src d s x a b r h next
  apply evaluated r simple simple (fun _ hit => hit)
  intro w hit
  exact next r h (fun _ k => Option.some.inj (hit.symm.trans (atom_value h k)))

def field : Option Read → Option Key
  | none => none
  | some op => if ok : EnvNative.stable op then some (.field op ok) else none

theorem Gives.native (q : Names) {op} (ok : EnvNative.Sample op u) :
    Gives q u u (field op) := by
  intro src d s x a b r h next
  apply ok r
  intro t w ready env same
  apply next ready (h.keep env)
  intro key eq
  cases op with
  | none => contradiction
  | some op =>
    rw [field] at eq
    split at eq
    · cases eq; exact congrArg Scalar.uint (same op rfl)
    · contradiction

theorem Gives.store (q : Names) (simple : admissible true cap u = true) :
    Gives q (.setBuffer u) (.setBuffer u) none := by
  intro src d s x a b r h next
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply evaluated r simple simple (fun _ hit => hit)
  intro w hw
  clear hw
  cases w <;> try exact Run.stuck r.live r.live (liveStep r rfl)
  rename_i bs
  let t := {s with memory := ⟨bs.toArray⟩}
  have ready : Ready src t := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
  exact Run.step (liveStep r rfl) (liveStep r rfl)
    (next ready (h.keep rfl) (by simp [Match]))

theorem Gives.stop (closed : Tail true (fun _ _ => True) u u) : Gives q u u out :=
  fun r _ _ => closed r trivial (by simp)

theorem Gives.forget (ok : Gives q u v out) : Gives q u v none :=
  fun r h next => ok r h (fun ready kept _ => next ready kept (by simp [Match]))

private theorem pay (fs : List Fee) (r : Ready src s) (h : Holds q s x)
    (step : ∀ {t}, Ready src t → Holds q t x →
      Run d (machine t x a (.eval u)) (machine t x b (.eval v))) :
    Run d (machine s x a (.eval (.meter fs u))) (machine s x b (.eval (.meter fs v))) := by
  simpa only [List.map_id] using
    (meteredWithEnv (fees := fs) (u := u) (v := v) (a := a) (b := b)
      (d := d) (x := x) id (fun _ _ => rfl) r (fun live _ env => step live (h.keep env)))

theorem Gives.priced (ok : Gives q u v out) : Gives q (.meter fees u) (.meter fees v) out :=
  fun r h next => pay _ r h (fun live kept => ok live kept next)

/-- Combine two adjacent groups of charges. Keep every original fee
    and its evaluation position, including the failure boundary. -/
theorem Gives.prepaid {more} (ok : Gives q u (.meter more v) out) :
    Gives q (.meter fees u) (.meter (fees ++ more) v) out := by
  intro src d s x a b r h next
  induction fees generalizing s with
  | nil => exact Run.left r.live (.one (liveStep r rfl)) (ok r h next)
  | cons g gs ih =>
    have go (rest : List Fee) (ks e) : d.step (machine s x ks (.eval (.meter (g::rest) e))) =
        (do let t ← charge x s g
            some (machine t x ks (.eval (.meter rest e)),observeExit t)) := liveStep r rfl
    cases paid : charge x s g with
    | none => exact Run.stuck r.live r.live (by rw [go,paid]; rfl)
    | some t =>
      have one := go gs a u
      have two := go (gs ++ more) b v
      rw [paid] at one two
      apply Run.step one two
      cases live : t.isDone with
      | true => exact Run.endAt live live
      | false =>
        obtain ⟨ready,_,env⟩ := (priceFrameWithEnv r paid).2 live
        exact ih ready (h.keep env)

theorem Safe.priced (ok : Safe q u v) : Safe q (.meter fees u) (.meter fees v) :=
  fun r h => pay _ r h (fun live kept => ok live kept)

theorem Gives.both (test : admissible true cap c = true) (yes : Gives q e f out) (no : Gives q u v out) :
    Gives q (.branch c e u) (.branch c f v) out :=
  fun r h next => Decompiler.High.Track.choose r test (fun _ => yes r h next) (fun _ => no r h next)

theorem Safe.both (test : admissible true cap c = true) (yes : Safe q e f) (no : Safe q u v) :
    Safe q (.branch c e u) (.branch c f v) :=
  fun r h => Decompiler.High.Track.choose r test (fun _ => yes r h) (fun _ => no r h)

/-- Skip a silent predicate and its choice inside the original prices.
    A failed read stops during evaluation. A non-Boolean result stops
    at the choice frame. Only a Boolean result uses the decision. -/
private theorem chosen (test : admissible true cap c = true) (pick : Test q c)
    (r : Ready src s) (h : Holds q s x)
    (step : Run d (machine s x a (.eval (if pick.val then e else u))) (machine s x b (.eval v))) :
    Run d (machine s x a (.eval (.branch c e u))) (machine s x b (.eval v)) := by
  let ks := Kont.choose e u :: a
  have enter : d.step (machine s x a (.eval (.branch c e u))) =
      some (machine s x ks (.eval c),[]) := liveStep r rfl
  refine Run.left r.live (.one enter) ?_
  have path := evaluateWith (d := d) true x ks r.live c test
  cases hit : readTerm (image s true) x c with
  | none =>
    rw [hit] at path
    obtain ⟨_,stopped,live,bad⟩ := path
    exact Run.stopped r.live stopped live bad
  | some w =>
    rw [hit] at path
    refine Run.left (a := machine s x ks (.values [w])) r.live path ?_
    cases w <;> try exact Run.stuck r.live r.live (liveStep r rfl)
    rw [pick.property h hit]
    exact Run.left r.live (.one (liveStep r rfl)) step

theorem Gives.pick (test : admissible true cap c = true) (decision : Test q c)
    (part : Gives q (if decision.val then e else u) v out) : Gives q (.branch c e u) v out :=
  fun r h next => chosen test decision r h (part r h next)

theorem Safe.pick (test : admissible true cap c = true) (decision : Test q c)
    (part : Safe q (if decision.val then e else u) v) : Safe q (.branch c e u) v :=
  fun r h => chosen test decision r h (part r h)

theorem Safe.bind {n : Nat} (first : Gives q e f out) (tail : Safe (push q n out) u v) :
    Safe q (.bind false [some n] e u) (.bind false [some n] f v) := by
  intro src d s x ks r h
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first r h
  intro t w live kept word
  have enter (body) : d.step (machine t x (.bind [some n] body::ks) (.values [w])) =
      some (machine t ((n,w)::x) (.pop 1::ks) (.eval body),[]) := by
    apply liveStep live; cases w <;> rfl
  exact Run.step (enter u) (enter v) (tail live (kept.add n word))

theorem Safe.seq (first : Gives q e f out) (tail : Safe q u v) : Safe q (.seq e u) (.seq f v) := by
  intro src d s x ks r h
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first r h
  intro t w live kept _
  exact Run.step (liveStep live rfl) (liveStep live rfl) (tail live kept)

end Decompiler.High.Track.Decisions
