import Decompiler.High.Track.Prices

/-!
Interpret a buffer assignment under an input and an output demand.
Dropping a dead assignment has a premise about the bytes of every
successful evaluation of the real right-hand side. All failures on
the input side are handled by the same silent-step rules as Track.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {P Q R : Rel} {through : Bool} {u v e f : Expr} {fs : List Fee}
    {src : ByteArray} {d : Document} {s : State} {m : ByteArray} {x : Locals} {a b : List Kont}

def Writes (P Q : Rel) (e : Expr) : Prop :=
  ∀ {m n x bytes}, P m n → fetch m x e = some (.bytes bytes) →
    ∃ result, fetch n x e = some (.bytes result) ∧ Q ⟨bytes.toArray⟩ ⟨result.toArray⟩

def Dead (P : Rel) (e : Expr) : Prop :=
  ∀ {m n x bytes}, P m n → fetch m x e = some (.bytes bytes) → P ⟨bytes.toArray⟩ n

private theorem beforeWrite {limit} {z : Machine} (r : Ready src s)
    (ok : admissible true limit e = true) (live : z.done = false)
    (next : ∀ bytes, fetch s.memory x e = some (.bytes bytes) →
      Run d (machine (changeMemory s ⟨bytes.toArray⟩) x a (.values [.unit])) z) :
    Run d (machine s x a (.eval (.setBuffer e))) z := by
  refine Run.left (a := machine s x (.setBuffer::a) (.eval e)) live (.one (liveStep r rfl)) ?_
  have first := evaluateWith (d := d) true x (.setBuffer::a) r.live e ok
  cases h : readTerm (image s true) x e with
  | none =>
    rw [h] at first
    obtain ⟨_,stopped,active,bad⟩ := first
    exact Run.stopped live stopped active bad
  | some w =>
    rw [h] at first
    refine Run.left (a := machine s x (.setBuffer::a) (.values [w])) live first ?_
    cases w <;> try exact Run.stuck r.live live (liveStep r rfl)
    rename_i bytes
    exact Run.left (a := machine (changeMemory s ⟨bytes.toArray⟩) x a (.values [.unit]))
      live (.one (liveStep r rfl)) (next bytes h)

theorem Keeps.write {limit} (ok : admissible true limit e = true) (same : Writes P Q e) :
    Keeps P true (.setBuffer e) (.setBuffer e) Q := by
  intro src d s m x a b r h _ resume
  refine beforeWrite r ok (ready r m).live ?_
  intro bytes hit
  obtain ⟨out,answer,post⟩ := same h hit
  let t := changeMemory s ⟨bytes.toArray⟩
  have rt : Ready src t := ready r _
  refine Run.right (b := machine (changeMemory s m) x (.setBuffer::b) (.eval e)) rt.live
    (.one (liveStep (ready r m) rfl)) ?_
  have second := evaluateWith (d := d) true x (.setBuffer::b) (ready r m).live e ok
  have eq : readTerm (image (changeMemory s m) true) x e = some (.bytes out) := answer
  rw [eq] at second
  refine Run.right (b := machine (changeMemory s m) x (.setBuffer::b) (.values [.bytes out]))
    rt.live second ?_
  exact Run.right (b := machine (changeMemory t ⟨out.toArray⟩) x b (.values [.unit]))
    rt.live (.one (liveStep (ready r m) rfl)) (resume rfl rt post)

private theorem unused {limit} (ok : admissible true limit e = true) (dead : Dead P e)
    (body : Keeps P through u v Q) (r : Ready src s) (h : P s.memory m)
    (final : through = false → a = b)
    (resume : ∀ {t n vs}, through = true → Ready src t → Q t.memory n →
      Run d (machine t x a (.values vs)) (machine (changeMemory t n) x b (.values vs))) :
    Run d (machine s x (.next u::a) (.eval (.setBuffer e))) (machine (changeMemory s m) x b (.eval v)) := by
  refine beforeWrite r ok (ready r m).live ?_
  intro bytes hit
  let t := changeMemory s ⟨bytes.toArray⟩
  have rt : Ready src t := ready r _
  exact Run.left (a := machine t x a (.eval u)) (ready r m).live (.one (liveStep rt rfl))
    (body rt (dead h hit) final resume)

theorem Keeps.drop {limit} (ok : admissible true limit e = true) (dead : Dead P e)
    (body : Keeps P through u v Q) : Keeps P through (.seq (.setBuffer e) u) v Q := by
  intro src d s m x a b r h final resume
  exact Run.left (a := machine s x (.next u::a) (.eval (.setBuffer e))) (ready r m).live
    (.one (liveStep r rfl)) (unused (P := P) ok (@dead) (@body) r h final resume)

theorem Keeps.dropMetered {limit} (ok : admissible true limit e = true) (dead : Dead P e)
    (body : Keeps P through u v Q) :
    Keeps P through (.seq (.meter fs (.setBuffer e)) u) (payFirst fs v) Q := by
  intro src d s m x a b r h final resume
  refine Run.left (a := machine s x (.next u::a) (.eval (.meter fs (.setBuffer e))))
    (ready r m).live (.one (liveStep r rfl)) ?_
  refine insert (fs := fs) r m ?_
  intro t active mem
  exact unused (P := P) ok (@dead) (@body) active (mem.symm ▸ h) final resume

end Decompiler.High.Track.Erase
