import Decompiler.High.Track.Gap
import Decompiler.High.Track.Control

/-!
Reason about executions whose private buffers differ. A subexpression used
in a larger computation must pass equal results and the buffer invariant
to its continuation. A tail may rely on its two continuations being the
same, for instance when an overwrite restores exact state equality.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

abbrev Rel := ByteArray → ByteArray → Prop

abbrev changeMemory (s : State) (m : ByteArray) : State := {s with memory := m}

theorem ready {src s} (r : Ready src s) (m : ByteArray) : Ready src (changeMemory s m) :=
  ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

def Keeps (P : Rel) (through : Bool) (u v : Expr) (Q : Rel := P) : Prop :=
  ∀ {src d s m x a b}, Ready src s → P s.memory m → (through = false → a = b) →
    (∀ {t n vs}, through = true → Ready src t → Q t.memory n →
      Run d (machine t x a (.values vs)) (machine (changeMemory t n) x b (.values vs))) →
    Run d (machine s x a (.eval u)) (machine (changeMemory s m) x b (.eval v))

variable {P Q R : Rel} {through : Bool} {u v e f c : Expr}
  {src : ByteArray} {d : Document} {s : State} {m : ByteArray} {x : Locals} {a b : List Kont}

theorem values {allow n} (r : Ready src s)
    (ok : admissible allow n e = true)
    (matchValue : readTerm (image s allow) x e = readTerm (image (changeMemory s m) allow) x e)
    (after : ∀ v, readTerm (image s allow) x e = some v →
      Run d (machine s x a (.values [v])) (machine (changeMemory s m) x b (.values [v]))) :
    Run d (machine s x a (.eval e)) (machine (changeMemory s m) x b (.eval e)) := by
  have one := evaluateWith (d := d) allow x a r.live e ok
  cases hit : readTerm (image s allow) x e with
  | none =>
    rw [hit] at one
    obtain ⟨_,steps,live,miss⟩ := one
    exact Run.stopped (ready r m).live steps live miss
  | some w =>
    have two := evaluateWith (d := d) allow x b (ready r m).live e ok
    rw [hit] at one
    rw [← matchValue,hit] at two
    exact Run.silent (a := machine s x a (.values [w]))
      (b := machine (changeMemory s m) x b (.values [w])) (ready r m).live r.live one two (after w hit)

theorem Keeps.simple {n} (ok : Simplify.simple n e = true) : Keeps P true e e := by
  intro src d s m x a b r h _ after
  exact values (allow := false) r ok rfl (fun _ _ => after rfl r h)

theorem Keeps.require (part : Keeps P through u v Q) (ok : ∀ m n, R m n → P m n) :
    Keeps R through u v Q :=
  fun r h => part r (ok _ _ h)

theorem Keeps.keep (e : Expr) : Keeps Eq false e e Q := by
  intro src d s m x a b _ eq final _
  rw [← eq,final rfl]
  exact Run.same _

theorem Keeps.seq (first : Keeps P true e f R) (body : Keeps R through u v Q) :
    Keeps P through (.seq e u) (.seq f v) Q := by
  intro src d s m x a b r h final after
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  apply first r h (by simp)
  intro t n vs _ active same
  exact Run.step (liveStep active rfl) (liveStep (ready active n) rfl) (body active same final after)

private def install (ns : List (Option Nat)) (vs : List Scalar) : Option Locals := do
  let vs := match ns,vs with
    | [_],[.boolean ok,.bytes data] => [Scalar.reply ok data]
    | _,_ => vs
  guard (ns.length == vs.length)
  return (ns.zip vs).filterMap fun (key,v) => key.map (·,v)

private theorem installed (r : Ready src s) (ns : List (Option Nat)) (body : Expr) (vs : List Scalar) :
    d.step (machine s x (.bind ns body::a) (.values vs)) =
      (do let locals ← install ns vs
          some (machine s (locals++x) (.pop locals.length::a) (.eval body),[])) := by
  rw [step_live r.live]
  unfold install
  simp only [bind_assoc,pure_bind]
  rfl

private theorem leave (r : Ready src s) (extra : Locals) (vs : List Scalar) :
    d.step (machine s (extra++x) (.pop extra.length::a) (.values vs)) =
      some (machine s x a (.values vs),[]) := by
  rw [step_live r.live]
  change some (machine s ((extra++x).drop extra.length) a (.values vs),[]) = _
  rw [List.drop_left]

theorem Keeps.bind {w ns} (first : Keeps P true e f R) (body : Keeps R through u v Q) :
    Keeps P through (.bind w ns e u) (.bind w ns f v) Q := by
  intro src d s m x a b r h final after
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  apply first r h (by simp)
  intro t n vs _ active same
  have one := installed (a := a) (x := x) (d := d) active ns u vs
  have two := installed (a := b) (x := x) (d := d) (ready active n) ns v vs
  cases hit : install ns vs with
  | none =>
    rw [hit] at one
    exact Run.stuck active.live (ready active n).live one
  | some extra =>
    rw [hit] at one two
    change _ = some (machine t (extra++x) (.pop extra.length::a) (.eval u),[]) at one
    change _ = some (machine (changeMemory t n) (extra++x) (.pop extra.length::b) (.eval v),[]) at two
    apply Run.step one two
    apply body active same (fun last => by rw [final last])
    intro z mem vals keep ok present
    exact Run.step (leave ok extra vals) (leave (ready ok mem) extra vals) (after keep ok present)

def Chooses (source test yes no : Expr) : Prop :=
  ∀ d s x a, transition d (machine s x a (.eval source)) =
    some (machine s x (.choose yes no::a) (.eval test),[])

/-- The condition can itself be a computation with gas and control flow.
    Short-circuit expressions use this same continuation with a constant
    as one arm. Only the selected arm may continue. -/
theorem Keeps.choice {c' left right : Expr} (test : Keeps P true c c' R)
    (yes : Keeps R through u v Q) (no : Keeps R through e f Q)
    (one : Chooses left c u e) (two : Chooses right c' v f) :
    Keeps P through left right Q := by
  intro src d s m x a b r h final after
  refine Run.step (liveStep r (one _ _ _ _)) (liveStep (ready r m) (two _ _ _ _)) ?_
  refine test r h (by simp) ?_
  intro t n vs _ active same
  cases vs with
  | nil => exact Run.stuck active.live (ready active n).live (liveStep active rfl)
  | cons val rest =>
    cases rest with
    | cons => cases val <;> exact Run.stuck active.live (ready active n).live (liveStep active rfl)
    | nil =>
      cases val <;> try exact Run.stuck active.live (ready active n).live (liveStep active rfl)
      rename_i flag
      cases flag
      · exact Run.step (liveStep active rfl) (liveStep (ready active n) rfl) (no active same final after)
      · exact Run.step (liveStep active rfl) (liveStep (ready active n) rfl) (yes active same final after)

end Decompiler.High.Track.Erase
