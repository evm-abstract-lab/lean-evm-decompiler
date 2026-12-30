import Decompiler.High.Flow.Primitive
import Decompiler.High.Track.Steps

/-!
Guard exits can contain their own immutable blocks. A fact may pass to
the following statement only if every returning arm establishes it.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

variable {P R : Pre} {Q : Post} {u v e f c h : Expr} {dead : Bool}
  {src : ByteArray} {d : Document} {s : State} {x : Locals} {a b : List Kont}

theorem Tail.never (closed : Tail true P u v) : Tail dead P u v := by
  intro src d s x a b r pre _
  exact closed r pre (by simp)

theorem Prefix.never (closed : Tail true P u v) : Prefix P u v Q := by
  intro src d s x a b r pre _
  exact closed r pre (by simp)

theorem Prefix.unit (P : Pre) : Prefix P (.literal .unit) (.literal .unit) (fun m e _ => P m e) := by
  intro src d s x a b r pre resume
  exact Run.step (liveStep r rfl) (liveStep r rfl) (resume r pre)

theorem Prefix.storeEq {limit other} (ok : admissible true limit e = true)
    (out : admissible true other f = true)
    (same : ∀ m env w, P m env → fetch m env e = some w → fetch m env f = some w)
    (known : ∀ m env bs, P m env → fetch m env e = some (.bytes bs) → Q ⟨bs.toArray⟩ env [.unit]) :
    Prefix P (.setBuffer e) (.setBuffer f) Q := by
  intro src d s x a b r pre after
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply evaluated r ok out (fun w => same _ _ w pre)
  intro val hit
  cases val <;> try exact Run.stuck r.live r.live (liveStep r rfl)
  rename_i bs
  let t := {s with memory := ⟨bs.toArray⟩}
  have ready : Ready src t := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
  exact Run.step (liveStep r rfl) (liveStep r rfl) (after ready (known _ _ _ pre hit))

theorem Prefix.store {limit} (ok : admissible true limit e = true)
    (known : ∀ m env bs, P m env → fetch m env e = some (.bytes bs) → Q ⟨bs.toArray⟩ env [.unit]) :
    Prefix P (.setBuffer e) (.setBuffer e) Q :=
  storeEq ok ok (fun _ _ _ _ hit => hit) known

private theorem choose {n} (r : Ready src s) (simple : admissible true n c = true)
    (yes : fetch s.memory x c = some (.boolean true) → Run d (machine s x a (.eval e)) (machine s x b (.eval f)))
    (no : fetch s.memory x c = some (.boolean false) → Run d (machine s x a (.eval u)) (machine s x b (.eval v))) :
    Run d (machine s x a (.eval (.branch c e u))) (machine s x b (.eval (.branch c f v))) := by
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply evaluated r simple simple (fun _ hit => hit)
  intro val hit
  cases val <;> try exact Run.stuck r.live r.live (liveStep r rfl)
  rename_i flag
  cases flag
  · exact Run.step (liveStep r rfl) (liveStep r rfl) (no hit)
  · exact Run.step (liveStep r rfl) (liveStep r rfl) (yes hit)

theorem Tail.branch {n} (simple : admissible true n c = true)
    (yes : Tail dead P e f) (no : Tail dead P u v) :
    Tail dead P (.branch c e u) (.branch c f v) := by
  intro src d s x a b r pre endAt
  exact choose r simple (fun _ => yes r pre endAt) (fun _ => no r pre endAt)

/-- Each successor can use the value of the test on its own path.
    Facts about one arm never escape into the other. -/
theorem Tail.restrict {n} {S : Pre} (simple : admissible true n c = true)
    (left : ∀ {m env}, P m env → fetch m env c = some (.boolean true) → R m env)
    (right : ∀ {m env}, P m env → fetch m env c = some (.boolean false) → S m env)
    (yes : Tail dead R e f) (no : Tail dead S u v) :
    Tail dead P (.branch c e u) (.branch c f v) := by
  intro src d s x a b r pre endAt
  exact choose r simple (fun hit => yes r (left pre hit) endAt) (fun hit => no r (right pre hit) endAt)

theorem Prefix.branch {n} (simple : admissible true n c = true)
    (yes : Prefix P e f Q) (no : Prefix P u v Q) :
    Prefix P (.branch c e u) (.branch c f v) Q := by
  intro src d s x a b r pre after
  exact choose r simple (fun _ => yes r pre after) (fun _ => no r pre after)

def guardArm (c : Expr) (b : Bool) (exit : Expr) : Expr :=
  if b then .branch c (.literal .unit) exit else .branch c exit (.literal .unit)

/-- The other arm cannot reach the continuation. Restrict the input
    only after the selected Boolean has actually been produced. -/
theorem Prefix.refineGuard {n flag} (simple : admissible true n c = true)
    (refine : ∀ {m env}, P m env → fetch m env c = some (.boolean flag) → R m env)
    (closed : Tail true P e f) :
    Prefix P (guardArm c flag e) (guardArm c flag f) (fun m env _ => R m env) := by
  intro src d s x a b r pre after
  have leave : Run d (machine s x a (.eval e)) (machine s x b (.eval f)) :=
    closed r pre (by simp)
  have pass (ok : fetch s.memory x c = some (.boolean flag)) :
      Run d (machine s x a (.eval (.literal .unit))) (machine s x b (.eval (.literal .unit))) :=
    Run.step (liveStep r rfl) (liveStep r rfl) (after r (refine pre ok))
  cases flag
  · exact choose r simple (fun _ => leave) pass
  · exact choose r simple pass (fun _ => leave)

abbrev readArgs (m : ByteArray) := readTerms (some (.bytes m.data.toList))

theorem applied {limit name es} (r : Ready src s) (ok : admissibleList true limit es = true)
    (resume : ∀ vs, readArgs s.memory x es = some vs →
      Run d (machine s x a (.args (.prim name []) vs.reverse []))
        (machine s x b (.args (.prim name []) vs.reverse []))) :
    Run d (machine s x a (.eval (.apply name [] es))) (machine s x b (.eval (.apply name [] es))) := by
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  have ready (ks) := evaluateList (d := d) true x ks r.live (.prim name []) [] es ok
  cases hit : readTerms (image s true) x es with
  | none =>
    have first := ready a
    rw [hit] at first
    obtain ⟨_,stopped,live,bad⟩ := first
    exact Run.stopped r.live stopped live bad
  | some vs =>
    have steps (ks) : Silent d (machine s x ks (.args (.prim name []) [] es))
        (machine s x ks (.args (.prim name []) vs.reverse [])) := by
      have run := ready ks
      simp only [hit,Option.map_some,List.append_nil] at run
      exact run
    exact Run.silent (a := machine s x a (.args (.prim name []) vs.reverse []))
      (b := machine s x b (.args (.prim name []) vs.reverse [])) r.live r.live (steps a) (steps b) (resume vs hit)

private theorem exit {name args vals es t} (r : Ready src s)
    (enters : EntersPrimitive name) (invoked : native name args s = some (t,vals,es))
    (top : t.callStack = []) (done : t.isDone = true) :
    Run d (machine s x a (.args (.prim name []) args.reverse []))
      (machine s x b (.args (.prim name []) args.reverse [])) :=
  Run.step (nativeStep r enters invoked top) (nativeStep r enters invoked top) (Run.endAt done done)

private theorem reverted (r : Ready src s) (val : Scalar) :
    Run d (machine s x a (.args (.prim "revert" []) [val] []))
      (machine s x b (.args (.prim "revert" []) [val] [])) := by
  cases val <;> try exact Run.stuck r.live r.live (liveStep r rfl)
  rename_i data
  let t := {s with halt := HaltKind.Reverted, hReturn := ⟨data.toArray⟩}
  have done : t.isDone = true := by simp [t,State.isDone,State.isHalted,State.isRunning,r.top]
  exact exit (args := [.bytes data]) (name := "revert") (vals := []) (es := observeExit t)
    (t := t) r (by intro _ _ _ _ _; rfl) rfl r.top done

theorem Tail.revert {limit} (ok : admissible true limit e = true) :
    Tail true P (.apply "revert" [] [e]) (.apply "revert" [] [e]) := by
  intro src d s x a b r _ _
  apply applied (limit := limit) r (by simp [admissibleList,ok])
  intro vs hit
  unfold readArgs at hit
  cases h : readTerm (some (.bytes s.memory.data.toList)) x e <;> simp [readTerms,h] at hit
  subst vs
  exact reverted r _

theorem Tail.invalid : Tail true P (.apply "invalid" [] []) (.apply "invalid" [] []) := by
  intro src d s x a b r _ _
  let t := {s with halt := HaltKind.Exception .InvalidInstruction}
  have done : t.isDone = true := by simp [t,State.isDone,State.isHalted,State.isRunning,r.top]
  exact Run.step (liveStep r rfl) (liveStep r rfl)
    (exit (args := []) (name := "invalid") (vals := []) (es := observeExit t)
      (t := t) r (by intro _ _ _ _ _; rfl) rfl r.top done)

end Decompiler.High.Track
