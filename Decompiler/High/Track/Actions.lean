import Decompiler.High.Track.Agreement

/-!
A primitive is independent of a private memory difference if it consumes
the same explicit inputs, emits the same events and leaves the difference
unchanged on normal return. Exits have no continuation to discharge.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {P Q : Rel} {through : Bool} {e : Expr} {src : ByteArray} {d : Document}
    {s : State} {m : ByteArray} {x : Locals} {a b : List Kont} {name : String} {args : List Expr}

theorem collected {limit allow} (rev : List Scalar) (r : Ready src s) (ok : admissibleList allow limit args = true)
    (same : readTerms (image s allow) x args = readTerms (image (changeMemory s m) allow) x args)
    (next : ∀ vs, readTerms (image s allow) x args = some vs →
      Run d (machine s x a (.args (.prim name []) (vs.reverse++rev) []))
        (machine (changeMemory s m) x b (.args (.prim name []) (vs.reverse++rev) []))) :
    Run d (machine s x a (.args (.prim name []) rev args))
      (machine (changeMemory s m) x b (.args (.prim name []) rev args)) := by
  have run {t : State} (ks) (live : t.isDone = false) :=
    evaluateList (d := d) allow x ks live (.prim name []) rev args ok
  have orig := run a r.live
  have dest := run b (ready r m).live
  rw [← same] at dest
  cases hit : readTerms (image s allow) x args with
  | none =>
    rw [hit] at orig
    obtain ⟨_,path,live,miss⟩ := orig
    exact Run.stopped (ready r m).live path live miss
  | some vs =>
    simp only [hit,Option.map_some] at orig dest
    exact Run.silent (a := machine s x a (.args (.prim name []) (vs.reverse++rev) []))
      (b := machine (changeMemory s m) x b (.args (.prim name []) (vs.reverse++rev) []))
      (ready r m).live r.live orig dest (next vs hit)

theorem applyArgs {limit allow} (r : Ready src s) (ok : admissibleList allow limit args = true)
    (same : readTerms (image s allow) x args = readTerms (image (changeMemory s m) allow) x args)
    (next : ∀ vs, readTerms (image s allow) x args = some vs →
      Run d (machine s x a (.args (.prim name []) vs.reverse []))
        (machine (changeMemory s m) x b (.args (.prim name []) vs.reverse []))) :
    Run d (machine s x a (.eval (.apply name [] args)))
      (machine (changeMemory s m) x b (.eval (.apply name [] args))) := by
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  refine collected [] r ok same ?_
  intro vs hit
  rw [List.append_nil]
  exact next vs hit

theorem arguments {limit} (r : Ready src s) (ok : simpleList limit args = true)
    (next : ∀ vs, computeList x args = some vs →
      Run d (machine s x a (.args (.prim name []) vs.reverse []))
        (machine (changeMemory s m) x b (.args (.prim name []) vs.reverse []))) :
    Run d (machine s x a (.eval (.apply name [] args)))
      (machine (changeMemory s m) x b (.eval (.apply name [] args))) :=
  applyArgs (allow := false) r ok rfl next

theorem Keeps.primitive {limit} (ok : simpleList limit args = true) (enters : EntersPrimitive name)
    (mirror : ∀ {src s m x vs t vals es}, Ready src s → P s.memory m → computeList x args = some vs →
      native name vs s = some (t,vals,es) →
      native name vs (changeMemory s m) = some (changeMemory t m,vals,es) ∧ t.callStack = [] ∧
        (t.isDone = false → Ready src t ∧ t.memory = s.memory)) :
    Keeps P true (.apply name [] args) (.apply name [] args) := by
  intro src d s m x a b r h _ after
  apply arguments r ok
  intro vs inputs
  cases hit : native name vs s with
  | none =>
    refine Run.stuck r.live (ready r m).live ?_
    rw [step_live r.live,enters,List.reverse_reverse,hit]
    rfl
  | some output =>
    obtain ⟨t,vals,es⟩ := output
    obtain ⟨other,top,step⟩ := mirror r h inputs hit
    apply Run.step (nativeStep r enters hit top) (nativeStep (ready r m) enters other top)
    cases ended : t.isDone with
    | true => exact Run.endAt ended ended
    | false =>
      obtain ⟨rt,mem⟩ := step ended
      exact after rfl rt (mem.symm ▸ h)

theorem finish {vs : List Scalar} {kind : HaltKind} {data : ByteArray} {y : Locals}
    (r : Ready src s) (enters : EntersPrimitive name)
    (invoked : ∀ z : State, native name vs z = some ({z with halt := kind, hReturn := data},[],
      observeExit {z with halt := kind, hReturn := data}))
    (ended : ({s with halt := kind} : State).isDone = true) :
    Run d (machine s x a (.args (.prim name []) vs.reverse []))
      (machine (changeMemory s m) y b (.args (.prim name []) vs.reverse [])) :=
  Run.step (nativeStep r enters (invoked _) r.top) (nativeStep (ready r m) enters (invoked _) r.top)
    (Run.endAt ended ended)

theorem Keeps.stop : Keeps P through (.apply "stop" [] []) (.apply "stop" [] []) Q := by
  intro src d s m x a b r _ _ _
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  exact finish (vs := []) (kind := .Success) (data := .empty) r
    (by intro _ _ _ _ _; rfl) (fun _ => rfl)
    (by simp [State.isDone,State.isHalted,State.isRunning,r.top])

theorem Keeps.invalid : Keeps P through (.apply "invalid" [] []) (.apply "invalid" [] []) Q := by
  intro src d s m x a b r _ _ _
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  let t := {s with halt := HaltKind.Exception .InvalidInstruction}
  have ended : t.isDone = true := by simp [t,State.isDone,State.isHalted,State.isRunning,r.top]
  have act (z : State) : native "invalid" [] z =
      some ({z with halt := .Exception .InvalidInstruction},[],
        observeExit {z with halt := .Exception .InvalidInstruction}) := rfl
  have enters : EntersPrimitive "invalid" := by intro _ _ _ _ _; rfl
  exact Run.step (nativeStep r enters (act _) r.top) (nativeStep (ready r m) enters (act _) r.top)
    (Run.endAt ended ended)

theorem Keeps.output {limit} (ok : admissible true limit e = true) (result : name = "return" ∨ name = "revert")
    (same : ∀ m n x, P m n → fetch m x e = fetch n x e) :
    Keeps P through (.apply name [] [e]) (.apply name [] [e]) Q := by
  intro src d s m x a b r agrees _ _
  have eq : readTerm (image s true) x e = readTerm (image (changeMemory s m) true) x e :=
    same _ _ x agrees
  refine applyArgs (args := [e]) (allow := true) (limit := limit) r
    ((Bool.and_eq_true _ _).mpr ⟨ok,rfl⟩) (by simp only [readTerms,eq]) ?_
  intro vs hit
  cases h : readTerm (image s true) x e <;> simp [readTerms,h] at hit
  subst vs
  rename_i val
  rcases result with rfl | rfl
  · cases val <;> try exact Run.stuck r.live (ready r m).live (liveStep r rfl)
    rename_i data
    exact finish (vs := [.bytes data]) (kind := .Returned) (data := ⟨data.toArray⟩) r
      (by intro _ _ _ _ _; rfl) (fun _ => rfl)
      (by simp [State.isDone,State.isHalted,State.isRunning,r.top])
  · cases val <;> try exact Run.stuck r.live (ready r m).live (liveStep r rfl)
    rename_i data
    exact finish (vs := [.bytes data]) (kind := .Reverted) (data := ⟨data.toArray⟩) r
      (by intro _ _ _ _ _; rfl) (fun _ => rfl)
      (by simp [State.isDone,State.isHalted,State.isRunning,r.top])

end Decompiler.High.Track.Erase
