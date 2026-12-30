import Decompiler.High.Track.LoopFrame
import Decompiler.High.Track.Independent

/-!
An admissible term can get stuck before returning a scalar. Match each
evaluation and collection step at the given depth, consulting the two
continuations only on a successful return.
-/
namespace Decompiler.High.Track.Scoped
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {d : Document} {n : Nat} {src : ByteArray} {s : State} {x : Locals}

private theorem pureCall {a b : List Kont} {op fs} (r : Ready src s) (kind : unaryOutput op fs = true)
    (args : List Scalar) (next : ∀ v, oneValue op fs args = some v →
      Follows d n (machine s x a (.values [v])) (machine s x b (.values [v]))) :
    Follows d n (machine s x a (.args (.prim op fs) args.reverse []))
      (machine s x b (.args (.prim op fs) args.reverse [])) := by
  cases typed : pureTypes op fs with
  | none => simp [unaryOutput_eq,typed] at kind
  | some shape =>
    have step (ks) : d.step (machine s x ks (.args (.prim op fs) args.reverse [])) = (do
        let vs ← pureValues op fs args
        some (machine s x ks (.values vs),[])) := by
      rw [step_live r.live]
      simp only [transition,List.reverse_reverse]
      change (match pureTypes op fs with
        | some _ => _
        | none => _) = _
      rw [typed]
      rfl
    cases hit : pureValues op fs args with
    | none => exact .ofRun (.stuck r.live r.live (by rw [step,hit]; rfl))
    | some vs =>
      obtain ⟨v,rfl⟩ := single_value kind hit
      have left := step a
      have right := step b
      rw [hit] at left right
      exact Follows.step left right (next v (by rw [oneValue,hit]; rfl))

mutual
private theorem scalar {a b : List Kont} {k e} (r : Ready src s) (ok : admissible true k e = true)
    (next : ∀ v, readTerm (image s true) x e = some v →
      Follows d n (machine s x a (.values [v])) (machine s x b (.values [v]))) :
    Follows d n (machine s x a (.eval e)) (machine s x b (.eval e)) := by
  cases e <;> try contradiction
  case literal v =>
    exact Follows.step (liveStep r rfl) (liveStep r rfl) (next v rfl)
  case buffer =>
    exact Follows.step (liveStep r rfl) (liveStep r rfl) (next _ rfl)
  case var i =>
    have step (ks) : d.step (machine s x ks (.eval (.var i))) = (do
        let v ← x.lookup i
        some (machine s x ks (.values [v]),[])) := liveStep r rfl
    cases hit : x.lookup i with
    | none => exact .ofRun (.stuck r.live r.live (by rw [step,hit]; rfl))
    | some v =>
      have left := step a
      have right := step b
      rw [hit] at left right
      exact Follows.step left right (next v hit)
  case apply op fs es =>
    obtain ⟨kind,args⟩ := (Bool.and_eq_true _ _).mp ok
    apply Follows.step (liveStep r rfl) (liveStep r rfl)
    apply arguments r args
    intro vs read
    rw [List.append_nil]
    apply pureCall r kind vs
    intro v hit
    exact next v (by rw [readTerm,read]; exact hit)
termination_by structural e

/-- Prepare any target with an existing reversed prefix. The continuation
    receives the exact operands in source order before target dispatch. -/
theorem arguments {a b : List Kont} {k es} {t : Target} {rev : List Scalar} (r : Ready src s)
    (ok : admissibleList true k es = true)
    (next : ∀ vs, readTerms (image s true) x es = some vs →
      Follows d n (machine s x a (.args t (vs.reverse ++ rev) []))
        (machine s x b (.args t (vs.reverse ++ rev) []))) :
    Follows d n (machine s x a (.args t rev es)) (machine s x b (.args t rev es)) := by
  cases es with
  | nil => exact next [] rfl
  | cons e es =>
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
    apply Follows.step (liveStep r rfl) (liveStep r rfl)
    apply scalar r head
    intro v read
    apply Follows.step (liveStep r rfl) (liveStep r rfl)
    apply arguments r tail
    intro vs rest
    have all := next (v::vs) (by rw [readTerms,read,rest]; rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using all
termination_by structural es
end

theorem Cert.term {inside names e k} (ok : Simplify.admissible true k e = true) :
    Cert inside names e := by
  intro d n src s x ys a b r locals next
  exact scalar r ok (fun _ _ => next.values r locals)

theorem Cert.tuple {inside names es k} (ok : Simplify.admissibleList true k es = true) :
    Cert inside names (.tuple es) := by
  intro d n src s x ys a b r locals next
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  apply arguments r ok
  intro vs _
  exact Follows.step (liveStep r rfl) (liveStep r rfl) (next.values r locals)

theorem Cert.store {inside names e k} (ok : Simplify.admissible true k e = true) :
    Cert inside names (.setBuffer e) := by
  intro d n src s x ys a b r locals next
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  apply scalar r ok
  intro v hit
  clear hit
  cases v <;> try exact .ofRun (.stuck r.live r.live (liveStep r rfl))
  case bytes bs =>
    exact Follows.step (liveStep r rfl) (liveStep r rfl)
      (next.values (Erase.ready r ⟨bs.toArray⟩) locals)

theorem Cert.primitive {inside names name es k} (ok : Simplify.admissibleList true k es = true)
    (enters : EntersPrimitive name)
    (advance : ∀ {src s vs t vals events}, Ready src s →
      EvmLang.High.native name vs s = some (t,vals,events) →
        t.callStack = [] ∧ (t.isDone = false → Ready src t)) :
    Cert inside names (.apply name [] es) := by
  intro d n src s x ys a b r locals next
  apply Follows.step (liveStep r rfl) (liveStep r rfl)
  apply arguments r ok
  intro vs _
  rw [List.append_nil]
  cases hit : EvmLang.High.native name vs s with
  | none =>
    refine .ofRun (.stuck r.live r.live ?_)
    rw [step_live r.live,enters,List.reverse_reverse,hit]
    rfl
  | some output =>
    obtain ⟨t,vals,events⟩ := output
    obtain ⟨top,ready⟩ := advance r hit
    apply Follows.step (nativeStep r enters hit top) (nativeStep r enters hit top)
    cases done : t.isDone with
    | true => exact .ofRun (.endAt done done)
    | false => exact next.values (ready done) locals

theorem Cert.native {inside names name es k} (ok : Simplify.admissibleList true k es = true)
    (allowed : Track.independent name = true) : Cert inside names (.apply name [] es) := by
  apply Cert.primitive ok (independent_enters allowed)
  intro src s vs t vals events ready hit
  obtain ⟨_,top,next⟩ := independent_step allowed ready hit s.memory
  exact ⟨top,fun live => (next live).1⟩

end Decompiler.High.Track.Scoped
