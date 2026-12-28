import Decompiler.High.Track.LoopFrame
import Decompiler.High.Simplify.Stack

/-!
Assignments can change loop registers but must leave the outer environment
intact. A break or continue unwinds to the nearest loop boundary. The index
drops on the matched step entering the body, even for a nonterminating loop.
-/
namespace Decompiler.High.Track.Scoped
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {n : Nat} {d : Document} {src : ByteArray} {s : State} {x ys : Locals}
    {a b : List Kont} {inside : Bool} {names : Names} {e : Expr}

private theorem replace (ys x : Locals) (key : Nat) (v : Scalar)
    (present : key ∈ ys.map Prod.fst) :
    ∃ zs : Locals, update.run key v (ys++x) = some (zs++x) ∧ zs.map Prod.fst = ys.map Prod.fst := by
  induction ys with
  | nil => simp at present
  | cons localValue rest ih =>
    obtain ⟨k,w⟩ := localValue
    rw [List.cons_append,update.cons]
    simp only [List.map_cons,List.mem_cons] at present
    by_cases h : key = k
    · subst key
      exact ⟨(k,v)::rest,by simp,rfl⟩
    · obtain ⟨zs,hit,same⟩ := ih (present.resolve_left h)
      exact ⟨(k,w)::zs,by simp [h,hit],by simp [same]⟩

theorem Cert.assign {key} (owned : key ∈ names) (part : Cert inside names e) :
    Cert inside names (.assign key e) := by
  intro d n src s x ys a b r h next
  refine Follows.step (liveStep r rfl) (liveStep r rfl) ?_
  refine part r h ⟨?_,?_⟩
  · intro t zs vs rt current
    cases vs with
    | nil => exact Follows.ofRun (Run.stuck rt.live rt.live (liveStep rt rfl))
    | cons v tail =>
      cases tail with
      | cons => exact Follows.ofRun (Run.stuck rt.live rt.live (liveStep rt rfl))
      | nil =>
        obtain ⟨ws,write,same⟩ := replace zs x key v (current.symm ▸ owned)
        have step (ks) : d.step (machine t (zs++x) (.assign key::ks) (.values [v])) =
            some (machine t (ws++x) ks (.values [.unit]),[]) := by
          rw [step_live rt.live,update.step,write]
          rfl
        exact Follows.step (step a) (step b) (next.values rt (same.trans current))
  · intro t zs result yes rt current
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (next.transfer yes rt current)

theorem Cert.continueLoop : Cert true names .nextIter := by
  intro d n src s x ys a b r h next
  exact Follows.step (liveStep r rfl) (liveStep r rfl) (next.transfer rfl r h)

theorem Cert.breakLoop (part : Cert true names e) : Cert true names (.exitLoop e) := by
  intro d n src s x ys a b r h next
  refine Follows.step (liveStep r rfl) (liveStep r rfl) ?_
  refine part r h ⟨?_,?_⟩
  · intro t zs vs rt current
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (next.transfer rfl rt current)
  · intro t zs result yes rt current
    exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (next.transfer yes rt current)

private theorem repeatBody (body : Cert true names e) (r : Ready src s)
    (h : ys.map Prod.fst = names) (next : Resume d n src x a b inside names) :
    Follows d n (machine s (ys++x) a (.runLoop (.repeatBody e)))
      (machine s (ys++x) b (.runLoop (.repeatBody e))) := by
  induction n generalizing s ys with
  | zero => trivial
  | succ n ih =>
    refine Follows.succ (liveStep r rfl) (liveStep r rfl) ?_
    refine body r h ⟨?_,?_⟩
    · intro t zs vs rt current
      exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (ih rt current next.down)
    · intro t zs result _ rt current
      cases result with
      | none => exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (ih rt current next.down)
      | some vs => exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (next.down.values rt current)

theorem Cert.loop {types} (body : Cert true names e) : Cert inside names (.loop types e) := by
  intro d n src s x ys a b r h next
  exact Follows.step (liveStep r rfl) (liveStep r rfl) (repeatBody body r h next)

end Decompiler.High.Track.Scoped
