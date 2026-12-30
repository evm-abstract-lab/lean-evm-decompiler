import Decompiler.High.Track.LoopData
import Decompiler.High.Track.Messages
import Decompiler.High.Track.Log
import Decompiler.High.Track.FailReply

/-!
A suspended loop can make a call, including a direct GAS operand. Its
child and every nested operation are matched at the current observation
depth. When both callers resume, their complete buffers agree, including
the returned prefix. No assumption about the call's success is needed.
-/
namespace Decompiler.High.Track.Scoped
open EvmSemantics EVM EvmLang EvmLang.High Flow Simplify DecompilerBase.Structured

variable {d : Document} {n : Nat} {src : ByteArray} {s : State} {x ys : Locals}
    {a b : List Kont} {inside : Bool} {names : Names} {name : String} {es : List EvmLang.High.Expr}

private theorem invoke (k : Message) (r : Ready src s) (locals : ys.map Prod.fst = names)
    (next : Resume d n src x a b inside names) (vs : List Scalar) :
    Follows d n (machine s (ys++x) a (.args (.prim k.name []) vs.reverse []))
      (machine s (ys++x) b (.args (.prim k.name []) vs.reverse [])) := by
  refine Transfer.message Matching.finite k r s.memory (fun _ _ => rfl) ?_
  intro p _ t rt out wrote flag
  rw [← wrote]
  exact next.values rt locals

theorem Cert.message (k : Message) (ok : Transfer.supported true es = true) :
    Cert inside names (.apply k.name [] es) := by
  intro d n src s x ys a b r h next
  unfold Transfer.supported at ok
  split at ok
  · apply Follows.step (liveStep r rfl) (liveStep r rfl)
    apply Follows.step (liveStep r rfl) (liveStep r rfl)
    have gas : Cert inside names (.apply "evm.gas" [] []) :=
      Cert.native (es := []) (name := "evm.gas") (k := 0) rfl rfl
    refine gas r h ⟨?_,?_⟩
    · intro t zs vs rt current
      cases vs with
      | nil => exact .ofRun (.stuck rt.live rt.live (liveStep rt rfl))
      | cons v rest =>
        cases rest with
        | cons => exact .ofRun (.stuck rt.live rt.live (liveStep rt rfl))
        | nil =>
          apply Follows.step (liveStep rt rfl) (liveStep rt rfl)
          apply arguments rt ok
          intro args _
          rw [← List.reverse_cons]
          exact invoke k rt current next _
    · intro t zs result yes rt current
      exact Follows.step (liveStep rt rfl) (liveStep rt rfl) (next.transfer yes rt current)
  · apply Follows.step (liveStep r rfl) (liveStep r rfl)
    apply arguments r ok
    intro vs _
    rw [List.append_nil]
    exact invoke k r h next vs

theorem Cert.indexRead (ok : admissibleList true limit es = true) (allowed : indexed name = true) :
    Cert inside names (.apply name [] es) := by
  apply Cert.primitive ok (indexed_enters allowed)
  intro src s vs t vals events ready hit
  obtain ⟨_,top,move⟩ := indexed_step allowed ready hit s.memory
  exact ⟨top,fun live => (move live).1⟩

theorem Cert.log (ok : admissibleList true limit es = true) (allowed : logging name = true) :
    Cert inside names (.apply name [] es) := by
  apply Cert.primitive ok (logging_enters allowed)
  intro src s vs t vals events ready hit
  obtain ⟨_,top,move⟩ := logging_step allowed ready hit s.memory (fun _ _ _ => rfl)
  exact ⟨top,fun live => (move live).1⟩

theorem Cert.ends {e : EvmLang.High.Expr}
    (stop : Erase.Keeps Eq true e e (fun _ _ => False)) : Cert inside names e := by
  intro d n src s x ys a b r _ _
  exact .ofRun (stop r rfl (by simp) (fun _ _ impossible => impossible.elim))

theorem Cert.independentExit {e : EvmLang.High.Expr} (stop : Erase.IndependentExit e) :
    Cert inside names e := by
  intro d n src s x ys a b r _ _
  exact .ofRun (stop (m := s.memory) r)

end Decompiler.High.Track.Scoped
