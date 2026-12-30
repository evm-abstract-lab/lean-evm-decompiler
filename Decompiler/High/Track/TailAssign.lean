import Decompiler.High.Track.TailAssign.Deliver

/-!
Remove a terminal assignment's private temporary after helper extraction.
The proof relates execution of the complete bodies under the original
function table, code image and entry policy.
-/
namespace Decompiler.High.Track.TailAssign
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured

variable {d : Document} {s : State} {l r : Machine} {k : Nat}

private theorem initial {u v : Expr} (live : s.isDone = false) (code : Change u v) :
    Moves d 0 (machine s [] [] (.start u)) (machine s [] [] (.start v)) := by
  cases active : precompileActive s with
  | false =>
    have enter (e) : transition d (machine s [] [] (.start e)) =
        some (machine s [] [] (.eval e),[]) := by
      simp only [transition,active,Bool.false_eq_true,ite_false]; rfl
    exact .pair live (enter u) (enter v) (.eval .empty code)
  | true =>
    cases result : dispatchPrecompile s with
    | none =>
      apply Moves.stuck
      rw [step_live live]
      simp [transition,active,result]
    | some pair =>
      obtain ⟨t,events⟩ := pair
      have run (e) : transition d (machine s [] [] (.start e)) =
          some (machine t [] [] (.values []),events) := by
        simp only [transition,active,ite_true,result]; rfl
      exact .pair live (run u) (run v) (.values .empty)

private theorem running {n es} (path : Steps (language d) (n+1) l es r) : l.done = false := by
  apply Bool.eq_false_iff.mpr
  intro done
  cases path with
  | cons first _ =>
    change d.step l = _ at first
    rw [Document.halted done] at first
    contradiction

private theorem finished (ok : Related d k l r) : l.done = r.done := by
  cases ok with
  | closed eq _ => exact eq
  | silent active path _ => exact (running path).trans active.symm
  | _ => rfl

private theorem advance (ok : Related d k l r) : Moves d k l r := by
  by_cases live : l.done = false
  · cases ok with
    | start change => exact initial live change
    | eval stack change => exact Moves.eval live stack change
    | prepaid job stack clear tail => exact Moves.prepaid live job stack clear tail
    | trailing extra stack fees => exact Moves.trailing live extra stack fees
    | tail p stack shape finish => exact Moves.tail live p stack shape finish
    | values stack => exact Moves.values live stack rfl
    | transfer stack => exact Moves.transfer live stack rfl
    | args stack => exact Moves.args live stack _ _ _
    | run stack more => exact Moves.run live stack more
    | child stack => exact Moves.child live stack _
    | closed _ bad => exact Moves.stuck bad
    | silent ready path next => exact Moves.silent ready path next
  · exact Moves.halt ((Bool.not_eq_false ..).mp live)

theorem simulation (d : Document) : Simulation (language d) (language d) (Related d) :=
  ⟨fun ok => finished ok,fun ok step => advance ok step⟩

def preserve {src} {body : Expr} (original : Certificate src d) (edit : Change d.body body) :
    Certificate src {d with body} :=
  transport original (simulation d) (fun _ => ⟨0,.start edit⟩)

def publish (e : Evidence) (edit : Edit e.document.body) : Evidence :=
  ⟨e.source,{e.document with body := edit.term},preserve e.proof edit.valid⟩

end Decompiler.High.Track.TailAssign
