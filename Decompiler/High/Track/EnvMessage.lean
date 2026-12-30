import Decompiler.High.Track.EnvGroup
import Decompiler.High.Track.Messages

namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private EnvNative.enter EnvNative.fromRule EnvNative.effectEnv from Decompiler.High.Track.EnvNative

/-- Evaluate GAS at its original position. Its word is an operand only. -/
private theorem gas : EnvNative.Sample none (.apply "evm.gas" [] []) := by
  apply EnvNative.enter (limit := 0) rfl (Effect.rule .gas).enters
  intro src s x vs ready values
  cases values
  exact EnvNative.fromRule (a := none) (Effect.rule .gas) [] rfl ready
    (EnvNative.effectEnv .gas s [] rfl) (by simp)

/-- The caller's stable names survive a message. The continuation receives
    the actual status and return data without gaining facts about either. -/
theorem Yields.message {args} (q : Names) (k : Message) (ok : Transfer.supported true args = true) :
    Yields q (.apply k.name [] args) (.apply k.name [] args) := by
  intro src d s x a b r h next
  have invoke {t : State} (rt : Ready src t) (kept : Holds q t x) (vs : List Scalar) :
      Run d (machine t x a (.args (.prim k.name []) vs.reverse []))
        (machine t x b (.args (.prim k.name []) vs.reverse [])) := by
    refine Transfer.messageWithEnv Scoped.Matching.full k rt t.memory (fun _ _ => rfl) ?_
    intro p _ u live env out wrote flag
    rw [← wrote]
    exact next live (kept.keep env)
  unfold Transfer.supported at ok
  split at ok
  · apply Run.step (liveStep r rfl) (liveStep r rfl)
    apply Run.step (liveStep r rfl) (liveStep r rfl)
    refine gas r ?_
    intro t w rt env _
    apply Run.step (liveStep rt rfl) (liveStep rt rfl)
    refine Erase.collected (m := t.memory) [.uint w] rt ok rfl ?_
    intro vs _
    rw [← List.reverse_cons]
    exact invoke rt (h.keep env) _
  · exact applied r ok (fun vs _ => invoke r h vs)

end Decompiler.High.Track.Decisions
