import Decompiler.High.Track.EnvSteps
import Decompiler.High.Track.Log

namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

private def UnitOutcome (src : ByteArray) (s : State) (answer : Option NativeResult) : Prop :=
  ∀ ⦃t vals es⦄, answer = some (t,vals,es) → t.callStack = [] ∧
    (t.isDone = true ∨ Ready src t ∧ t.executionEnv = s.executionEnv ∧ vals = [.unit])

private theorem unitApply {q : Names} {limit name args}
    (ok : admissibleList true limit args = true) (enters : EntersPrimitive name)
    (result : ∀ {src s x vs}, Ready src s → readArgs s.memory x args = some vs →
      UnitOutcome src s (native name vs s)) :
    Gives q (.apply name [] args) (.apply name [] args) none := by
  intro src d s x a b ready h next
  apply applied ready ok
  intro vs actual
  cases call : native name vs s with
  | none =>
    refine Run.stuck ready.live ready.live ?_
    apply liveStep ready
    rw [enters,List.reverse_reverse,call]
    rfl
  | some answer =>
    obtain ⟨t,vals,es⟩ := answer
    obtain ⟨top,out⟩ := result ready actual call
    apply Run.step (nativeStep ready enters call top) (nativeStep ready enters call top)
    rcases out with done | ⟨live,env,rfl⟩
    · exact Run.endAt done done
    exact next live (h.keep env) (by simp [Match])

open private Write.typed from Decompiler.High.Track.Native
open private EnvNative.effectEnv from Decompiler.High.Track.EnvNative

private theorem writeWords {src s} (ready : Ready src s) (op : Track.Write) (k v : UInt256) :
    UnitOutcome src s (native op.name [.uint k,.uint v] s) := by
  have store (rule : Rule .unit) (arity : [k,v].length = rule.op.popArity)
      (env : (runOp rule.op (raw s 0 [k,v]) none).executionEnv = s.executionEnv) :
      UnitOutcome src s (native rule.name ((inputShape rule.op).values [k,v]) s) := by
    obtain ⟨_,_,_,call,top,_,out⟩ := rule.mirror s 0 [k,v] [] ready arity
    intro t vals es hit
    cases call.symm.trans hit
    refine ⟨top,?_⟩
    rcases out with done | ⟨_,rfl,step,live⟩
    · exact .inl done.2
    rw [List.append_nil] at step
    rw [step] at env
    exact .inr ⟨live,env,rfl⟩
  cases op with
  | storage => exact store (Effect.rule .sstore) rfl (EnvNative.effectEnv .sstore s [k,v] rfl)
  | transient => exact store (Effect.rule .tstore) rfl (EnvNative.effectEnv .tstore s [k,v] rfl)

/-- Both machines perform the write. Only the existing local and environment
    facts survive a successful return, with no tracked storage value. -/
theorem Gives.write (q : Names) (op : Track.Write) {limit key val}
    (ok : admissibleList true limit [key,val] = true) :
    Gives q (.apply op.name [] [key,val]) (.apply op.name [] [key,val]) none := by
  apply unitApply ok (by intro _ _ _ _ _; cases op <;> rfl)
  intro src s x vs ready actual t vals es hit
  simp [readArgs,readTerms,bind,Option.bind_eq_some_iff] at actual
  obtain ⟨k,-,_,⟨v,-,rfl⟩,rfl⟩ := actual
  obtain ⟨keyKind,valKind⟩ := Write.typed op k v hit
  cases k <;> try contradiction
  all_goals cases v <;> try contradiction
  all_goals
    rename_i a b
    apply writeWords ready op a b
    cases op <;> exact hit

open private staged Track.emit logFrame collectLog readyLog from Decompiler.High.Track.Log

theorem Gives.emit (q : Names) {name args limit} (event : logging name = true)
    (ok : admissibleList true limit args = true) :
    Gives q (.apply name [] args) (.apply name [] args) none := by
  apply unitApply ok (logging_enters event)
  intro src s x vs ready _ t vals es hit
  obtain ⟨op,p,n,topics,_,run⟩ := staged event hit
  rw [run ready] at hit
  let y := applyOperation (.Log op) {s with stack := p :: n :: topics}
  obtain ⟨_,top,env,_⟩ := logFrame op s p n topics s.memory rfl
  have empty : y.callStack = [] := top.trans ready.top
  dsimp only [Track.emit] at hit
  rw [collectLog _ _ _ empty] at hit
  cases active : y.isRunning with
  | false =>
    simp only [active,Bool.false_eq_true,ite_false,Option.some.injEq,Prod.mk.injEq] at hit
    rw [← hit.1]
    exact ⟨empty,.inl (by simp [State.isDone,State.isHalted,empty,active])⟩
  | true =>
    rw [active] at hit
    cases hit
    exact ⟨empty,.inr ⟨(readyLog ready empty env active).raw y.pc [],env,rfl⟩⟩

end Decompiler.High.Track.Decisions
