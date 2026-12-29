import Decompiler.High.Track.EnvSteps
import Decompiler.High.Track.Registers

/-! A repeat read of an immutable message field can use its earlier result.
The new program still evaluates the getter's base fee at this exact point. -/
namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow

open private Decompiler.High.Flow.readResult Decompiler.High.Flow.Read.highApply
  Decompiler.High.Flow.Read.nativeRead Decompiler.High.Flow.Read.quiet
  Decompiler.High.Flow.Read.collected from Decompiler.High.Flow.Environment

private theorem readNative {src s} (r : Flow.Read) (ready : Ready src s) :
    let fee := Gas.baseCost .Osaka r.op
    native r.name [] s =
      if fee ≤ s.gasAvailable then some (raw (deduct s fee) (s.pc+1) [],[.uint (r.value s)],[])
      else some (fault (raw s s.pc []),[],observeExit (fault s)) := by
  let fee := Gas.baseCost .Osaka r.op
  let input := raw s s.pc []
  let paid := Decompiler.High.Flow.readResult input (r.value s) fee
  have call := r.nativeRead ready
  have act := r.highApply ready
  dsimp only at call act ⊢
  rw [call,act]
  by_cases enough : fee ≤ s.gasAvailable
  · rw [ite_eq_left enough,ite_eq_left enough]
    change collect r.op paid (operationEvents r.op input paid ++ observeExit paid) = _
    have live : Ready src paid := ⟨ready.running,ready.top,ready.code,ready.osaka,ready.inactive⟩
    rw [r.quiet,observeLive live]
    exact r.collected s [] s.pc _ _ ready
  · rw [ite_eq_right enough,ite_eq_right enough]
    change collect r.op (fault input) (operationEvents r.op input (fault input) ++
      observeExit (fault input)) = _
    have no : (fault input).isRunning = false := rfl
    simp only [collect,r.quiet,List.nil_append,no,Bool.and_false,Bool.false_eq_true,ite_false]
    rfl

/-- A known literal or a previously saved local can replace a native
    getter only after paying its exact price at the same point. -/
theorem chargedRead {src d s x a b value} (r : Flow.Read) (ready : Ready src s)
    (read : ∀ ⦃t⦄, Ready src t →
      Document.step d (machine t x b (.eval value)) =
        some (machine t x b (.values [.uint (r.value s)]),[]))
    (next : ∀ ⦃t : State⦄, Ready src t → t.executionEnv = s.executionEnv → t.returnData = s.returnData →
      Run d (machine t x a (.values [.uint (r.value s)])) (machine t x b (.values [.uint (r.value s)]))) :
    Run d (machine s x a (.eval (.apply r.name [] [])))
      (machine s x b (.eval (.meter [.fixed (Gas.baseCost .Osaka r.op)] value))) := by
  let cost := Gas.baseCost .Osaka r.op
  have enter : d.step (machine s x a (.eval (.apply r.name [] []))) =
      some (machine s x a (.args (.prim r.name []) [] []),[]) := liveStep ready rfl
  refine Run.left ready.live (.one enter) ?_
  have call := readNative r ready
  have price := feeStep (d := d) (env := x) (ks := b) ready cost value
  dsimp only at call price
  by_cases enough : cost ≤ s.gasAvailable
  · rw [ite_eq_left enough] at call price
    rw [observeLive (ready.deduct cost)] at price
    apply Run.step (nativeStep ready r.rule.enters call ready.top) price
    let t := raw (deduct s cost) (s.pc+1) []
    have live : Ready src t := (ready.deduct cost).raw _ _
    have get := read (ready.deduct cost)
    refine Run.right live.live ((Silent.one (afterFee (ready.deduct cost))).then (.one get)) ?_
    exact Registers.replace d (next live rfl rfl) live.top s.pc s.stack
  · rw [ite_eq_right enough] at call price
    exact Run.step (nativeStep ready r.rule.enters call ready.top) price
      (Run.endAt (ready.raw s.pc []).faultDone ready.faultDone)

private theorem localRead {src d s a b n} {x : Locals} (r : Flow.Read) (ready : Ready src s)
    (old : x.lookup n = some (.uint (r.value s)))
    (next : ∀ ⦃t : State⦄, Ready src t → t.executionEnv = s.executionEnv →
      Run d (machine t x a (.values [.uint (r.value s)])) (machine t x b (.values [.uint (r.value s)]))) :
    Run d (machine s x a (.eval (.apply r.name [] [])))
      (machine s x b (.eval (.meter [.fixed (Gas.baseCost .Osaka r.op)] (.var n)))) := by
  apply chargedRead r ready _ (fun _ t eq _ => next t eq)
  intro t live
  apply liveStep live
  change (do let w ← x.lookup n
             some (machine t x b (.values [w]),[])) = _
  rw [old]
  rfl

/-- Replace a stable getter by a local at its original gas checkpoint.
    Only the paid path reaches the continuation. -/
theorem Gives.cached {q : Names} {n : Nat} (r : Flow.Read) (ok : EnvNative.stable r = true)
    (old : (n, Key.field r ok) ∈ q) :
    Gives q (.apply r.name [] []) (.meter [.fixed (Gas.baseCost .Osaka r.op)] (.var n))
      (some (.field r ok)) := by
  intro src d s x a b ready h next
  apply localRead r ready (h _ _ old)
  intro t live env
  apply next live (h.keep env)
  intro k eq
  cases eq
  exact congrArg Scalar.uint (EnvNative.stable_value env.symm ok)

end Decompiler.High.Track.Decisions
