import Decompiler.High.Track.Native
import Decompiler.High.Track.Indexed

/-!
Both machines execute the original native read. Only a returning read can
pass information about the execution environment to the continuations.
-/
namespace Decompiler.High.Track.EnvNative
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

/-- A named sample identifies the returned word in the successor state.
    An unnamed sample carries only the unchanged execution environment. -/
def Sample (a : Option Flow.Read) (e : EvmLang.High.Expr) : Prop :=
  ∀ {src d s x left right}, Flow.Ready src s →
    (∀ {t : State} {w : UInt256}, Flow.Ready src t → t.executionEnv = s.executionEnv →
      (∀ r, a = some r → w = r.value t) →
      Track.Run d (Flow.machine t x left (.values [.uint w]))
        (Flow.machine t x right (.values [.uint w]))) →
    Track.Run d (Flow.machine s x left (.eval e)) (Flow.machine s x right (.eval e))

def stable : Read → Bool
  | .returndatasize | .selfbalance => false
  | _ => true

theorem stable_value {s t : State} {r : Read} (env : t.executionEnv = s.executionEnv)
    (ok : stable r = true) : r.value t = r.value s := by
  cases r <;> simp [stable, Read.value, env] at ok ⊢

variable {src : ByteArray} {s : State} {a : Option Read}

private def Outcome (a : Option Read) (src : ByteArray) (s : State)
    (answer : Option NativeResult) : Prop :=
  ∀ ⦃t vals es⦄, answer = some (t,vals,es) → t.callStack = [] ∧
    (t.isDone = true ∨ Ready src t ∧ t.executionEnv = s.executionEnv ∧
      ∃ w, vals = [.uint w] ∧ ∀ r, a = some r → w = r.value t)

private theorem fromRule (op : WordRule) (args : List UInt256)
    (arity : args.length = op.op.popArity) (ready : Ready src s)
    (kept : (runOp op.op (raw s 0 args) none).executionEnv = s.executionEnv)
    (word : ∀ {t w}, Ready src t → runOp op.op (raw s 0 args) none = raw t (0+1) [w] →
      ∀ r, a = some r → w = r.value t) :
    Outcome a src s (native op.name ((inputShape op.op).values args) s) := by
  obtain ⟨hi,vals,es,call,top,_,out⟩ := op.mirror s 0 args [] ready arity
  intro t vs events hit
  cases call.symm.trans hit
  refine ⟨top,?_⟩
  rcases out with done | ⟨v,rfl,step,next⟩
  · exact .inl done.2
  rw [List.append_nil] at step
  rw [step] at kept
  exact .inr ⟨next,kept,v,rfl,word next step⟩

private theorem enter {limit name args} (ok : admissibleList true limit args = true)
    (enters : EntersPrimitive name)
    (outcome : ∀ {src s x vs}, Ready src s → readArgs s.memory x args = some vs →
      Outcome a src s (native name vs s)) : Sample a (.apply name [] args) := by
  intro src d s x left right ready after
  apply applied ready ok
  intro vs actual
  cases call : native name vs s with
  | none =>
    refine Run.stuck ready.live ready.live ?_
    apply liveStep ready
    rw [enters,List.reverse_reverse,call]
    rfl
  | some result =>
    obtain ⟨t,vals,es⟩ := result
    obtain ⟨top,out⟩ := outcome ready actual call
    apply Run.step (nativeStep ready enters call top) (nativeStep ready enters call top)
    rcases out with done | ⟨next,env,w,rfl,value⟩
    · exact Run.endAt done done
    exact after next env value

open private Decompiler.High.Flow.Packed.readValue from Decompiler.High.Flow.PackedRead

private theorem getter (r : Read) : Sample (some r) (.apply r.name [] []) := by
  apply enter (limit := 0) rfl r.rule.enters
  intro src s x vs ready values
  cases values
  have kept : (runOp r.op (raw s 0 []) none).executionEnv = s.executionEnv := by
    unfold runOp
    dsimp only
    split
    · cases r <;> rfl
    · rfl
  have proof := fromRule (a := some r) r.rule [] (by cases r <;> rfl) ready kept (by
    intro t w next step other eq
    cases eq
    exact (Decompiler.High.Flow.Packed.readValue r next.running step).symm)
  rw [InputShape.values_nil] at proof
  exact proof

open private Decompiler.High.Flow.Effect.model Decompiler.High.Flow.kernel
  Decompiler.High.Flow.kernelShape from Decompiler.High.Flow.Effects

private theorem effectEnv (op : Effect) (s : State) (args : List UInt256)
    (arity : args.length = op.op.popArity) :
    (runOp op.op (raw s 0 args) none).executionEnv = s.executionEnv := by
  have step := op.model s 0 args [] arity
  rw [List.append_nil] at step
  rw [step]
  cases result : Decompiler.High.Flow.kernel op s args with
  | error => rfl
  | ok pair =>
    obtain ⟨w,v⟩ := pair
    exact (Decompiler.High.Flow.kernelShape result).1

private def Unary (name : String) : Prop :=
  ∀ {src s}, Ready src s → ∀ v, Outcome none src s (native name [v] s)

private theorem load (op : Effect) (ok : Packed.independent op = true)
    (word : op.shape = .word) : Unary op.name := by
  intro src s ready v
  have normalize : native op.name [v] s =
      v.numeric.bind (fun n => native op.name [.uint n] s) := by
    have live := ready.running
    have top := ready.top
    cases s
    simp only at live top
    subst_vars
    cases op <;> try contradiction
    all_goals cases v <;> rfl
  rw [normalize]
  cases v.numeric with
  | none => intro t vs es hit; contradiction
  | some n =>
    have kept := effectEnv op s [n] (by cases op <;> first | rfl | contradiction)
    cases op <;> try contradiction
    case sload => exact fromRule (Effect.rule .sload) [n] rfl ready kept (by simp)
    case tload => exact fromRule (Effect.rule .tload) [n] rfl ready kept (by simp)
    case calldataload => exact fromRule (Effect.rule .calldataload) [n] rfl ready kept (by simp)

private theorem head : Unary "abi.head" := by
  intro src s ready v t vals es hit
  cases h : v.numeric with
  | none => simp [native,h] at hit
  | some i =>
    by_cases bound : 4 + 32 * i.toNat < UInt256.size
    · have eq : native "abi.head" [v] s =
          native "evm.calldataload" [.uint (.ofNat (4 + 32 * i.toNat))] s := by
        simp [native,h,guard,bound]
      rw [eq] at hit
      exact load .calldataload rfl rfl ready _ hit
    · simp [native,h,guard,bound] at hit
      contradiction

private def unary? (name : String) (enters : EntersPrimitive name) (result : Unary name)
    (arg : EvmLang.High.Expr) : Option (Σ a : Option Read, PLift (Sample a (.apply name [] [arg]))) :=
  -- A direct local can use any ID. For compound terms use the usual Track bound.
  let limit := match arg with | .var n => n+1 | _ => 1048576
  if ok : admissible true limit arg then
    some ⟨none,⟨by
      apply enter (limit := limit) (by simp [admissibleList,ok]) enters
      intro src s x vs ready hit
      unfold readArgs at hit
      cases h : readTerm (some (.bytes s.memory.data.toList)) x arg <;> simp [readTerms,h] at hit
      subst vs
      exact result ready _⟩⟩
  else none

open private Decompiler.High.Track.indexed_load from Decompiler.High.Track.Indexed

/-- Indexed calldata loads preserve the message projections even when
    neither the input address nor the resulting value is known. Keep
    the native operation itself and its failure behavior. -/
private def indexed? (name : String) (args : List EvmLang.High.Expr) :
    Option (Σ a : Option Read, PLift (Sample a (.apply name [] args))) := do
  if ok : indexed name then
    if inputs : admissibleList true 1048576 args then
      return ⟨none,⟨by
        apply enter inputs (indexed_enters ok)
        intro src s x vs ready _ t vals es hit
        obtain ⟨p,same⟩ := Decompiler.High.Track.indexed_load ok hit
        rw [same] at hit
        exact load .calldataload rfl rfl ready _ hit⟩⟩
    else none
  else none

private def getters : List Read :=
  [.caller, .callvalue, .calldatasize, .address, .origin, .codesize, .gasprice,
   .coinbase, .timestamp, .number, .prevrandao, .gaslimit, .chainid, .basefee, .blobbasefee]

/-- Recognize unmetered reads. An outer `none` declines the expression.
    A successful match with an inner `none` leaves the result word unknown. -/
def sample? : (e : EvmLang.High.Expr) → Option (Σ a : Option Flow.Read, PLift (Sample a e))
  | .apply name [] [] => do
    let ⟨r,found⟩ ← (getters.find? (fun r : Read => r.name == name)).attach
    have same := List.find?_some found
    have eq : r.name = name := eq_of_beq same
    return ⟨some r,⟨eq ▸ getter r⟩⟩
  | .apply "evm.sload" [] [arg] =>
    unary? _ (Effect.rule .sload).enters (load .sload rfl rfl) arg
  | .apply "evm.tload" [] [arg] =>
    unary? _ (Effect.rule .tload).enters (load .tload rfl rfl) arg
  | .apply "evm.calldataload" [] [arg] =>
    unary? _ (Effect.rule .calldataload).enters (load .calldataload rfl rfl) arg
  | .apply "abi.head" [] [arg] =>
    unary? _ (by intro _ _ _ _ _; rfl) head arg
  | .apply name [] [base,i] => indexed? name [base,i]
  | _ => none

/-- The lookup table recognizes precisely the stable zero-argument reads. -/
theorem sample?_read (r : Read) :
    (sample? (.apply r.name [] [])).map (·.1) =
      if stable r then some (some r) else none := by
  cases r <;> rfl

end Decompiler.High.Track.EnvNative
