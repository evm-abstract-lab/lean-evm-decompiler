import Decompiler.High.Track.Control
import Decompiler.High.Flow.PackedRead
import Decompiler.High.Flow.PackedEffects

/-!
These native operations still execute, including storage observations
and failures. The state fact carried to a successful successor only
concerns the surviving memory, not the storage or gas left afterwards.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

variable {P : Pre} {src : ByteArray} {s : State} {x : Locals}

abbrev oneWord (P : Pre) : Post := fun m env vs => P m env ∧ ∃ w, vs = [.uint w]

private def Returns (src : ByteArray) (s : State) (answer : Option NativeResult) : Prop :=
  ∀ ⦃t vals es⦄, answer = some (t,vals,es) → t.callStack = [] ∧
    (t.isDone = true ∨ Ready src t ∧ t.memory = s.memory ∧ ∃ w, vals = [.uint w])

private theorem fromRule (op : WordRule) (args : List UInt256)
    (arity : args.length = op.op.popArity) (r : Ready src s)
    (kept : (runOp op.op (raw s 0 args) none).memory = s.memory) :
    Returns src s (native op.name ((inputShape op.op).values args) s) := by
  obtain ⟨hi,values,events,h,top,_,out⟩ := op.mirror s 0 args [] r arity
  intro t vals es eq
  cases h.symm.trans eq
  refine ⟨top,?_⟩
  rcases out with ended | ⟨v,rfl,exactStep,ready⟩
  · exact .inl ended.2
  rw [List.append_nil] at exactStep
  rw [exactStep] at kept
  exact .inr ⟨ready,kept,v,rfl⟩

private theorem enter {limit name args} (ok : admissibleList true limit args = true)
    (enters : EntersPrimitive name)
    (same : ∀ {src s x vs}, Ready src s → P s.memory x → readArgs s.memory x args = some vs →
      Returns src s (native name vs s)) :
    Prefix P (.apply name [] args) (.apply name [] args) (oneWord P) := by
  intro src d s x a b r pre after
  apply applied r ok
  intro vs actual
  cases result : native name vs s with
  | none =>
    refine Run.stuck r.live r.live ?_
    apply liveStep r
    rw [enters,List.reverse_reverse,result]; rfl
  | some answer =>
    obtain ⟨t,vals,es⟩ := answer
    obtain ⟨top,out⟩ := same r pre actual result
    apply Run.step (nativeStep r enters result top) (nativeStep r enters result top)
    rcases out with done | ⟨ready,mem,word⟩
    · exact Run.endAt done done
    exact after ready ⟨mem.symm ▸ pre,word⟩

theorem sample (a : Read) : Prefix P (.apply a.name [] []) (.apply a.name [] []) (oneWord P) := by
  apply enter (limit := 0) rfl a.rule.enters
  intro src s x vs r _ values
  cases values
  have proof := fromRule a.rule [] (by cases a <;> rfl) r
    (Packed.readMemory a (raw s 0 []) s.memory).2
  rw [InputShape.values_nil] at proof
  exact proof

private theorem calldataWord (pos : UInt256) (r : Ready src s) :
    Returns src s (native "evm.calldataload" [.uint pos] s) := by
  apply fromRule (Effect.rule .calldataload) [pos] rfl r
  change (runOp .CALLDATALOAD (raw s 0 [pos]) none).memory = _
  unfold runOp
  dsimp only
  split <;> rfl

theorem head (index : UInt256) (bound : 4 + 32*index.toNat < UInt256.size) :
    Prefix P (.apply "abi.head" [] [.literal (.uint index)])
      (.apply "abi.head" [] [.literal (.uint index)]) (oneWord P) := by
  apply enter (limit := 0) rfl (by intro _ _ _ _ _; rfl)
  intro src s x vs r _ values
  cases values
  change Returns src s (native "abi.head" [.uint index] s)
  rw [head_read _ _ bound]
  exact calldataWord _ r

inductive Load where | calldata | storage | transient

def Load.name : Load → String
  | .calldata => "evm.calldataload"
  | .storage => "evm.sload"
  | .transient => "evm.tload"

private theorem Load.number (op : Load) (v : UInt256) (r : Ready src s) :
    Returns src s (native op.name [.uint v] s) := by
  cases op with
  | calldata => exact calldataWord v r
  | storage =>
    exact fromRule (Effect.rule .sload) [v] rfl r
      (Packed.storageMemory .sload rfl s s.memory 0 [v] (Nat.le_refl 1)).2
  | transient =>
    exact fromRule (Effect.rule .tload) [v] rfl r
      (Packed.storageMemory .tload rfl s s.memory 0 [v] (Nat.le_refl 1)).2

private theorem Load.result (op : Load) (v : Scalar) (r : Ready src s) :
    Returns src s (native op.name [v] s) := by
  cases v with
  | uint n => exact op.number n r
  | sint n =>
    have same : native op.name [.sint n] s = native op.name [.uint n] s := by cases op <;> rfl
    rw [same]; exact op.number n r
  | _ =>
    have ready := r.running
    have top := r.top
    cases s
    simp only at ready top
    subst_vars
    intro t vals es bad
    cases op <;> contradiction

theorem Load.through (op : Load) {limit arg} (ok : admissible true limit arg = true) :
    Prefix P (.apply op.name [] [arg]) (.apply op.name [] [arg]) (oneWord P) := by
  apply enter (limit := limit) (by simp [admissibleList,ok]) (by intro _ _ _ _ _; cases op <;> rfl)
  intro src s x vs r _ hit
  unfold readArgs at hit
  cases h : readTerm (some (.bytes s.memory.data.toList)) x arg <;> simp [readTerms,h] at hit
  subst vs
  exact op.result _ r

end Decompiler.High.Track
