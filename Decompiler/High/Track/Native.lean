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

private def Outcome (src : ByteArray) (s : State) (kind : Flow.Result) (answer : Option NativeResult) : Prop :=
  ∀ ⦃t vals es⦄, answer = some (t,vals,es) → t.callStack = [] ∧
    (t.isDone = true ∨ Ready src t ∧ t.memory = s.memory ∧ ∃ w, vals = kind.values w)

private abbrev Returns (src : ByteArray) (s : State) := Outcome src s .word

private theorem fromRule {kind} (op : Rule kind) (args : List UInt256)
    (arity : args.length = op.op.popArity) (r : Ready src s)
    (kept : (runOp op.op (raw s 0 args) none).memory = s.memory) :
    Outcome src s kind (native op.name ((inputShape op.op).values args) s) := by
  obtain ⟨hi,values,events,h,top,_,out⟩ := op.mirror s 0 args [] r arity
  intro t vals es eq
  cases h.symm.trans eq
  refine ⟨top,?_⟩
  rcases out with ended | ⟨v,rfl,exactStep,ready⟩
  · exact .inl ended.2
  rw [List.append_nil] at exactStep
  rw [exactStep] at kept
  exact .inr ⟨ready,kept,v,rfl⟩

private theorem enter (kind : Flow.Result) {limit name args} (ok : admissibleList true limit args = true)
    (enters : EntersPrimitive name)
    (same : ∀ {src s x vs}, Ready src s → P s.memory x → readArgs s.memory x args = some vs →
      Outcome src s kind (native name vs s)) :
    Prefix P (.apply name [] args) (.apply name [] args)
      (fun m env vs => P m env ∧ ∃ w, vs = kind.values w) := by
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
  apply enter .word (limit := 0) rfl a.rule.enters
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
  apply enter .word (limit := 0) rfl (by intro _ _ _ _ _; rfl)
  intro src s x vs r _ values
  cases values
  change Returns src s (native "abi.head" [.uint index] s)
  rw [head_read _ _ bound]
  exact calldataWord _ r

/-- Leave the gas read exactly where it occurs. Its value is unknown,
    but the read and its event cannot invalidate the memory image. -/
theorem sampleGas : Prefix P (.apply "evm.gas" [] []) (.apply "evm.gas" [] []) (oneWord P) := by
  apply enter .word (limit := 0) rfl (Effect.rule .gas).enters
  intro src s x vs r _ values
  cases values
  apply fromRule (Effect.rule .gas) [] rfl r
  change (runOp .GAS (raw s 0 []) none).memory = _
  unfold runOp
  dsimp only
  split <;> rfl

inductive Load where
  | calldata | storage | transient | balance | extcodesize | extcodehash | blockhash | blobhash

def Load.name : Load → String
  | .calldata => "evm.calldataload"
  | .storage => "evm.sload"
  | .transient => "evm.tload"
  | .balance => "evm.balance"
  | .extcodesize => "evm.extcodesize"
  | .extcodehash => "evm.extcodehash"
  | .blockhash => "evm.blockhash"
  | .blobhash => "evm.blobhash"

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
  | balance =>
    apply fromRule (Effect.rule .balance) [v] rfl r
    change (runOp .BALANCE (raw s 0 [v]) none).memory = _
    unfold runOp
    dsimp only
    split
    · simp only [callOperation,stepF.env,show (raw s 0 [v]).stack = [v] from rfl]
      by_cases paid : Gas.balanceTotal (raw s 0 [v]) v ≤ (raw s 0 [v]).gasAvailable
      · rw [dite_eq_left paid]; rfl
      · rw [dite_eq_right paid]; rfl
    · rfl
  | extcodesize =>
    apply fromRule (Effect.rule .extcodesize) [v] rfl r
    change (runOp .EXTCODESIZE (raw s 0 [v]) none).memory = _
    unfold runOp
    dsimp only
    split
    · simp only [callOperation,stepF.env,show (raw s 0 [v]).stack = [v] from rfl]
      by_cases paid : Gas.extcodesizeTotal (raw s 0 [v]) v ≤ (raw s 0 [v]).gasAvailable
      · rw [dite_eq_left paid]; rfl
      · rw [dite_eq_right paid]; rfl
    · rfl
  | extcodehash =>
    apply fromRule (Effect.rule .extcodehash) [v] rfl r
    change (runOp .EXTCODEHASH (raw s 0 [v]) none).memory = _
    unfold runOp
    dsimp only
    split
    · simp only [callOperation,stepF.env,show (raw s 0 [v]).stack = [v] from rfl]
      by_cases paid : Gas.extcodehashTotal (raw s 0 [v]) v ≤ (raw s 0 [v]).gasAvailable
      · rw [dite_eq_left paid]; rfl
      · rw [dite_eq_right paid]; rfl
    · rfl
  | blockhash =>
    apply fromRule (Effect.rule .blockhash) [v] rfl r
    change (runOp .BLOCKHASH (raw s 0 [v]) none).memory = _
    unfold runOp
    dsimp only
    split <;> rfl
  | blobhash =>
    apply fromRule (Effect.rule .blobhash) [v] rfl r
    change (runOp .BLOBHASH (raw s 0 [v]) none).memory = _
    unfold runOp
    dsimp only
    split <;> rfl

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
  apply enter .word (limit := limit) (by simp [admissibleList,ok]) (by intro _ _ _ _ _; cases op <;> rfl)
  intro src s x vs r _ hit
  unfold readArgs at hit
  cases h : readTerm (some (.bytes s.memory.data.toList)) x arg <;> simp [readTerms,h] at hit
  subst vs
  exact op.result _ r

inductive Write where | storage | transient

def Write.name : Write → String
  | .storage => "evm.sstore"
  | .transient => "evm.tstore"

private theorem Write.numbers (op : Write) (k v : UInt256) (r : Ready src s) :
    Outcome src s .unit (native op.name [.uint k,.uint v] s) := by
  cases op with
  | storage =>
    exact fromRule (Effect.rule .sstore) [k,v] rfl r
      (Packed.storageMemory .sstore rfl s s.memory 0 [k,v] (Nat.le_refl 2)).2
  | transient =>
    exact fromRule (Effect.rule .tstore) [k,v] rfl r
      (Packed.storageMemory .tstore rfl s s.memory 0 [k,v] (Nat.le_refl 2)).2

open private EvmLang.High.invoke EvmLang.High.nativeInputs from EvmLang.Native

private theorem Write.typed (op : Write) (k v : Scalar) {s out}
    (h : native op.name [k,v] s = some out) :
    Pure.ScalarKind k = .number ∧ Pure.ScalarKind v = .number := by
  have invoked : native op.name [k,v] s = EvmLang.High.invoke op.name [k,v] s := by cases op <;> rfl
  rw [invoked] at h
  unfold EvmLang.High.invoke at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨operation,found,_,ok,_⟩ := h
  have required : EvmLang.High.nativeInputs op.name operation = [.number,.number] := by
    cases op <;> cases found <;> rfl
  simp [guard,required] at ok
  have number (a : Pure.Kind) (tested : (Pure.Kind.number == a) = true) : a = .number := by
    cases a <;> first | rfl | contradiction
  exact ⟨number _ ok.2.2.1,number _ ok.2.2.2⟩

private theorem Write.result (op : Write) (k v : Scalar) (r : Ready src s) :
    Outcome src s .unit (native op.name [k,v] s) := by
  intro t vals es hit
  obtain ⟨key,value⟩ := op.typed k v hit
  cases k <;> try contradiction
  all_goals cases v <;> try contradiction
  all_goals
    rename_i a b
    apply op.numbers a b r
    cases op <;> exact hit

/-- Keep the store and its exact event. A static-context failure or a
    gas fault cannot resume the sequence. A successful store changes the
    world but leaves the word facts about this frame's memory intact. -/
theorem Write.through (op : Write) {limit key val}
    (ok : admissibleList true limit [key,val] = true) :
    Prefix P (.apply op.name [] [key,val]) (.apply op.name [] [key,val]) (fun m x _ => P m x) := by
  intro src d s x a b r pre after
  apply enter .unit ok (by intro _ _ _ _ _; cases op <;> rfl) _ r pre
  · intro t vs ready same
    exact after ready same.1
  intro src s x vs ready _ hit
  unfold readArgs at hit
  cases left : readTerm (some (.bytes s.memory.data.toList)) x key <;>
    cases right : readTerm (some (.bytes s.memory.data.toList)) x val <;>
      simp [readTerms,left,right] at hit
  subst vs
  exact op.result _ _ ready

end Decompiler.High.Track
