import Decompiler.High.Track.Native

/-!
These primitives still execute at the original site. Replacing the private
buffer commutes with the whole native result, including a terminal fault.
The argument list is shared between the two executions.
-/
namespace Decompiler.High.Track
open EvmLang EvmLang.High EvmSemantics EVM Flow

private def reads : List Read :=
  [.caller, .callvalue, .address, .calldatasize, .origin, .codesize, .gasprice,
   .returndatasize, .coinbase, .timestamp, .number, .prevrandao, .gaslimit,
   .chainid, .selfbalance, .basefee, .blobbasefee]

private def effects : List Effect :=
  [.sload, .sstore, .calldataload, .balance, .tload, .tstore, .gas,
   .extcodesize, .extcodehash, .blockhash, .blobhash]

/-- Native calls that can run across a difference in private memory.
    The native evaluator still checks argument kinds, arity and head bounds. -/
def independent (name : String) : Bool :=
  ("abi.head" :: (effects.map Effect.name ++ reads.map Read.name)).contains name

private theorem classify {name} (ok : independent name = true) :
    name = "abi.head" ∨ (∃ a ∈ effects, a.name = name) ∨ (∃ a ∈ reads, a.name = name) := by
  simpa only [independent, List.contains_iff_mem, List.mem_cons, List.mem_append, List.mem_map] using ok

theorem independent_enters {name} (ok : independent name = true) : EntersPrimitive name := by
  rcases classify ok with rfl | ⟨a,_,rfl⟩ | ⟨a,_,rfl⟩
  · intro _ _ _ _ _; rfl
  · exact a.rule.enters
  · exact a.rule.enters

open private EvmLang.High.invoke EvmLang.High.operation EvmLang.High.nativeInputs
  EvmLang.High.nativeOutputs from EvmLang.Native

private structure WordCall (name : String) (op : Operation) : Prop where
  dispatch : ∀ args s, native name args s = EvmLang.High.invoke name args s
  found : EvmLang.High.operation name = some op
  inputs : EvmLang.High.nativeInputs name op = List.replicate op.popArity .number
  shape : inputShape op = .words
  small : op.popArity ≤ 2

private theorem readCall (a : Read) : WordCall a.name a.op := by
  cases a <;> exact ⟨fun _ _ => rfl,rfl,rfl,rfl,by decide⟩

private theorem effectCall (a : Effect) (ok : a ∈ effects) : WordCall a.name a.op := by
  cases a
  case log0 | log1 | log2 | log3 | log4 => simp [effects] at ok
  all_goals exact ⟨fun _ _ => rfl,rfl,rfl,rfl,by decide⟩

/-- Recover the exact word operands from the pinned evaluator's guard.
    Signed inputs stage the same bit patterns as their unsigned views. -/
private theorem words (name : String) {args : List Scalar} {n : Nat} (small : n ≤ 2)
    (typed : (List.replicate n Pure.Kind.number == args.map Pure.ScalarKind) = true) :
    ∃ xs : List UInt256, xs.length = n ∧ ∀ s,
      EvmLang.High.invoke name args s = EvmLang.High.invoke name (xs.map Scalar.uint) s := by
  have number (v : Scalar) (h : (Pure.Kind.number == Pure.ScalarKind v) = true) :
      ∃ w, v = .uint w ∨ v = .sint w := by
    cases v <;> first | contradiction | exact ⟨_,.inl rfl⟩ | exact ⟨_,.inr rfl⟩
  rcases n with _ | _ | _ | n
  · cases args
    · exact ⟨[],rfl,fun _ => rfl⟩
    · contradiction
  · rcases args with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> simp [List.replicate_succ] at typed
    obtain ⟨w,rfl | rfl⟩ := number x typed <;> exact ⟨[w],rfl,fun _ => rfl⟩
  · rcases args with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩ <;> simp [List.replicate_succ] at typed
    obtain ⟨k,rfl | rfl⟩ := number x typed.1
    all_goals
      obtain ⟨v,rfl | rfl⟩ := number y typed.2 <;> exact ⟨[k,v],rfl,fun _ => rfl⟩
  · omega

private theorem WordCall.normalize {name op args s out} (info : WordCall name op)
    (hit : native name args s = some out) :
    ∃ xs : List UInt256, xs.length = op.popArity ∧ ∀ st,
      native name args st = native name ((inputShape op).values xs) st := by
  rw [info.dispatch] at hit
  unfold EvmLang.High.invoke at hit
  simp only [bind, Option.bind_eq_some_iff] at hit
  obtain ⟨actual,found,_,ok,_⟩ := hit
  rw [info.found] at found
  cases found
  have typed : (List.replicate op.popArity Pure.Kind.number == args.map Pure.ScalarKind) = true := by
    by_contra bad
    simp [guard,info.inputs,bad] at ok
  obtain ⟨xs,arity,eq⟩ := words name info.small typed
  refine ⟨xs,arity,fun st => ?_⟩
  rw [info.dispatch,info.dispatch,info.shape]
  exact eq st

private theorem collectMemory {op s events t vals es}
    (hit : collect op s events = some (t,vals,es)) (m : ByteArray) :
    collect op {s with memory := m} events = some ({t with memory := m},vals,es) := by
  have same : ({s with memory := m} : State).isRunning = s.isRunning := rfl
  simp only [collect,same] at hit ⊢
  split at hit
  · rename_i live
    rw [ite_eq_left live]
    generalize EvmLang.High.nativeOutputs op = kinds at hit ⊢
    cases top : s.stack.head? <;> simp only [top] at hit ⊢ <;>
      split at hit <;> cases hit <;> subst_vars <;> rfl
  · rename_i ended
    rw [ite_eq_right ended]
    cases hit
    rfl

open private Decompiler.High.Flow.Read.nativeRead from Decompiler.High.Flow.Environment
open private Decompiler.High.Flow.Effect.nativeModel from Decompiler.High.Flow.Effects
open private Decompiler.High.Track.fromRule from Decompiler.High.Track.Native
open private Decompiler.High.Flow.Packed.Independent Decompiler.High.Flow.Packed.Independent.mk
  Decompiler.High.Flow.Packed.Independent.frame Decompiler.High.Flow.Packed.Independent.event
  from Decompiler.High.Flow.PackedEffects

private def Model {kind} (rule : Rule kind) : Prop :=
  ∀ {src s}, Ready src s → ∀ xs : List UInt256, xs.length = rule.op.popArity →
    let input := raw s s.pc xs
    let out := runOp rule.op input none
    native rule.name ((inputShape rule.op).values xs) s =
      collect rule.op out (operationEvents rule.op input out ++ observeExit out)

private theorem readModel (a : Read) : Model a.rule := by
  intro src s r xs arity
  have zero : a.rule.op.popArity = 0 := by cases a <;> rfl
  have := List.length_eq_zero_iff.mp (arity.trans zero)
  subst xs
  let input := {s with stack := []}
  have direct : applyOperation a.op input = runOp a.op input none := by
    unfold applyOperation runOp
    rw [show input.fork = .Osaka from r.osaka]
    dsimp only
    by_cases paid : Gas.baseCost .Osaka a.op ≤ input.gasAvailable
    · simp only [dite_eq_left paid]; cases a <;> rfl
    · simp only [dite_eq_right paid]; rfl
  rw [InputShape.values_nil]
  change native a.name [] s = _
  rw [a.nativeRead r]
  dsimp only
  rw [direct]
  rfl

/-- The remaining account queries have a second gas test, determined
    entirely by the account and the state of the access list. -/
private theorem effectFrame (a : Effect) (ok : a ∈ effects) :
    Decompiler.High.Flow.Packed.Independent a.rule := by
  constructor
  · intro s m pc xs enough
    by_cases known : Packed.independent a = true
    · exact Packed.storageMemory a known s m pc xs enough
    have replace (mem : ByteArray) :
        let input := raw s pc xs
        runOp a.op {input with memory := mem} none =
          {runOp a.op input none with memory := mem} := by
      unfold runOp
      dsimp only [raw]
      by_cases paid : Gas.baseCost .Osaka a.op ≤ s.gasAvailable
      · erw [dite_eq_left paid,dite_eq_left paid]
        cases a
        case sload | tload | sstore | tstore | calldataload => exact (known rfl).elim
        case log0 | log1 | log2 | log3 | log4 => simp [effects] at ok
        case gas => rfl
        case blockhash | blobhash => cases xs <;> rfl
        case balance | extcodesize | extcodehash =>
          cases xs with
          | nil => rfl
          | cons x rest =>
            simp only [Effect.op,callOperation,stepF.env,Gas.balanceTotal,Gas.extcodesizeTotal,
              Gas.extcodehashTotal,Gas.accountColdSurcharge]
            split <;> split <;> rfl
      · erw [dite_eq_right paid,dite_eq_right paid]
        rfl
    exact ⟨replace m,congrArg (·.memory) (replace s.memory)⟩
  · intro s t m; cases a <;> rfl

private def Simulates (name : String) : Prop :=
  ∀ ⦃src s args t vals es⦄, Ready src s → native name args s = some (t,vals,es) →
    ∀ m : ByteArray, native name args {s with memory := m} = some ({t with memory := m},vals,es) ∧
      t.callStack = [] ∧ (t.isDone = false → Ready src t ∧ t.memory = s.memory)

private theorem simulate {kind} (rule : Rule kind) (info : WordCall rule.name rule.op)
    (model : Model rule) (frame : Decompiler.High.Flow.Packed.Independent rule) :
    Simulates rule.name := by
  intro src s args t vals es r hit m
  obtain ⟨xs,arity,same⟩ := info.normalize hit
  rw [same] at hit ⊢
  have keep := Decompiler.High.Flow.Packed.Independent.frame frame s m
  have events := Decompiler.High.Flow.Packed.Independent.event frame
  have enough := Nat.le_of_eq arity.symm
  obtain ⟨top,out⟩ := Decompiler.High.Track.fromRule rule xs arity r
    (keep 0 xs enough).2 hit
  refine ⟨?_,top,?_⟩
  · have rd : Ready src {s with memory := m} := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
    rw [model r xs arity] at hit
    rw [model rd xs arity]
    let input := raw s s.pc xs
    let next := runOp rule.op {input with memory := m} none
    change collect rule.op next (operationEvents rule.op {input with memory := m} next ++
      observeExit next) = _
    unfold next input
    rw [(keep s.pc xs enough).1,events]
    exact collectMemory hit m
  · intro live
    rcases out with ended | ⟨ready,mem,_⟩
    · simp [live] at ended
    exact ⟨ready,mem⟩

private theorem effectStep (a : Effect) (ok : a ∈ effects) : Simulates a.name :=
  simulate a.rule (effectCall a ok) (fun r => a.nativeModel r) (effectFrame a ok)

private theorem readStep (a : Read) : Simulates a.name :=
  simulate a.rule (readCall a) (readModel a)
    (Decompiler.High.Flow.Packed.Independent.mk
      (fun s m pc xs _ => Packed.readMemory a (raw s pc xs) m) (by intro s t m; cases a <;> rfl))

private theorem headStep : Simulates "abi.head" := by
  intro src s args t vals es r hit m
  rcases args with _ | ⟨index,_ | ⟨x,xs⟩⟩ <;> try contradiction
  cases h : index.numeric with
  | none => simp [native,h] at hit
  | some i =>
    by_cases bound : 4 + 32 * i.toNat < UInt256.size
    · have eq (st : State) : native "abi.head" [index] st =
          native "evm.calldataload" [.uint (.ofNat (4 + 32 * i.toNat))] st := by
        simp [native,h,guard,bound]
      rw [eq] at hit ⊢
      exact effectStep .calldataload (by simp [effects]) r hit m
    · simp [native,h,guard,bound] at hit
      contradiction

theorem independent_step {src s name args t vals es} (allowed : independent name = true)
    (ready : Ready src s) (hit : native name args s = some (t,vals,es)) (m : ByteArray) :
    native name args {s with memory := m} = some ({t with memory := m},vals,es) ∧ t.callStack = [] ∧
    (t.isDone = false → Ready src t ∧ t.memory = s.memory) := by
  rcases classify allowed with rfl | ⟨a,ok,rfl⟩ | ⟨a,_,rfl⟩
  · exact headStep ready hit m
  · exact effectStep a ok ready hit m
  · exact readStep a ready hit m

end Decompiler.High.Track
