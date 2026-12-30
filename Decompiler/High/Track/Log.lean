import Decompiler.High.Track.Native

/-!
LOG borrows a view of the buffer. Its payload is the only memory read,
and expansion changes the paid word count while preserving the bytes.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open EvmLang.Pure (Kind ScalarKind)

def logging : String → Bool
  | "evm.emit0" | "evm.emit1" | "evm.emit2" | "evm.emit3" | "evm.emit4" => true
  | _ => false

open private EvmLang.High.invoke EvmLang.High.operation EvmLang.High.nativeInputs
  EvmLang.High.stage from EvmLang.Native

private theorem dispatch {name} (ok : logging name = true) :
    EntersPrimitive name ∧ ∃ op : Operation.LogOp,
      EvmLang.High.operation name = some (.Log op) ∧
      EvmLang.High.nativeInputs name (.Log op) = .view :: List.replicate op.topics.val .number ∧
      ∀ args s, native name args s = EvmLang.High.invoke name args s := by
  unfold logging at ok
  split at ok
  · exact ⟨(Effect.rule .log0).enters,⟨0⟩,rfl,rfl,fun _ _ => rfl⟩
  · exact ⟨(Effect.rule .log1).enters,⟨1⟩,rfl,rfl,fun _ _ => rfl⟩
  · exact ⟨(Effect.rule .log2).enters,⟨2⟩,rfl,rfl,fun _ _ => rfl⟩
  · exact ⟨(Effect.rule .log3).enters,⟨3⟩,rfl,rfl,fun _ _ => rfl⟩
  · exact ⟨(Effect.rule .log4).enters,⟨4⟩,rfl,rfl,fun _ _ => rfl⟩
  · contradiction

theorem logging_enters {name} (ok : logging name = true) : Flow.EntersPrimitive name :=
  (dispatch ok).1

private abbrev Inputs := Array UInt256 × Option ByteArray

/-- Both signed and unsigned numeric topics contribute their original
    word, in order, without installing a scratch buffer. -/
private theorem stageTopics {k : Nat} {vs : List Scalar}
    (ok : (List.replicate k Kind.number == vs.map ScalarKind) = true)
    (a : Array UInt256) (f : Scalar → Inputs → Option (ForInStep Inputs))
    (push : ∀ (v : Scalar) w (b : Array UInt256), v.numeric = some w →
      f v (b,none) = some (.yield (b.push w,none))) :
    forIn vs (a,none) f = some ((a.toList ++ vs.filterMap Scalar.numeric).toArray,none) := by
  induction k generalizing vs a with
  | zero =>
    cases vs with
    | nil => simp
    | cons => contradiction
  | succ k ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp [List.replicate_succ] at ok
      have word : ∃ w, v.numeric = some w := by
        have h := ok.1
        cases v <;> first | contradiction | exact ⟨_,rfl⟩
      obtain ⟨w,h⟩ := word
      rw [List.forIn_cons,push _ _ _ h]
      simpa [List.filterMap_cons,h] using ih ok.2 (a.push w)

private theorem stageView (op : Operation.LogOp) (p n : UInt256) {vs : List Scalar}
    (ok : (List.replicate op.topics.val Kind.number == vs.map ScalarKind) = true) (s : State) :
    EvmLang.High.stage s (.view p n :: vs) (.Log op) =
      some ({s with stack := p :: n :: vs.filterMap Scalar.numeric},false) := by
  unfold EvmLang.High.stage
  simp only [List.forIn_cons,bind,Option.bind,pure]
  rw [stageTopics ok]
  · simp
  · intro v w b h
    cases v <;> cases h <;> rfl

private def emit (op : Operation.LogOp) (input : State) : Option NativeResult :=
  let t := applyOperation (.Log op) input
  collect (.Log op) t (operationEvents (.Log op) input t ++ observeExit t)

private theorem staged {name args s out} (allowed : logging name = true)
    (hit : native name args s = some out) :
    ∃ (op : Operation.LogOp) (p n : UInt256) (topics : List UInt256),
      args.head? = some (.view p n) ∧
      ∀ {src u}, Ready src u →
        native name args u = emit op {u with stack := p :: n :: topics} := by
  obtain ⟨_,op,found,kinds,start⟩ := dispatch allowed
  rw [start] at hit
  unfold EvmLang.High.invoke at hit
  simp only [bind,Option.bind_eq_some_iff] at hit
  obtain ⟨actual,h,_,tested,-⟩ := hit
  rw [found] at h
  cases h
  cases args with
  | nil => simp [guard,kinds] at tested
  | cons v vs =>
    simp [guard,kinds] at tested
    have first := tested.2.2.1
    have rest := tested.2.2.2
    cases v <;> try contradiction
    rename_i p n
    refine ⟨op,p,n,vs.filterMap Scalar.numeric,rfl,?_⟩
    intro src u ready
    rw [start]
    unfold EvmLang.High.invoke
    simp [found,kinds,guard,ready.top,State.isRunning,ready.running,ScalarKind,rest,
      stageView op p n rest]
    rfl

set_option maxRecDepth 2048 in
private theorem logFrame (op : Operation.LogOp) (s : State) (p n : UInt256)
    (topics : List UInt256) (m : ByteArray)
    (equal : MachineState.readPadded s.memory p.toNat n.toNat =
      MachineState.readPadded m p.toNat n.toNat) :
    let input := {s with stack := p :: n :: topics}
    let t := applyOperation (.Log op) input
    applyOperation (.Log op) {input with memory := m} = {t with memory := m} ∧
      t.callStack = s.callStack ∧ t.executionEnv = s.executionEnv ∧ t.memory = s.memory := by
  simp only [applyOperation,State.fork,stepF.log,chargeMem,equal]
  split
  · rename_i base
    by_cases denied : ¬ s.executionEnv.permitStateMutation = true
    · simp only [ite_eq_left denied]
      exact ⟨rfl,rfl,rfl,rfl⟩
    simp only [ite_eq_right denied]
    -- Both buffers have the same gas and active words at each charge.
    let paid := s.consumeGas (Gas.baseCost s.fork (.Log op)) base
    by_cases expand : paid.canExpandMemory p.toNat n.toNat
    · erw [dite_eq_left expand,dite_eq_left expand]
      dsimp only
      let expanded := paid.consumeMemExp p.toNat n.toNat expand
      by_cases data : Gas.logDataCost n ≤ expanded.gasAvailable
      · erw [dite_eq_left data,dite_eq_left data]
        rcases stepF.popN topics op.topics.val with _|⟨ts,rest⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩
      · erw [dite_eq_right data,dite_eq_right data]
        exact ⟨rfl,rfl,rfl,rfl⟩
    · erw [dite_eq_right expand,dite_eq_right expand]
      exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩

private theorem collectLog (op : Operation.LogOp) (t : State) (es : List Event)
    (top : t.callStack = []) :
    collect (.Log op) t es =
      if t.isRunning then some ({t with stack := []},[.unit],es) else some (t,[],es) := by
  cases active : t.isRunning <;> simp [collect,top,active] <;> rfl

private theorem readyLog {src s t} (ready : Ready src s) (top : t.callStack = [])
    (env : t.executionEnv = s.executionEnv) (active : t.isRunning = true) : Ready src t := by
  refine ⟨?_,top,?_,?_,?_⟩
  · cases h : t.halt <;> first | rfl | simp [State.isRunning,h] at active
  · rw [env]; exact ready.code
  · rw [env]; exact ready.osaka
  · change Precompile.isPrecompileWithConfig t.executionEnv.precompileConfig t.executionEnv.fork
      t.executionEnv.codeAddr = false
    rw [env]; exact ready.inactive

/-- Substitution may change any bytes outside the observed payload. The native
    result, including gas, expansion, logs and any exit event, agrees up to
    the supplied buffer. Only a live successor can pass facts onward. -/
theorem logging_step {src s name args t vals es} (allowed : logging name = true)
    (ready : Flow.Ready src s) (hit : native name args s = some (t,vals,es)) (m : ByteArray)
    (equal : ∀ p n, args.head? = some (.view p n) →
      MachineState.readPadded s.memory p.toNat n.toNat = MachineState.readPadded m p.toNat n.toNat) :
    native name args {s with memory := m} = some ({t with memory := m},vals,es) ∧
      t.callStack = [] ∧ (t.isDone = false → Flow.Ready src t ∧ t.memory = s.memory) := by
  obtain ⟨op,p,n,topics,head,run⟩ := staged allowed hit
  have other : Ready src {s with memory := m} :=
    ⟨ready.running,ready.top,ready.code,ready.osaka,ready.inactive⟩
  rw [run ready] at hit
  rw [run other]
  let input := {s with stack := p :: n :: topics}
  let y := applyOperation (.Log op) input
  obtain ⟨commute,top,env,mem⟩ := logFrame op s p n topics m (equal p n head)
  have empty : y.callStack = [] := top.trans ready.top
  change emit op input = _ at hit
  change emit op {input with memory := m} = _ ∧ _
  dsimp only [emit] at hit ⊢
  have status : ({y with memory := m} : State).isRunning = y.isRunning := rfl
  rw [commute,collectLog _ _ _ (show {y with memory := m}.callStack = [] from empty),status]
  rw [collectLog _ _ _ empty] at hit
  cases running : y.isRunning with
  | false =>
    simp only [running,Bool.false_eq_true,ite_false,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨state,values,events⟩ := hit
    subst t vals es
    refine ⟨rfl,empty,?_⟩
    intro live
    simp [State.isDone,State.isHalted,empty,running] at live
  | true =>
    rw [running] at hit
    cases hit
    exact ⟨rfl,empty,fun _ => ⟨(readyLog ready empty env running).raw y.pc [],mem⟩⟩

/-- With the same buffer, retain every exact fact about memory and locals
    across a returning log. The primitive still executes on both sides. -/
theorem logging_prefix {P : Pre} {limit name args} (ok : logging name = true)
    (pureArgs : Simplify.admissibleList true limit args = true) :
    Prefix P (.apply name [] args) (.apply name [] args) (fun m x _ => P m x) := by
  intro src d s x a b ready pre after
  apply applied ready pureArgs
  intro vs _
  have enters := logging_enters ok
  cases hit : native name vs s with
  | none =>
    refine Run.stuck ready.live ready.live ?_
    apply liveStep ready
    rw [enters,List.reverse_reverse,hit]; rfl
  | some result =>
    obtain ⟨t,vals,es⟩ := result
    obtain ⟨_,top,next⟩ := logging_step ok ready hit s.memory (fun _ _ _ => rfl)
    apply Run.step (nativeStep ready enters hit top) (nativeStep ready enters hit top)
    cases active : t.isDone with
    | true => exact Run.endAt active active
    | false =>
      obtain ⟨later,mem⟩ := next active
      exact after later (mem.symm ▸ pre)

end Decompiler.High.Track
