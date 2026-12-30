import Decompiler.High.Flow.Primitive
import Decompiler.Proof.Effects

namespace Decompiler.High.Flow

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Decompiler.IR (World EffectResult)

/-- Explicit numerical operands use the same word, world and window kernels
    already proved for HIR. The reference PC and unused operand stack never
    become inputs to the expression language. -/
inductive Effect where
  | mload | sload | tload | gas | calldataload | hash
  | mstore | mstore8 | mcopy | sstore | tstore | calldatacopy | codecopy | returndatacopy
  | balance | extcodesize | extcodehash | extcodecopy | blockhash | blobhash | log0 | log1 | log2 | log3 | log4
  deriving DecidableEq, Repr

def Effect.op : Effect → Operation
  | .mload => .MLOAD | .sload => .SLOAD | .tload => .TLOAD | .gas => .GAS
  | .calldataload => .CALLDATALOAD | .hash => .KECCAK256
  | .mstore => .MSTORE | .mstore8 => .MSTORE8 | .mcopy => .MCOPY
  | .sstore => .SSTORE | .tstore => .TSTORE | .calldatacopy => .CALLDATACOPY
  | .codecopy => .CODECOPY | .returndatacopy => .RETURNDATACOPY
  | .balance => .BALANCE
  | .extcodesize => .EXTCODESIZE
  | .extcodehash => .EXTCODEHASH
  | .extcodecopy => .EXTCODECOPY
  | .blockhash => .BLOCKHASH
  | .blobhash => .BLOBHASH
  | .log0 => .Log ⟨0⟩
  | .log1 => .Log ⟨1⟩
  | .log2 => .Log ⟨2⟩
  | .log3 => .Log ⟨3⟩
  | .log4 => .Log ⟨4⟩

def Effect.name : Effect → String
  | .mload => "evm.mload" | .sload => "evm.sload" | .tload => "evm.tload" | .gas => "evm.gas"
  | .calldataload => "evm.calldataload" | .hash => "evm.keccak256.memory"
  | .mstore => "evm.mstore" | .mstore8 => "evm.mstore8" | .mcopy => "evm.mcopy"
  | .sstore => "evm.sstore" | .tstore => "evm.tstore" | .calldatacopy => "evm.calldatacopy"
  | .codecopy => "evm.codecopy" | .returndatacopy => "evm.returndatacopy"
  | .balance => "evm.balance"
  | .extcodesize => "evm.extcodesize"
  | .extcodehash => "evm.extcodehash"
  | .extcodecopy => "evm.extcodecopy"
  | .blockhash => "evm.blockhash"
  | .blobhash => "evm.blobhash"
  | .log0 => "evm.log0.memory"
  | .log1 => "evm.log1.memory"
  | .log2 => "evm.log2.memory"
  | .log3 => "evm.log3.memory"
  | .log4 => "evm.log4.memory"

def Effect.shape : Effect → Result
  | .mload | .sload | .tload | .gas | .calldataload | .hash => .word
  | .balance | .extcodesize | .extcodehash | .blockhash | .blobhash => .word
  | _ => .unit

def Effect.ofOp : Operation → Option Effect
  | .MLOAD => some .mload | .SLOAD => some .sload | .TLOAD => some .tload | .GAS => some .gas
  | .CALLDATALOAD => some .calldataload | .KECCAK256 => some .hash
  | .MSTORE => some .mstore | .MSTORE8 => some .mstore8 | .MCOPY => some .mcopy
  | .SSTORE => some .sstore | .TSTORE => some .tstore | .CALLDATACOPY => some .calldatacopy
  | .CODECOPY => some .codecopy | .RETURNDATACOPY => some .returndatacopy
  | .BALANCE => some .balance
  | .EXTCODESIZE => some .extcodesize
  | .EXTCODEHASH => some .extcodehash
  | .EXTCODECOPY => some .extcodecopy
  | .BLOCKHASH => some .blockhash
  | .BLOBHASH => some .blobhash
  | .Log l =>
    match l.topics.val with
    | 0 => some .log0 | 1 => some .log1 | 2 => some .log2 | 3 => some .log3 | 4 => some .log4 | _ => none
  | _ => none

private def coreAt (a : Effect) (pc : UInt256) (w paid : IR.World) (xs : List UInt256) : EffectResult :=
  match a.op with
  | .StackMemFlow op => IR.memoryStorage op pc w paid xs
  | .Env op => IR.environment op w paid xs
  | .Keccak _ => IR.keccak paid xs
  | .Block op => IR.contextWord op paid xs
  | .Log l => IR.emitLog l.topics.val paid xs
  | _ => .error .InvalidInstruction

private abbrev core (a : Effect) := coreAt a 0

private theorem independentPC (a : Effect) (pc : UInt256) (w paid : IR.World) (xs : List UInt256) :
    coreAt a pc w paid xs = core a w paid xs := by
  cases a <;> rcases xs with _|⟨x,_|⟨y,_|⟨z,rest⟩⟩⟩ <;> rfl

private def kernel (a : Effect) (s : State) (xs : List UInt256) : EffectResult :=
  let fee := Gas.baseCost .Osaka a.op
  if p : fee ≤ s.gasAvailable then core a s.toSharedState (s.consumeGas _ p).toSharedState xs
  else .error .OutOfGas

private theorem coreFrame (a : Effect) (s : State) (pc : UInt256) (xs rest : List UInt256)
    (arity : xs.length = a.op.popArity) (fee : Nat) (p : fee ≤ s.gasAvailable) :
    let t := raw s pc (xs++rest)
    callOperation a.op t (t.consumeGas _ p) none =
      Proof.effectFrame t a.op.popArity (core a s.toSharedState (s.consumeGas _ p).toSharedState xs) := by
  let t := raw s pc (xs++rest)
  have slice : t.stack.take a.op.popArity = xs := by
    change (xs++rest).take a.op.popArity = xs; rw [← arity,List.take_left]
  have same : callOperation a.op t (t.consumeGas _ p) none =
      Proof.effectFrame t a.op.popArity (coreAt a t.pc t.toSharedState (t.consumeGas _ p).toSharedState (t.stack.take a.op.popArity)) := by
    cases a with
    | mload => exact (Proof.memory_eq t .MLOAD fee p (by decide) (by decide)).symm
    | sload => exact (Proof.memory_eq t .SLOAD fee p (by decide) (by decide)).symm
    | tload => exact (Proof.memory_eq t .TLOAD fee p (by decide) (by decide)).symm
    | gas => exact (Proof.memory_eq t .GAS fee p (by decide) (by decide)).symm
    | calldataload => exact (Proof.env_eq t .CALLDATALOAD fee p).symm
    | hash => exact (Proof.keccak_eq t fee p).symm
    | mstore => exact (Proof.memory_eq t .MSTORE fee p (by decide) (by decide)).symm
    | mstore8 => exact (Proof.memory_eq t .MSTORE8 fee p (by decide) (by decide)).symm
    | mcopy => exact (Proof.memory_eq t .MCOPY fee p (by decide) (by decide)).symm
    | sstore => exact (Proof.memory_eq t .SSTORE fee p (by decide) (by decide)).symm
    | tstore => exact (Proof.memory_eq t .TSTORE fee p (by decide) (by decide)).symm
    | calldatacopy => exact (Proof.env_eq t .CALLDATACOPY fee p).symm
    | codecopy => exact (Proof.env_eq t .CODECOPY fee p).symm
    | returndatacopy => exact (Proof.env_eq t .RETURNDATACOPY fee p).symm
    | balance => exact (Proof.env_eq t .BALANCE fee p).symm
    | extcodesize => exact (Proof.env_eq t .EXTCODESIZE fee p).symm
    | extcodehash => exact (Proof.env_eq t .EXTCODEHASH fee p).symm
    | extcodecopy => exact (Proof.env_eq t .EXTCODECOPY fee p).symm
    | blockhash => exact (Proof.context_eq t .BLOCKHASH fee p).symm
    | blobhash => exact (Proof.context_eq t .BLOBHASH fee p).symm
    | log0 => exact (Proof.log_eq t ⟨0⟩ fee p).symm
    | log1 => exact (Proof.log_eq t ⟨1⟩ fee p).symm
    | log2 => exact (Proof.log_eq t ⟨2⟩ fee p).symm
    | log3 => exact (Proof.log_eq t ⟨3⟩ fee p).symm
    | log4 => exact (Proof.log_eq t ⟨4⟩ fee p).symm
  rw [slice,independentPC] at same
  exact same

private theorem Effect.model (a : Effect) (s : State) (pc : UInt256) (xs rest : List UInt256)
    (arity : xs.length = a.op.popArity) :
    let t := raw s pc (xs++rest)
    runOp a.op t none = DecompilerBase.Formal.finish t (Proof.effectFrame t a.op.popArity (kernel a s xs)) := by
  let t := raw s pc (xs++rest)
  let fee := Gas.baseCost .Osaka a.op
  by_cases p : fee ≤ s.gasAvailable
  · unfold runOp kernel
    simp only [dif_pos (show Gas.baseCost .Osaka a.op ≤ (raw s pc (xs++rest)).gasAvailable from p),
      dif_pos (show Gas.baseCost .Osaka a.op ≤ s.gasAvailable from p)]
    exact congrArg (DecompilerBase.Formal.finish t) (coreFrame a s pc xs rest arity fee p)
  · simp only [runOp,kernel,dif_neg (show ¬ Gas.baseCost .Osaka a.op ≤ (raw s pc (xs++rest)).gasAvailable from p),
      dif_neg (show ¬ Gas.baseCost .Osaka a.op ≤ s.gasAvailable from p)]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem Effect.stage (a : Effect) {src s} (r : Ready src s) (xs : List UInt256)
    (arity : xs.length = a.op.popArity) :
    native a.name (xs.map Scalar.uint) s =
      let input := {s with stack := xs}
      let t := applyOperation a.op input
      collect a.op t (operationEvents a.op input t ++ observeExit t) := by
  have live := r.running; have top := r.top
  cases s; simp only at live top; subst_vars
  have one (l : List UInt256) (len : l.length = 1) : ∃ x, l = [x] := by
    rcases l with _|⟨x,_|⟨y,z⟩⟩ <;> simp_all
  have two (l : List UInt256) (len : l.length = 2) : ∃ x y, l = [x,y] := by
    rcases l with _|⟨x,_|⟨y,z⟩⟩ <;> simp_all
  have three (l : List UInt256) (len : l.length = 3) : ∃ x y z, l = [x,y,z] := by
    rcases l with _|⟨x,_|⟨y,_|⟨z,u⟩⟩⟩ <;> simp_all
  have four (l : List UInt256) (len : l.length = 4) : ∃ a b c d, l = [a,b,c,d] := by
    rcases l with _|⟨a,rest⟩ <;> simp at len
    obtain ⟨_,_,_,rfl⟩ := three rest len; exact ⟨_,_,_,_,rfl⟩
  have five (l : List UInt256) (len : l.length = 5) : ∃ a b c d e, l = [a,b,c,d,e] := by
    rcases l with _|⟨a,rest⟩ <;> simp at len
    obtain ⟨_,_,_,_,rfl⟩ := four rest len; exact ⟨_,_,_,_,_,rfl⟩
  have six (l : List UInt256) (len : l.length = 6) : ∃ a b c d e f, l = [a,b,c,d,e,f] := by
    rcases l with _|⟨a,rest⟩ <;> simp at len
    obtain ⟨_,_,_,_,_,rfl⟩ := five rest len; exact ⟨_,_,_,_,_,_,rfl⟩
  cases a <;> first
    | (have h : xs = [] := List.length_eq_zero_iff.mp arity; subst xs; rfl)
    | (obtain ⟨_,rfl⟩ := one xs arity; rfl)
    | (obtain ⟨_,_,rfl⟩ := two xs arity; rfl)
    | (obtain ⟨_,_,_,rfl⟩ := three xs arity; rfl)
    | (obtain ⟨_,_,_,_,rfl⟩ := four xs arity; rfl)
    | (obtain ⟨_,_,_,_,_,rfl⟩ := five xs arity; rfl)
    | (obtain ⟨_,_,_,_,_,_,rfl⟩ := six xs arity; rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem Effect.staged (a : Effect) {src s} (r : Ready src s) (xs : List UInt256)
    (arity : xs.length = a.op.popArity) :
    native a.name (xs.map Scalar.uint) s =
      let t := raw s s.pc xs
      let y := DecompilerBase.Formal.finish t (Proof.effectFrame t a.op.popArity (kernel a s xs))
      collect a.op y (operationEvents a.op t y ++ observeExit y) := by
  rw [a.stage r xs arity]
  let t := raw s s.pc xs
  have direct : applyOperation a.op t = runOp a.op t none := by
    unfold applyOperation runOp
    rw [show t.fork = .Osaka from r.osaka]
    dsimp only
    by_cases paid : Gas.baseCost .Osaka a.op ≤ t.gasAvailable
    · simp only [dif_pos paid]; cases a <;> rfl
    · simp only [dif_neg paid]; rfl
  have frame := a.model s s.pc xs [] arity
  rw [List.append_nil] at frame
  change collect a.op (applyOperation a.op t)
    (operationEvents a.op t (applyOperation a.op t) ++ observeExit (applyOperation a.op t)) = _
  rw [direct]
  have applyFrame : runOp a.op t none = _ := frame
  rw [applyFrame]

private def Result.isWord : Result → Bool | .word => true | .unit => false

private theorem chargeBind {α : Type} (w : IR.World) (c : Nat)
    (f : IR.World → Except ExecutionException α) :
    (w.charge c >>= f) = if c ≤ w.gasAvailable then f {w with gasAvailable := w.gasAvailable-c}
      else .error .OutOfGas := by
  unfold IR.World.charge; split <;> rfl

private theorem expandBind {α : Type} (w : IR.World) (k : Nat)
    (f : IR.World → Except ExecutionException α) :
    let fee := MachineState.memCost k - MachineState.memCost w.activeWords.toNat
    (w.expandTo k >>= f) = if fee ≤ w.gasAvailable then
      f {w with gasAvailable := w.gasAvailable-fee, activeWords := UInt256.ofNat k} else .error .OutOfGas := by
  dsimp only
  unfold IR.World.expandTo IR.World.charge
  split <;> rfl

private theorem storeResult (paid : IR.World) (key value : UInt256) {w : IR.World} {out : Option UInt256}
    (h : IR.storageWrite paid key value = .ok (w,out)) :
    w.executionEnv = paid.executionEnv ∧ out = none := by
  simp only [IR.storageWrite,chargeBind] at h
  try dsimp only at h
  split at h <;> cases h
  exact ⟨rfl,rfl⟩

private theorem copied (paid : IR.World) (fromOffset toOffset len : UInt256) (data : ByteArray)
    {w : IR.World} {out : Option UInt256} (h : IR.readBuffer paid fromOffset toOffset len data = .ok (w,out)) :
    w.executionEnv = paid.executionEnv ∧ out = none := by
  simp only [IR.readBuffer,IR.World.touch,expandBind,chargeBind] at h
  try dsimp only at h
  split at h <;> try contradiction
  split at h <;> cases h
  exact ⟨rfl,rfl⟩

set_option linter.unusedSimpArgs false in
private theorem coreShape (a : Effect) (s : State) (fee : Nat) (p : fee ≤ s.gasAvailable)
    (xs : List UInt256) {w : IR.World} {v : Option UInt256}
    (h : core a s.toSharedState (s.consumeGas fee p).toSharedState xs = .ok (w,v)) :
    w.executionEnv = s.executionEnv ∧ v.isSome = a.shape.isWord := by
  cases a
  case sstore =>
    let paid := (s.consumeGas fee p).toSharedState
    change (if ¬s.executionEnv.permitStateMutation then .error .StaticModeViolation else
      if Gas.sstoreSentry s.executionEnv.fork paid.gasAvailable then .error .OutOfGas else
      match xs with | k::value::_ => IR.storageWrite paid k value | _ => .error .StackUnderflow) = _ at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨env,rfl⟩ := storeResult _ _ _ h
    exact ⟨env,rfl⟩
  case returndatacopy =>
    rcases xs with _|⟨off,_|⟨fromOffset,_|⟨n,tail⟩⟩⟩ <;> try contradiction
    change (if fromOffset.toNat+n.toNat > s.returnData.size then .error .InvalidMemoryAccess else
      IR.readBuffer (s.consumeGas fee p).toSharedState fromOffset off n s.returnData) = _ at h
    split at h <;> try contradiction
    obtain ⟨env,rfl⟩ := copied _ _ _ _ _ h
    exact ⟨env,rfl⟩
  all_goals
    rcases xs with _|⟨x,_|⟨y,_|⟨z,_|⟨t,tail⟩⟩⟩⟩ <;>
      simp only [core,coreAt,Effect.op,IR.memoryStorage,IR.environment,IR.keccak,IR.contextWord,IR.emitLog,IR.readBuffer,
        IR.World.touch,IR.World.touchTwo,expandBind,chargeBind,Effect.shape,Result.isWord] at h ⊢
  all_goals
    repeat first
      | contradiction
      | (solve | cases h <;> exact ⟨rfl,rfl⟩)
      | split at h
      | simp (config := {failIfUnchanged := true}) only [Bind.bind,Except.bind,Pure.pure,Except.pure,ite_true,ite_false] at h
  all_goals try (solve | cases h <;> exact ⟨rfl,rfl⟩)

private theorem kernelShape {a s xs w v} (h : kernel a s xs = .ok (w,v)) :
    w.executionEnv = s.executionEnv ∧ v.isSome = a.shape.isWord := by
  unfold kernel at h
  dsimp only at h
  split at h
  · exact coreShape _ _ _ _ _ h
  · contradiction

private def Result.option : (r : Result) → r.Value → Option UInt256
  | .word,v => some v | .unit,_ => none

private theorem Result.witness {r : Result} {o : Option UInt256} (good : o.isSome = r.isWord) :
    ∃ v : r.Value, o = r.option v := by
  cases r <;> cases o <;> first | contradiction | exact ⟨(),rfl⟩ | exact ⟨_,rfl⟩

private def failed (s : State) (e : ExecutionException) : State := {s with halt := .Exception e}
private def install (s : State) (w : IR.World) (pc : UInt256) (xs : List UInt256) : State :=
  {s with toSharedState := w,pc,stack := xs}

private theorem Effect.bad {a : Effect} {s xs e} (pc : UInt256) (rest : List UInt256)
    (arity : xs.length = a.op.popArity) (h : kernel a s xs = .error e) :
    let input := raw s pc (xs++rest)
    runOp a.op input none = failed input e := by
  apply (a.model s pc xs rest arity).trans
  rw [h]; rfl

private theorem Effect.good {a : Effect} {s xs w} (pc : UInt256) (rest : List UInt256)
    (arity : xs.length = a.op.popArity) (v : a.shape.Value) (h : kernel a s xs = .ok (w,a.shape.option v)) :
    runOp a.op (raw s pc (xs++rest)) none = install s w (pc+1) (a.shape.stack v rest) := by
  apply (a.model s pc xs rest arity).trans
  rw [h]
  have drop : (xs++rest).drop a.op.popArity = rest := by rw [← arity,List.drop_left]
  dsimp only [Proof.effectFrame,raw,Bind.bind,Except.bind,Pure.pure,Except.pure,DecompilerBase.Formal.finish]
  rw [drop]
  cases a <;> rfl

private theorem Effect.faultHistory (a : Effect) (s : State) (pc : UInt256) (xs rest : List UInt256)
    (arity : xs.length = a.op.popArity) (e : ExecutionException) :
    let x := raw s pc (xs++rest); let y := raw s s.pc xs
    operationEvents a.op x (failed x e) = operationEvents a.op y (failed y e) := by
  cases a <;> rcases xs with _|⟨p,_|⟨n,j⟩⟩ <;> first | rfl | (change 1 = 2 at arity; contradiction) | contradiction

private theorem Effect.history (a : Effect) (s : State) (pc : UInt256) (xs rest : List UInt256)
    (arity : xs.length = a.op.popArity) (w : IR.World) (v : a.shape.Value) :
    operationEvents a.op (raw s pc (xs++rest)) (install s w (pc+1) (a.shape.stack v rest)) =
    operationEvents a.op (raw s s.pc xs) (install s w (s.pc+1) (a.shape.stack v [])) := by
  cases a <;> rcases xs with _|⟨p,_|⟨n,j⟩⟩ <;> first | rfl | (change 1 = 2 at arity; contradiction) | contradiction

private theorem Effect.collects (a : Effect) {src s} (r : Ready src s)
    (w : IR.World) (v : a.shape.Value) (es : List Event) :
    collect a.op (install s w (s.pc+1) (a.shape.stack v [])) es =
      some (install s w (s.pc+1) [],a.shape.values v,es) := by
  have top := r.top; have live := r.running
  cases s; simp only at top live; subst_vars; cases a <;> rfl

private theorem Effect.nativeModel (a : Effect) {src s} (r : Ready src s) (xs : List UInt256)
    (arity : xs.length = a.op.popArity) :
    let t := raw s s.pc xs; let y := runOp a.op t none
    native a.name (xs.map Scalar.uint) s = collect a.op y (operationEvents a.op t y ++ observeExit y) := by
  have eq := a.model s s.pc xs [] arity
  rw [List.append_nil] at eq
  dsimp only; rw [eq]; exact a.staged r xs arity

def Effect.rule (a : Effect) : Rule a.shape where
  name := a.name
  op := a.op
  enters := by intro d s env ks rev; cases a <;> rfl
  mirror := by
    intro src s pc xs rest r arity
    dsimp only
    let x := raw s pc (xs++rest)
    let y := raw s s.pc xs
    have high := a.nativeModel r xs arity
    dsimp only at high
    cases h : kernel a s xs with
    | error e =>
      have l := a.bad pc rest arity h
      have k := a.bad s.pc [] arity h
      rw [List.append_nil] at k; rw [k] at high
      let ev := operationEvents a.op y (failed y e) ++ observeExit (failed y e)
      have got : collect a.op (failed y e) ev = some (failed y e,[],ev) := by
        have no : (failed y e).isRunning = false := rfl
        simp [collect,no]
      have done (t : State) (empty : t.callStack = []) : (failed t e).isDone = true := by
        simp [failed,State.isDone,State.isHalted,State.isRunning,empty]
      refine ⟨failed y e,[],ev,high.trans got,r.top,?_,.inl ⟨?_,done y r.top⟩⟩
      · rw [l,a.faultHistory s pc xs rest arity e]; rfl
      · rw [l]; exact done x r.top
    | ok result =>
      obtain ⟨w,o⟩ := result
      obtain ⟨env,shape⟩ := kernelShape h
      obtain ⟨v,rfl⟩ := Result.witness shape
      have l := a.good pc rest arity v h
      have k := a.good s.pc [] arity v h
      rw [List.append_nil] at k; rw [k] at high
      let output := install s w (s.pc+1) []
      have readyOut : Ready src output := ⟨r.running,r.top,(congrArg ExecutionEnv.code env).trans r.code,by
        change w.executionEnv.fork = .Osaka; rw [env,r.osaka],by
        change Precompile.isPrecompileWithConfig w.executionEnv.precompileConfig w.executionEnv.fork
          w.executionEnv.codeAddr = false; rw [env]; exact r.inactive⟩
      let visible := install s w (s.pc+1) (a.shape.stack v [])
      let ev := operationEvents a.op y visible ++ observeExit visible
      refine ⟨output,a.shape.values v,ev,high.trans (a.collects r w v ev),r.top,?_,
        .inr ⟨v,rfl,l,readyOut⟩⟩
      rw [l,a.history s pc xs rest arity w v]; rfl

end Decompiler.High.Flow
