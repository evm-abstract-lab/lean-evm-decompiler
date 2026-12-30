import Decompiler.High.Flow.Primitive
import Decompiler.Proof.Execution

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Decompiler.Proof

/-- The active child and its nested frames cannot inspect frames below them.
    Retaining the original parent's saved stack is necessary on return. -/
def appendFrames (s : State) (frames : List Frame) : State := {s with callStack := s.callStack++frames}

private theorem scalar_append (f : IR.Scalar) (s t : State) (suffix : List Frame) :
    scalarFrame f (appendFrames s suffix) (appendFrames t suffix) =
      (scalarFrame f s t).map (appendFrames · suffix) := by
  unfold scalarFrame
  change (do let (v,g) ← f.eval (s.stack.take f.arity) s.fork t.gasAvailable; return _) = _
  cases result : f.eval (s.stack.take f.arity) s.fork t.gasAvailable with
  | error => rfl
  | ok pair => obtain ⟨v,g⟩ := pair; rfl

private theorem effect_append (s : State) (n : Nat) (result : IR.EffectResult) (suffix : List Frame) :
    effectFrame (appendFrames s suffix) n result = (effectFrame s n result).map (appendFrames · suffix) := by
  cases result with
  | error => rfl
  | ok pair => obtain ⟨w,v⟩ := pair; cases v <;> rfl

private theorem launch_append (r : IR.CallRequest) (s : State) (xs : List UInt256) (fs : List Frame) :
    r.launch (appendFrames s fs) xs = appendFrames (r.launch s xs) fs := by
  cases r <;> rfl

private theorem system_append (s : State) (n : Nat) (result : Except ExecutionException IR.SystemResult)
    (suffix : List Frame) :
    systemFrame (appendFrames s suffix) n result = (systemFrame s n result).map (appendFrames · suffix) := by
  cases result with
  | error => rfl
  | ok change =>
    cases change with
    | bind | halt => rfl
    | invoke w child => exact congrArg Except.ok (launch_append child {s with toSharedState := w} _ suffix)

private theorem duplicate_append (t : State) (a n : Nat) (fs : List Frame) :
    duplicate (appendFrames t fs) a n = (duplicate t a n).map (appendFrames · fs) := by
  simp only [duplicate,show (appendFrames t fs).stack = t.stack from rfl]
  cases t.stack[a]? <;> rfl

private theorem exchange_append (t : State) (a b n : Nat) (fs : List Frame) :
    exchange (appendFrames t fs) a b n = (exchange t a b n).map (appendFrames · fs) := by
  simp only [exchange,show (appendFrames t fs).stack = t.stack from rfl]
  cases t.stack.exchange a b <;> rfl

private theorem paid_append (s t : State) (op : Operation) (imm : DecompilerBase.Formal.Imm) (fs : List Frame) :
    paidOperation (appendFrames s fs) (appendFrames t fs) op imm =
      (paidOperation s t op imm).map (appendFrames · fs) := by
  cases op with
  | StopArith x =>
    simp only [paidOperation]
    cases IR.Scalar.arith x with
    | none => rfl
    | some f => exact scalar_append f s t fs
  | CompBit => apply scalar_append
  | Keccak | Env | Block | Log => apply effect_append
  | System => apply system_append
  | StackMemFlow op => cases op <;> first | apply effect_append | rfl
  | Push p =>
    simp only [paidOperation]
    cases p.width.val <;> cases imm <;> rfl
  | Dup | DupN => apply duplicate_append
  | Swap | SwapN | Exchange => apply exchange_append

private theorem op_append (s : State) (op : Operation) (imm : DecompilerBase.Formal.Imm) (fs : List Frame) :
    operation (appendFrames s fs) op imm = (operation s op imm).map (appendFrames · fs) := by
  unfold operation
  have length : (appendFrames s fs).stack.length = s.stack.length := rfl
  have gas : (appendFrames s fs).gasAvailable = s.gasAvailable := rfl
  have fork : (appendFrames s fs).fork = s.fork := rfl
  simp only [length,gas,fork]
  by_cases cap : s.stack.length + op.pushArity > 1024+op.popArity
  · simp only [ite_eq_left cap]; rfl
  · simp only [ite_eq_right cap]
    by_cases p : Gas.baseCost s.fork op ≤ s.gasAvailable
    · simp only [dite_eq_left p]; exact paid_append s (s.consumeGas _ p) op imm fs
    · simp only [dite_eq_right p]; rfl

private theorem finish_append (s : State) (q : Except ExecutionException State) (fs : List Frame) :
    Proof.finish (appendFrames s fs) (q.map (appendFrames · fs)) = appendFrames (Proof.finish s q) fs := by
  cases q <;> rfl

private theorem branch_append (c : IR.Code) (b : IR.Branch) (s : State) (fs : List Frame) :
    branchFrame c b (appendFrames s fs) = appendFrames (branchFrame c b s) fs := by
  unfold branchFrame
  simp only [show (appendFrames s fs).stack = s.stack from rfl,show (appendFrames s fs).gasAvailable = s.gasAvailable from rfl]
  split <;> rfl

private theorem execute_append (c : IR.Code) (s : State) (fs : List Frame) :
    modelExecute c (appendFrames s fs) = appendFrames (modelExecute c s) fs := by
  unfold modelExecute
  simp only [show (appendFrames s fs).pc = s.pc from rfl,show (appendFrames s fs).fork = s.fork from rfl]
  split <;> first | apply branch_append | rfl | (rw [op_append]; apply finish_append)

private theorem resume_append (s : State) (f : Frame) (rest extra : List Frame) :
    (appendFrames s extra).resumeByHalt f (rest++extra) = appendFrames (s.resumeByHalt f rest) extra := by
  cases halt : s.halt <;> cases kind : f.createAddr <;>
    simp only [State.resumeByHalt,appendFrames,halt,kind,State.resumeSuccess,State.resumeRevert,State.resumeException,
      State.resumeCreateSuccess,State.resumeCreateRevert,State.resumeCreateException] <;>
    first | rfl | (split <;> rename_i result <;> (try simp only [result,ite_true,ite_false]) <;>
      first | rfl | (split <;> rename_i more <;> (try simp only [more,ite_true,ite_false]) <;> rfl))

private theorem model_append (c : IR.Code) (s : State) (fs : List Frame) (live : s.isDone = false) :
    modelStep c (appendFrames s fs) = appendFrames (modelStep c s) fs := by
  cases halt : s.halt with
  | Running =>
    unfold modelStep
    simp only [show (appendFrames s fs).halt = s.halt from rfl,halt]
    have cfg : (appendFrames s fs).executionEnv = s.executionEnv := rfl
    have fork : (appendFrames s fs).fork = s.fork := rfl
    simp only [cfg,fork,show (appendFrames s fs).gasAvailable = s.gasAvailable from rfl]
    by_cases active : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr = true
    · simp only [dite_eq_left active]
      cases Precompile.runWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr
        s.executionEnv.calldata s.gasAvailable active <;> rfl
    · simp only [dite_eq_right active]; exact execute_append c s fs
  | Success | Returned | Reverted | Exception =>
    cases stack : s.callStack with
    | nil => simp [State.isDone,State.isHalted,State.isRunning,halt,stack] at live
    | cons f rest =>
      simp only [modelStep,show (appendFrames s fs).halt = s.halt from rfl,halt,
        show (appendFrames s fs).callStack = s.callStack++fs from rfl,stack,List.cons_append]
      exact resume_append s f rest fs

private theorem pad_append (s t : State) (fs : List Frame) :
    Osaka.padFinalPush (appendFrames s fs) (appendFrames t fs) = appendFrames (Osaka.padFinalPush s t) fs := by
  unfold Osaka.padFinalPush
  simp only [show (appendFrames s fs).pc = s.pc from rfl,show (appendFrames s fs).executionEnv = s.executionEnv from rfl,
    show (appendFrames s fs).isRunning = s.isRunning from rfl,show (appendFrames t fs).isRunning = t.isRunning from rfl,
    show (appendFrames s fs).fork = s.fork from rfl,show (appendFrames t fs).stack = t.stack from rfl]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem next_append (s : State) (fs : List Frame) (live : s.isDone = false) :
    Osaka.next (appendFrames s fs) = appendFrames (Osaka.next s) fs := by
  let c := IR.Code.compile s.executionEnv.code
  have lo := Proof.step_eq c s rfl
  have hi := Proof.step_eq c (appendFrames s fs) rfl
  rw [Osaka.next,Osaka.next,← lo,← hi,model_append c s fs live,pad_append]

/-- Only the active fields and the change in frame depth participate in a
    call attempt event. The suspended parent's saved registers are opaque. -/
def callHistory (s t : State) (kind : Operation.SystemOps) (before after : Nat) : List Event :=
  let create := decide (kind = .CREATE ∨ kind = .CREATE2)
  let valueArg := decide (kind = .CALL ∨ kind = .CALLCODE)
  let amount := if create then s.stack.head? else if valueArg then s.stack[2]? else none
  let outcome : Attempt := if let .Exception e := t.halt then .fault e
    else if before < after then .entered
    else if s.executionEnv.depth ≥ 1024 then .depthLimit
    else if amount.any (fun v => decide ((s.accountMap s.executionEnv.address).balance < v)) then .balance
    else if create then
      if Account.maxNonce ≤ (s.accountMap s.executionEnv.address).nonce.toNat then .nonceLimit else .collision
    else .declined
  let req : Request := {
    kind, caller := s.executionEnv.address, gasArgument := if create then none else s.stack.head?
    target := if create then none else s.stack[1]?, value := amount
    input := payloadAt s (if create then 1 else if valueArg then 3 else 2)
    salt := if kind = .CREATE2 then s.stack[3]? else none, outcome}
  .attempt req (snapshot t) :: (if outcome == .entered then [.enter t.executionEnv t.gasAvailable (snapshot t)] else [])

private theorem history_append (op : Operation) (s t : State) (a b : Frame) :
    operationEvents op (appendFrames s [a]) (appendFrames t [a]) =
    operationEvents op (appendFrames s [b]) (appendFrames t [b]) := by
  cases op <;> try rfl
  case StackMemFlow op => cases op <;> rfl
  case System kind =>
    cases kind <;> first | rfl |
      (change callHistory s t _ (s.callStack++[a]).length (t.callStack++[a]).length =
          callHistory s t _ (s.callStack++[b]).length (t.callStack++[b]).length
       simp only [List.length_append,List.length_cons,List.length_nil])

theorem appendedLive (s : State) (f : Frame) : (appendFrames s [f]).isDone = false := by
  simp [State.isDone,appendFrames]

private theorem noExit (s : State) (f : Frame) : observeExit (appendFrames s [f]) = [] := by
  simp [observeExit,appendedLive]

theorem observe_append (s t : State) (a b : Frame) (live : s.isDone = false) :
    observe (appendFrames s [a]) (appendFrames t [a]) = observe (appendFrames s [b]) (appendFrames t [b]) := by
  unfold observe
  rw [noExit,noExit]
  change (if s.isRunning then (if precompileActive s then [] else match s.decodedOp with
     | some op => operationEvents op (appendFrames s [a]) (appendFrames t [a]) | none => []) else _) ++ [] = _
  cases yes : s.isRunning with
  | true =>
    simp only [show (appendFrames s [b]).isRunning = s.isRunning from rfl,yes,ite_true,List.append_nil,
      show precompileActive (appendFrames s [b]) = precompileActive s from rfl,
      show (appendFrames s [b]).decodedOp = s.decodedOp from rfl]
    split <;> try rfl
    cases s.decodedOp <;> first | rfl | apply history_append
  | false =>
    cases fs : s.callStack with
    | nil => simp [State.isDone,State.isHalted,yes,fs] at live
    | cons f rest =>
      simp only [show (appendFrames s [b]).isRunning = s.isRunning from rfl,yes,Bool.false_eq_true,ite_false,
        show (appendFrames s [a]).callStack = s.callStack++[a] from rfl,
        show (appendFrames s [b]).callStack = s.callStack++[b] from rfl,fs,List.cons_append]
      rfl

def parent (f : Frame) (pc : UInt256) (xs : List UInt256) : Frame := {f with pc,stack := xs}

private theorem halted_next (s : State) (f : Frame) (ended : s.isRunning = false) (empty : s.callStack = []) :
    Osaka.next (appendFrames s [f]) = s.resumeByHalt f [] := by
  let t := appendFrames s [f]
  let c := IR.Code.compile s.executionEnv.code
  change Osaka.padFinalPush t (stepF t) = _
  rw [← Proof.step_eq c t rfl]
  have core : modelStep c t = t.resumeByHalt f [] := by
    cases halt : s.halt with
    | Running => simp [State.isRunning,halt] at ended
    | Success | Returned | Reverted | Exception =>
      simp only [modelStep,show t.halt = s.halt from rfl,halt,show t.callStack = s.callStack++[f] from rfl,
        empty,List.nil_append]
  rw [core]
  have pad : ∀ z, Osaka.padFinalPush t z = z := by
    intro z
    unfold Osaka.padFinalPush
    cases atPC : t.executionEnv.code[t.pc.toNat]? <;> simp [atPC,show t.isRunning = false from ended]
  rw [pad]
  cases halt : s.halt with
  | Running => simp [State.isRunning,halt] at ended
  | Success | Returned | Reverted | Exception =>
    simp only [State.resumeByHalt,show t.halt = s.halt from rfl,halt]
    cases h : f.createAddr <;> first | rfl |
      (simp only [State.resumeSuccess,State.resumeRevert,State.resumeException,State.resumeCreateSuccess,
        State.resumeCreateRevert,State.resumeCreateException,t,appendFrames] <;> repeat' split <;> rfl)

/-- A halted child writes only the returned prefix of the suspended
    parent's actual requested output window. -/
theorem returned_memory (s : State) (f : Frame) (ended : s.isRunning = false)
    (empty : s.callStack = []) (call : f.createAddr = none) :
    ∃ out, (Osaka.next (appendFrames s [f])).memory =
      State.writeReturn f.memory out f.retOffset f.retSize := by
  rw [halted_next _ _ ended empty]
  cases halt : s.halt with
  | Running => simp [State.isRunning,halt] at ended
  | Success | Returned | Reverted =>
    simp only [State.resumeByHalt,call,halt,State.resumeSuccess,State.resumeRevert,State.resumeWith]
    exact ⟨s.hReturn,rfl⟩
  | Exception =>
    simp only [State.resumeByHalt,call,halt,State.resumeException,State.resumeWith]
    exact ⟨ByteArray.empty,rfl⟩

/-- Resuming a CALL-family parent always returns a 0/1 flag ahead of its
    original live words. The raw child status and pending frame remain visible
    in the event history even when the caller later reverts. -/
theorem resume_parent (s : State) (f : Frame) (loPC hiPC : UInt256) (rest : List UInt256)
    (ended : s.isRunning = false) (empty : s.callStack = []) (call : f.createAddr = none) :
    let lo := appendFrames s [parent f loPC rest]
    let hi := appendFrames s [parent f hiPC []]
    let x := Osaka.next lo; let y := Osaka.next hi
    ∃ v : UInt256, (v = 0 ∨ v = 1) ∧ x = raw y loPC (v::rest) ∧ y.stack = [v] ∧ y.pc = hiPC ∧
      y.executionEnv = f.executionEnv ∧ y.halt = .Running ∧ y.callStack = [] ∧ observe lo x = observe hi y := by
  dsimp only
  rw [halted_next _ _ ended empty,halted_next _ _ ended empty]
  have finish (g : Frame) (k : UInt256) (vs : List UInt256) : (parent g k vs).createAddr = g.createAddr := rfl
  have parentStack (g : Frame) : (appendFrames s [g]).callStack = [g] := by simp [appendFrames,empty]
  have no (g : Frame) : (appendFrames s [g]).isRunning = false := ended
  cases halt : s.halt with
  | Running => simp [State.isRunning,halt] at ended
  | Success | Returned | Reverted | Exception =>
    simp only [State.resumeByHalt,finish,call,halt,observe,no,Bool.false_eq_true,ite_false,parentStack]
    first | exact ⟨1,.inr rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
          | exact ⟨0,.inl rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Init code returns a candidate runtime program. The reference model
    decides whether to install it and charges the deposit before resuming.
    Only a revert exposes the child's output through the return data. -/
theorem resume_creation (s : State) (f : Frame) (loPC hiPC : UInt256) (rest : List UInt256)
    (addr : AccountAddress) (ended : s.isRunning = false) (empty : s.callStack = [])
    (create : f.createAddr = some addr) :
    let lo := appendFrames s [parent f loPC rest]
    let hi := appendFrames s [parent f hiPC []]
    let x := Osaka.next lo; let y := Osaka.next hi
    ∃ v : UInt256, (v = 0 ∨ v = addr.toUInt256) ∧ x = raw y loPC (v::rest) ∧ y.stack = [v] ∧
      y.executionEnv = f.executionEnv ∧ y.halt = .Running ∧ y.callStack = [] ∧
      y.returnData = (match s.halt with | .Reverted => s.hReturn | _ => .empty) ∧ observe lo x = observe hi y := by
  dsimp only
  rw [halted_next _ _ ended empty,halted_next _ _ ended empty]
  have finish (g : Frame) (k : UInt256) (vs : List UInt256) : (parent g k vs).createAddr = g.createAddr := rfl
  have parentStack (g : Frame) : (appendFrames s [g]).callStack = [g] := by simp [appendFrames,empty]
  have no (g : Frame) : (appendFrames s [g]).isRunning = false := ended
  cases halt : s.halt with
  | Running => simp [State.isRunning,halt] at ended
  | Success | Returned | Reverted | Exception =>
    simp only [State.resumeByHalt,finish,create,halt,observe,no,Bool.false_eq_true,ite_false,parentStack]
    try simp only [State.resumeCreateSuccess]
    repeat' split
    all_goals first
      | exact ⟨addr.toUInt256,.inr rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      | exact ⟨0,.inl rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Decompiler.High.Flow
