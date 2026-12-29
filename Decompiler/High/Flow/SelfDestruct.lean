import Decompiler.High.Flow.Primitive

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

/-- Only the beneficiary is an operand. The source handler tests the base
    fee, static mode, then the new-account and cold-recipient surcharges.
    Every branch halts, with no dependence on the other stack words. -/
private theorem destroyResult (s : State) (pc beneficiary : UInt256) (rest : List UInt256) :
    let t := runOp .SELFDESTRUCT (raw s s.pc [beneficiary]) none
    runOp .SELFDESTRUCT (raw s pc (beneficiary::rest)) none = raw t pc (beneficiary::rest) ∧
      t.isRunning = false ∧ t.callStack = s.callStack := by
  let target := AccountAddress.ofUInt256 beneficiary
  have cold (pc : UInt256) (xs : List UInt256) (target : AccountAddress) :
      Gas.selfDestructColdSurcharge (raw s pc xs) target = Gas.selfDestructColdSurcharge s target := rfl
  have stack (pc : UInt256) (xs : List UInt256) : (raw s pc xs).stack = xs := rfl
  have gas (pc : UInt256) (xs : List UInt256) : (raw s pc xs).gasAvailable = s.gasAvailable := rfl
  have env (pc : UInt256) (xs : List UInt256) : (raw s pc xs).executionEnv = s.executionEnv := rfl
  have accounts (pc : UInt256) (xs : List UInt256) : (raw s pc xs).accountMap = s.accountMap := rfl
  simp only [runOp,callOperation,stepF.system,stack,gas,State.consumeGas,State.fork,env,accounts,cold]
  by_cases paid : Gas.baseCost .Osaka .SELFDESTRUCT ≤ s.gasAvailable
  · simp only [dite_eq_left paid]
    by_cases forbidden : ¬s.executionEnv.permitStateMutation = true
    · simp only [ite_eq_left forbidden]; exact ⟨rfl,rfl,rfl⟩
    · simp only [ite_eq_right forbidden]
      by_cases enough : Gas.selfDestructSurcharge s.executionEnv.fork (s.accountMap target).isEmpty
          ((s.accountMap s.executionEnv.address).balance.toNat != 0) +
          Gas.selfDestructColdSurcharge s target ≤ s.gasAvailable - Gas.baseCost .Osaka .SELFDESTRUCT
      · dsimp only [target] at enough; simp only [dite_eq_left enough]; exact ⟨rfl,rfl,rfl⟩
      · dsimp only [target] at enough; simp only [dite_eq_right enough]; exact ⟨rfl,rfl,rfl⟩
  · simp only [dite_eq_right paid]; exact ⟨rfl,rfl,rfl⟩

private theorem destroyNative {src s} (r : Ready src s) (beneficiary : UInt256) :
    let input := raw s s.pc [beneficiary]
    let t := runOp .SELFDESTRUCT input none
    native "evm.selfdestruct" [.uint beneficiary] s =
      some (t,[],operationEvents .SELFDESTRUCT input t ++ observeExit t) := by
  let input := raw s s.pc [beneficiary]
  have staged : native "evm.selfdestruct" [.uint beneficiary] s =
      let t := applyOperation .SELFDESTRUCT input
      collect .SELFDESTRUCT t (operationEvents .SELFDESTRUCT input t ++ observeExit t) := by
    have running := r.running; have top := r.top
    cases s; simp only at running top; subst_vars; rfl
  have same : applyOperation .SELFDESTRUCT input = runOp .SELFDESTRUCT input none := by
    unfold applyOperation runOp
    rw [show input.fork = .Osaka from r.osaka]
    dsimp only
    by_cases paid : Gas.baseCost .Osaka .SELFDESTRUCT ≤ input.gasAvailable
    · simp only [dite_eq_left paid]; rfl
    · simp only [dite_eq_right paid]; rfl
  have halted : (runOp .SELFDESTRUCT input none).isRunning = false :=
    (destroyResult s s.pc beneficiary []).2.1
  dsimp only at staged
  rw [staged,same]
  simp [collect,halted,input]

/-- Execute the native terminal world effect once, including the attempted
    destruction event in failure cases and the final observation. -/
def destroy {src pc port} (addr : Arg) (rest : List Arg) (site : Dispatcher.Valid src pc .SELFDESTRUCT none)
    (cap : (addr::rest).length ≤ 1024+1) : Region src pc (addr::rest) port where
  body := .apply "evm.selfdestruct" [] [addr.expr]
  closes := by
    intro d s env ks vs r vals sc inside
    have fits : vs.length+Operation.SELFDESTRUCT.pushArity ≤ 1024+Operation.SELFDESTRUCT.popArity := by
      rw [argLength vals]; exact cap
    rw [arguments_cons] at vals
    cases pos : addr.word env <;> simp [pos] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i beneficiary remaining
    subst vs
    let hi := raw s s.pc [beneficiary]
    let t := runOp .SELFDESTRUCT hi none
    obtain ⟨result,halted,frames⟩ := destroyResult s pc beneficiary remaining
    have top : t.callStack = [] := frames.trans r.top
    have done : t.isDone = true := by
      have stopped : t.isRunning = false := halted
      simp [State.isDone,State.isHalted,stopped,top]
    have low := lowStep r ((instruction r site fits).trans result)
    rw [instructionEvents r site] at low
    have read : arguments env [addr] = some [beneficiary] := by rw [arguments_cons,pos]; rfl
    have high := nativeStep (d := d) (env := env) (ks := ks) r (fun _ _ _ _ _ => rfl)
      (destroyNative r beneficiary) top
    have prepare := primArgs (d := d) (ks := ks) r "evm.selfdestruct" read
    exact Open.join ⟨0,Steps.one low⟩ (prepare.finish ⟨0,Steps.one high⟩) (Open.done done done)

end Decompiler.High.Flow
