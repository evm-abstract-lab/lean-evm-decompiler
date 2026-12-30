import Decompiler.High.Flow.Primitive

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

/-- These EVM instructions observe the current message or world and bind
    one word. The binding evaluates the native read exactly once. -/
inductive Read where
  | address | origin | caller | callvalue | calldatasize | codesize | gasprice | returndatasize | coinbase | timestamp | number | prevrandao | gaslimit | chainid | selfbalance | basefee | blobbasefee | msize
  deriving DecidableEq, Repr

def Read.op : Read → Operation
  | .address => .Env .ADDRESS
  | .origin => .Env .ORIGIN
  | .caller => .Env .CALLER
  | .callvalue => .Env .CALLVALUE
  | .calldatasize => .Env .CALLDATASIZE
  | .codesize => .Env .CODESIZE
  | .gasprice => .Env .GASPRICE
  | .returndatasize => .Env .RETURNDATASIZE
  | .coinbase => .Block .COINBASE
  | .timestamp => .Block .TIMESTAMP
  | .number => .Block .NUMBER
  | .prevrandao => .Block .PREVRANDAO
  | .gaslimit => .Block .GASLIMIT
  | .chainid => .Block .CHAINID
  | .selfbalance => .Block .SELFBALANCE
  | .basefee => .Block .BASEFEE
  | .blobbasefee => .Block .BLOBBASEFEE
  | .msize => .StackMemFlow .MSIZE

def Read.name : Read → String
  | .address => "evm.address"
  | .origin => "evm.origin"
  | .caller => "evm.caller"
  | .callvalue => "evm.callvalue"
  | .calldatasize => "evm.calldatasize"
  | .codesize => "evm.codesize"
  | .gasprice => "evm.gasprice"
  | .returndatasize => "evm.returndatasize"
  | .coinbase => "evm.coinbase"
  | .timestamp => "evm.timestamp"
  | .number => "evm.number"
  | .prevrandao => "evm.prevrandao"
  | .gaslimit => "evm.gaslimit"
  | .chainid => "evm.chainid"
  | .selfbalance => "evm.selfbalance"
  | .basefee => "evm.basefee"
  | .blobbasefee => "evm.blobbasefee"
  | .msize => "evm.msize"

def Read.value (s : State) : Read → UInt256
  | .address => s.executionEnv.address.toUInt256
  | .origin => s.executionEnv.origin.toUInt256
  | .caller => s.executionEnv.caller.toUInt256
  | .callvalue => s.executionEnv.weiValue
  | .calldatasize => UInt256.ofNat s.executionEnv.calldata.size
  | .codesize => UInt256.ofNat s.executionEnv.code.size
  | .gasprice => s.executionEnv.gasPrice
  | .returndatasize => UInt256.ofNat s.returnData.size
  | .coinbase => s.executionEnv.header.coinbase.toUInt256
  | .timestamp => s.executionEnv.header.timestamp
  | .number => s.executionEnv.header.number
  | .prevrandao => s.executionEnv.header.prevRandao
  | .gaslimit => s.executionEnv.header.gasLimit
  | .chainid => s.executionEnv.header.chainId
  | .selfbalance => (s.accountMap s.executionEnv.address).balance
  | .basefee => s.executionEnv.header.baseFeePerGas
  | .blobbasefee => s.executionEnv.header.blobBaseFee
  | .msize => UInt256.ofNat (32*s.activeWords.toNat)

def Read.ofOp : Operation → Option Read
  | .Env .ADDRESS => some .address
  | .Env .ORIGIN => some .origin
  | .Env .CALLER => some .caller
  | .Env .CALLVALUE => some .callvalue
  | .Env .CALLDATASIZE => some .calldatasize
  | .Env .CODESIZE => some .codesize
  | .Env .GASPRICE => some .gasprice
  | .Env .RETURNDATASIZE => some .returndatasize
  | .Block .COINBASE => some .coinbase
  | .Block .TIMESTAMP => some .timestamp
  | .Block .NUMBER => some .number
  | .Block .PREVRANDAO => some .prevrandao
  | .Block .GASLIMIT => some .gaslimit
  | .Block .CHAINID => some .chainid
  | .Block .SELFBALANCE => some .selfbalance
  | .Block .BASEFEE => some .basefee
  | .Block .BLOBBASEFEE => some .blobbasefee
  | .StackMemFlow .MSIZE => some .msize
  | _ => none

private def readResult (input : State) (v : UInt256) (fee : Nat) : State :=
  (deduct input fee).replaceStackAndIncrPC (v::input.stack)

private theorem Read.lowPaid (a : Read) (s : State) (pc : UInt256) (args : List UInt256)
    (p : Gas.baseCost .Osaka a.op ≤ s.gasAvailable) :
    let t := raw s pc args
    callOperation a.op t (t.consumeGas _ p) none = .ok (readResult t (a.value s) (Gas.baseCost .Osaka a.op)) := by
  cases a <;> rfl

private theorem Read.highApply (a : Read) {src s} (r : Ready src s) :
    let t := {s with stack := []}
    applyOperation a.op t = if Gas.baseCost .Osaka a.op ≤ s.gasAvailable then
      readResult t (a.value s) (Gas.baseCost .Osaka a.op) else fault t := by
  let t := {s with stack := []}
  have fork : t.fork = .Osaka := r.osaka
  unfold applyOperation
  change (let base := Gas.baseCost t.fork a.op; _) = _
  rw [fork]
  dsimp only
  by_cases h : Gas.baseCost .Osaka a.op ≤ s.gasAvailable
  · rw [dif_pos (show Gas.baseCost .Osaka a.op ≤ t.gasAvailable from h),if_pos h]
    cases a <;> rfl
  · rw [dif_neg (show ¬ Gas.baseCost .Osaka a.op ≤ t.gasAvailable from h),if_neg h]
    rfl

private theorem Read.nativeRead (a : Read) {src s} (r : Ready src s) :
    native a.name [] s = let input := {s with stack := []}
      let t := applyOperation a.op input
      collect a.op t (operationEvents a.op input t ++ observeExit t) := by
  have live := r.running; have top := r.top
  cases s; simp only at live top; subst_vars
  cases a <;> rfl

private theorem Read.quiet (a : Read) (s t : State) : operationEvents a.op s t = [] := by cases a <;> rfl

private theorem Read.collected (a : Read) (s : State) (vs : List UInt256) (pc : UInt256) (v : UInt256)
    (fee : Nat) {src} (r : Ready src s) :
    let t := readResult (raw s pc vs) v fee
    collect a.op t [] = some ({t with stack := []},[.uint v],[]) := by
  let t := readResult (raw s pc vs) v fee
  have running : t.isRunning = true := by change s.isRunning = true; simp [State.isRunning,r.running]
  have top : t.callStack = [] := r.top
  change collect a.op t [] = some ({t with stack := []},[.uint v],[])
  unfold collect
  simp only [top,List.isEmpty_nil,running,Bool.true_and,if_true]
  cases a <;> rfl

def Read.rule (a : Read) : WordRule where
  name := a.name
  op := a.op
  enters := by intro d s env ks rev; cases a <;> rfl
  mirror := by
    intro src s pc inputs rest r arity
    have zero : a.op.popArity = 0 := by cases a <;> rfl
    have nil := List.length_eq_zero_iff.mp (arity.trans zero)
    subst inputs
    dsimp only [List.nil_append,List.map_nil]
    let fee := Gas.baseCost .Osaka a.op
    let lo := raw s pc rest
    let input := raw s s.pc []
    let paid := readResult input (a.value s) fee
    have backend := a.nativeRead r
    have act := a.highApply r
    dsimp only at backend act
    rw [act] at backend
    by_cases enough : fee ≤ s.gasAvailable
    · have low : runOp a.op lo none = readResult lo (a.value s) fee := by
        simp only [runOp,dif_pos (show Gas.baseCost .Osaka a.op ≤ lo.gasAvailable from enough)]
        rw [a.lowPaid s pc rest enough]; rfl
      have readyPaid : Ready src paid := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
      have high : native a.name [] s = some ({paid with stack := []},[.uint (a.value s)],[]) := by
        rw [backend,if_pos enough]
        change collect a.op paid (operationEvents a.op input paid ++ observeExit paid) = _
        rw [a.quiet,observeLive readyPaid]
        exact a.collected s [] s.pc _ _ r
      refine ⟨_,_,[],high,r.top,?_,.inr ⟨a.value s,rfl,?_,⟨r.running,r.top,r.code,r.osaka,r.inactive⟩⟩⟩
      · rw [low,a.quiet,observeLive (show Ready src (readResult lo (a.value s) fee) from
          ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩)]; rfl
      · exact low
    · have low : runOp a.op lo none = fault lo := by
        simp only [runOp,dif_neg (show ¬ Gas.baseCost .Osaka a.op ≤ lo.gasAvailable from enough)]
        rfl
      let hi := fault input
      have no : hi.isRunning = false := rfl
      have top : hi.callStack = [] := r.top
      have high : native a.name [] s = some (hi,[],observeExit hi) := by
        rw [backend,if_neg enough]
        change collect a.op hi (operationEvents a.op input hi ++ observeExit hi) = _
        simp [collect,a.quiet,top,no]
      refine ⟨_,_,_,high,top,?_,.inl ⟨?_,(r.raw s.pc []).faultDone⟩⟩
      · rw [low,a.quiet]; rfl
      · rw [low]; exact (r.raw pc rest).faultDone

end Decompiler.High.Flow
