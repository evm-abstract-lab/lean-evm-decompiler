import Decompiler.High.Dispatcher

/-!
Local simulation cuts for stack-to-expression translation. The source stack
is an interpretation of named operands in the target's live lexical scope.
PC and the operand stack are internal to the source machine. The two machines
share the entire world, memory, gas, code as data and message environment.
-/
namespace Decompiler.High.Flow

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Imm)
open Decompiler.High.Dispatcher (Valid)

structure Ready (src : ByteArray) (s : State) : Prop where
  running : s.halt = .Running
  top : s.callStack = []
  code : s.executionEnv.code = src
  osaka : s.executionEnv.fork = .Osaka
  inactive : precompileActive s = false

def raw (s : State) (pc : UInt256) (vs : List UInt256) : State := {s with pc,stack := vs}

theorem Ready.live {src s} (h : Ready src s) : s.isDone = false := by
  simp [State.isDone,State.isHalted,State.isRunning,h.running]

theorem Ready.raw {src s} (h : Ready src s) (pc vs) : Ready src (raw s pc vs) :=
  ⟨h.running,h.top,h.code,h.osaka,h.inactive⟩

def callOperation (op : Operation) (s paid : State) (imm : Imm) : Except ExecutionException State :=
  match op with
  | .StopArith op => stepF.stopArith s paid op
  | .CompBit op => stepF.compBit s paid op
  | .Keccak op => stepF.keccak s paid op
  | .Env op => stepF.env s paid op
  | .Block op => stepF.block s paid op
  | .StackMemFlow op => stepF.stackMemFlow s paid op
  | .Push op => stepF.push s paid op imm
  | .Dup op => stepF.dup s paid op
  | .Swap op => stepF.swap s paid op
  | .DupN op => stepF.dupN s paid op
  | .SwapN op => stepF.swapN s paid op
  | .Exchange op => stepF.exchange s paid op
  | .Log op => stepF.log s paid op
  | .System op => stepF.system s paid op

def runOp (op : Operation) (s : State) (imm : Imm) : State :=
  let cost := Gas.baseCost .Osaka op
  DecompilerBase.Formal.finish s (if p : cost ≤ s.gasAvailable then
    callOperation op s (s.consumeGas _ p) imm else .error .OutOfGas)

theorem instruction {src s pc vs op imm} (ready : Ready src s) (site : Valid src pc op imm)
    (cap : vs.length + op.pushArity ≤ 1024 + op.popArity) :
    Osaka.next (raw s pc vs) = runOp op (raw s pc vs) imm := by
  let r := raw s pc vs
  have byte : r.executionEnv.code[r.pc.toNat]? = some (src[pc.toNat]?.getD 0) := by
    change s.executionEnv.code[pc.toNat]? = _; rw [ready.code]; exact site.1
  have full : pushWidth (src[pc.toNat]?.getD 0) - (r.executionEnv.code.size-(r.pc.toNat+1)) = 0 := by
    change _ - (s.executionEnv.code.size-(pc.toNat+1)) = 0
    rw [ready.code]; exact Nat.sub_eq_zero_of_le site.2.1
  have decoded : r.decoded = some (op,imm) := by
    unfold State.decoded
    change (do let (o,j) ← Decode.decodeAt s.executionEnv.code pc.toNat
               if o.availableInFork s.executionEnv.fork then some (o,j) else none) = _
    rw [ready.code,ready.osaka]
    exact site.2.2
  change Osaka.padFinalPush r (stepF r) = _
  unfold Osaka.padFinalPush
  simp only [byte,full,beq_self_eq_true,Bool.true_or,if_true]
  change DecompilerBase.Formal.finish r (stepFE r) = _
  unfold runOp
  congr 1
  unfold stepFE
  simp only [Id.run,show r.halt = .Running from ready.running]
  split
  · rename_i active
    change precompileActive s = true at active
    simp [ready.inactive] at active
  · have fits : r.stack.length+op.pushArity ≤ 1024+op.popArity := cap
    simp only [decoded,if_neg (Nat.not_lt.mpr fits)]
    have fork : r.fork = .Osaka := ready.osaka
    rw [fork]
    cases op <;> rfl

theorem instructionEvents {src s pc vs op imm} (ready : Ready src s) (site : Valid src pc op imm)
    (t : State) : observe (raw s pc vs) t = operationEvents op (raw s pc vs) t ++ observeExit t := by
  have rd : (raw s pc vs).decoded = some (op,imm) := by
    unfold State.decoded
    change (do let (o,j) ← Decode.decodeAt s.executionEnv.code pc.toNat
               if o.availableInFork s.executionEnv.fork then some (o,j) else none) = _
    rw [ready.code,ready.osaka]
    exact site.2.2
  have live : (raw s pc vs).isRunning = true := by simp [State.isRunning,raw,ready.running]
  simp [observe,live,show precompileActive (raw s pc vs) = false from ready.inactive,State.decodedOp,rd]

inductive Arg where
  | literal (v : UInt256)
  | local (id : Nat)
  deriving Repr, DecidableEq

def Arg.expr : Arg → Expr
  | .literal v => .literal (.uint v)
  | .local n => .var n

def Arg.word (env : Locals) : Arg → Option UInt256
  | .literal v => some v
  | .local n => do
    let .uint v ← env.lookup n | none
    return v

def arguments (env : Locals) (xs : List Arg) : Option (List UInt256) := xs.mapM (Arg.word env)

/-- The union of the independently sound local simulations. It includes
    cyclic executions and open-world child messages with arbitrarily many
    transitions. No gas or termination assumption is needed to compose cuts. -/
def Linked (d : Document) (x : State) (y : Machine) : Prop :=
  ∃ r, Aligned reference (language d) r ∧ r x y

theorem Linked.aligned (d : Document) : Aligned reference (language d) (Linked d) := by
  rintro x y ⟨r,h,cut⟩
  rcases h x y cut with done|⟨es,u,v,l,t,rest⟩
  · exact .inl done
  · exact .inr ⟨es,u,v,l,t,r,h,rest⟩

theorem Linked.done {d : Document} {x : State} {y : Machine} (lo : x.isDone = true) (hi : y.done = true) : Linked d x y :=
  ⟨fun s m => s.isDone = true ∧ m.done = true,fun _ _ ended => .inl ended,lo,hi⟩

theorem Linked.join {d x y u v es} (low : Segment reference x es u) (high : Segment (language d) y es v)
    (rest : Linked d u v) : Linked d x y := by
  refine ⟨fun a b => (a = x ∧ b = y) ∨ Linked d a b,?_,.inl ⟨rfl,rfl⟩⟩
  rintro a b (⟨rfl,rfl⟩|old)
  · exact .inr ⟨es,u,v,low,high,.inr rest⟩
  · rcases aligned d a b old with ended|⟨xs,k,m,l,t,next⟩
    · exact .inl ended
    · exact .inr ⟨xs,k,m,l,t,.inr next⟩

theorem Linked.before {d : Document} {x : State} {y z : Machine} (live : x.isDone = false) (step : d.step y = some (z,[]))
    (tail : Linked d x z) : Linked d x y := by
  rcases aligned d x z tail with ended|⟨es,a,b,l,⟨n,t⟩,next⟩
  · have halt : x.isDone = true := ended.1
    simp_all
  · exact join l ⟨n+1,Steps.cons step t⟩ next

/-- Every invocation of a suffix accounts for all of its actual events,
    including a gas failure inside the suffix. Lexical cleanup frames below a
    terminal expression are irrelevant to the message exit. -/
def Closes (src : ByteArray) (pc : UInt256) (slots : List Arg) (body : Expr) : Prop :=
  ∀ (d : Document) (s : State) (env : Locals) (ks : List Kont) (vs : List UInt256),
    Ready src s → arguments env slots = some vs →
    Linked d (raw s pc vs) ⟨s,.eval body,env,ks⟩

structure Region (src : ByteArray) (pc : UInt256) (slots : List Arg) where
  body : Expr
  closes : Closes src pc slots body

theorem scopes {d : Document} {a b z : Machine} {es : List Event}
    (step : d.step a = some (b,[])) (tail : Segment (language d) b es z) :
    Segment (language d) a es z := by
  obtain ⟨n,rest⟩ := tail
  exact ⟨n+1,Steps.cons step rest⟩

def startRegion {src} (a : Region src 0 []) :
    let d : Document := ⟨[],a.body,src.data.toList⟩
    Certificate src d := by
  let d : Document := ⟨[],a.body,src.data.toList⟩
  refine ⟨Linked d,?_,Linked.aligned d⟩
  intro i
  cases active : precompileActive (i.start src) with
  | true =>
    obtain ⟨_,_,_,l,h,lo,hi⟩ := Dispatcher.precompileEntry src d i active
    exact Linked.join l h (Linked.done lo hi)
  | false =>
    have init : (input i).start d.code = i.start src := by cases src; simp [d,input,Input.start,Invocation.start]
    let s := i.start src
    have r : Ready src s := ⟨rfl,rfl,rfl,rfl,active⟩
    have start : d.step (d.start (input i)) = some (⟨s,.eval a.body,[],[]⟩,[]) := by
      have enter : d.start (input i) = (⟨s,.start d.body,[],[]⟩ : Machine) := by
        unfold Document.start
        rw [init]
      rw [enter,Document.step,if_neg (Bool.eq_false_iff.mp
        (show (Machine.mk s (.start d.body) [] []).done = false from rfl))]
      simp only [transition,show precompileActive s = false from active,Bool.false_eq_true,if_false]
      rfl
    exact Linked.before r.live start (a.closes d s [] [] [] r rfl)

end Decompiler.High.Flow
