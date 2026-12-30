import Decompiler.High.Flow.Calls
import Decompiler.Proof.System
import Decompiler.Proof.Segments

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

def Message.system : Message → Operation.SystemOps
  | .call => .CALL | .callcode => .CALLCODE | .delegate => .DELEGATECALL | .staticCall => .STATICCALL

private def kernel (k : Message) (s : State) (xs : List UInt256) : Except ExecutionException IR.SystemResult :=
  let fee := Gas.baseCost .Osaka k.op
  if paid : fee ≤ s.gasAvailable then IR.system k.system s.toSharedState (s.consumeGas _ paid).toSharedState xs
  else .error .OutOfGas

private theorem Message.model (k : Message) (s : State) (pc : UInt256) (args rest : List UInt256)
    (arity : args.length = k.op.popArity) :
    let t := raw s pc (args++rest)
    runOp k.op t none = DecompilerBase.Formal.finish t (Proof.systemFrame t k.op.popArity (kernel k s args)) := by
  let t := raw s pc (args++rest)
  let fee := Gas.baseCost .Osaka k.op
  have slice : t.stack.take k.op.popArity = args := by
    change (args++rest).take k.op.popArity = args; rw [← arity,List.take_left]
  by_cases paid : fee ≤ s.gasAvailable
  · have eq : callOperation k.op t (t.consumeGas fee paid) none =
        Proof.systemFrame t k.op.popArity
          (IR.system k.system t.toSharedState (t.consumeGas fee paid).toSharedState (t.stack.take k.op.popArity)) := by
      cases k with
      | call => exact (Proof.system_eq t .CALL fee paid).symm
      | callcode => exact (Proof.system_eq t .CALLCODE fee paid).symm
      | delegate => exact (Proof.system_eq t .DELEGATECALL fee paid).symm
      | staticCall => exact (Proof.system_eq t .STATICCALL fee paid).symm
    rw [slice] at eq
    simp only [runOp,kernel,dite_eq_left (show Gas.baseCost .Osaka k.op ≤ (raw s pc (args++rest)).gasAvailable from paid),
      dite_eq_left (show Gas.baseCost .Osaka k.op ≤ s.gasAvailable from paid)]
    exact congrArg (DecompilerBase.Formal.finish t) eq
  · simp only [runOp,kernel,dite_eq_right (show ¬ Gas.baseCost .Osaka k.op ≤ (raw s pc (args++rest)).gasAvailable from paid),
      dite_eq_right (show ¬ Gas.baseCost .Osaka k.op ≤ s.gasAvailable from paid)]
    rfl

private theorem six (xs : List UInt256) (len : xs.length = 6) :
    ∃ a b c d e f, xs = [a,b,c,d,e,f] := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,tail⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem seven (xs : List UInt256) (len : xs.length = 7) :
    ∃ a b c d e f g, xs = [a,b,c,d,e,f,g] := by
  rcases xs with _|⟨a,tail⟩ <;> simp at len
  obtain ⟨_,_,_,_,_,_,rfl⟩ := six tail len
  exact ⟨_,_,_,_,_,_,_,rfl⟩

private theorem Message.stage (k : Message) {src s} (r : Ready src s) (xs : List UInt256)
    (arity : xs.length = k.op.popArity) :
    let input := raw s s.pc xs
    let t := runOp k.op input none
    native k.name ((inputShape k.op).values xs) s = collect k.op t (operationEvents k.op input t ++ observeExit t) := by
  let input := raw s s.pc xs
  have nativeEq : native k.name ((inputShape k.op).values xs) s =
      let t := applyOperation k.op input
      collect k.op t (operationEvents k.op input t ++ observeExit t) := by
    have run := r.running; have top := r.top
    cases s; simp only at run top; subst_vars
    cases k <;> first
      | (obtain ⟨_,_,_,_,_,_,rfl⟩ := six xs arity; rfl)
      | (obtain ⟨_,_,_,_,_,_,_,rfl⟩ := seven xs arity; rfl)
  have same : applyOperation k.op input = runOp k.op input none := by
    unfold applyOperation runOp
    rw [show input.fork = .Osaka from r.osaka]
    dsimp only
    by_cases paid : Gas.baseCost .Osaka k.op ≤ input.gasAvailable
    · simp only [dite_eq_left paid]; cases k <;> rfl
    · simp only [dite_eq_right paid]; rfl
  dsimp only at nativeEq
  rw [same] at nativeEq; exact nativeEq

/-- Last two explicitly evaluated CALL-family operands in stack order. -/
def Message.output (xs : List UInt256) : Nat × Nat :=
  ((xs.reverse[1]?.getD 0).toNat,(xs.reverse[0]?.getD 0).toNat)

private def outputOf (window : Nat × Nat) : IR.CallRequest → Prop
  | .call _ _ _ _ _ _ o n | .borrowed _ _ _ _ _ _ o n => (o,n) = window
  | .create .. => False

private def Allowed (env : ExecutionEnv) (memory : ByteArray) (window : Nat × Nat) : IR.SystemResult → Prop
  | .halt .. => False
  | .bind w v => w.executionEnv = env ∧ v = 0 ∧ w.memory = memory
  | .invoke w req => w.executionEnv = env ∧ w.memory = memory ∧ outputOf window req

private theorem bind_ok {α β : Type} {r : Except ExecutionException α} {f : α → Except ExecutionException β} {out}
    (got : (r >>= f) = .ok out) : ∃ x, r = .ok x ∧ f x = .ok out := by
  cases r with
  | error => contradiction
  | ok x => exact ⟨x,rfl,got⟩

private theorem chargeEnv (w : IR.World) (c : Nat) {z} (ok : w.charge c = .ok z) :
    z.executionEnv = w.executionEnv ∧ z.memory = w.memory := by
  unfold IR.World.charge at ok; split at ok <;> cases ok; exact ⟨rfl,rfl⟩

private theorem touchEnv (w : IR.World) (a n b m : UInt256) {z} (ok : w.touchTwo a n b m = .ok z) :
    z.executionEnv = w.executionEnv ∧ z.memory = w.memory := by
  obtain ⟨paid,charged,out⟩ := bind_ok ok
  cases out
  exact chargeEnv w _ (z := paid) charged

private abbrev plainCall : CallKind → Bool | .Call => true | _ => false
private abbrev pricedCall : CallKind → Bool | .Call | .CallCode => true | _ => false

private theorem invokeAllowed (kind : CallKind) (before paid : IR.World) (gas dest val i n o m : UInt256)
    (read : Nat → Nat → ByteArray) {out} (ok : IR.invokeCall kind before paid gas dest val i n o m read = .ok out) :
    Allowed paid.executionEnv paid.memory (o.toNat,m.toNat) out := by
  unfold IR.invokeCall at ok
  extract_lets env proceed at ok
  change (if plainCall kind = true ∧ ¬env.permitStateMutation ∧ val.toNat ≠ 0 then _ else _) = _ at ok
  by_cases restricted : plainCall kind = true ∧
      ¬env.permitStateMutation ∧ val.toNat ≠ 0
  · rw [ite_eq_left restricted] at ok; contradiction
  rw [ite_eq_right restricted] at ok
  change (paid.touchTwo i n o m >>= _) = .ok out at ok
  obtain ⟨mem,touch,ok⟩ := bind_ok (r := paid.touchTwo i n o m) ok
  obtain ⟨w,priced,ok⟩ := bind_ok (r := IR.World.charge mem _) ok
  obtain ⟨budget,forwarded,ok⟩ := bind_ok (r := IR.World.charge w _) ok
  have mw := touchEnv paid _ _ _ _ touch
  have first := chargeEnv mem _ priced
  have second := chargeEnv w _ forwarded
  have ww := first.1.trans mw.1
  have bw := second.1.trans ww
  have bytes := first.2.trans mw.2
  try dsimp only at ok
  change (if before.executionEnv.depth ≥ 1024 ∨
      (pricedCall kind = true ∧ (w.accountMap before.executionEnv.address).balance < val)
    then _ else _) = (Except.ok out : Except ExecutionException IR.SystemResult) at ok
  by_cases declined : before.executionEnv.depth ≥ 1024 ∨
      (pricedCall kind = true ∧
        (w.accountMap before.executionEnv.address).balance < val)
  · rw [ite_eq_left declined] at ok; cases ok; exact ⟨ww,rfl,bytes⟩
  · rw [ite_eq_right declined] at ok; cases kind <;> cases ok <;> exact ⟨bw,second.2.trans bytes,rfl⟩

private theorem Message.allowed {k : Message} {s : State} {xs out}
    (len : xs.length = k.op.popArity) (ok : kernel k s xs = .ok out) :
    Allowed s.executionEnv s.memory (Message.output xs) out := by
  unfold kernel at ok; dsimp only at ok
  split at ok <;> try contradiction
  rename_i paid
  let before := s.toSharedState
  let w := (s.consumeGas _ paid).toSharedState
  let read := MachineState.readPadded w.memory
  cases k with
  | call =>
    obtain ⟨g,x,v,i,n,o,m,rfl⟩ := seven xs len
    exact invokeAllowed .Call before w g x v i n o m read ok
  | callcode =>
    obtain ⟨g,x,v,i,n,o,m,rfl⟩ := seven xs len
    exact invokeAllowed .CallCode before w g x v i n o m read ok
  | delegate =>
    obtain ⟨g,x,i,n,o,m,rfl⟩ := six xs len
    exact invokeAllowed .DelegateCall before w g x 0 i n o m read ok
  | staticCall =>
    obtain ⟨g,x,i,n,o,m,rfl⟩ := six xs len
    exact invokeAllowed .StaticCall before w g x 0 i n o m read ok

private theorem Message.request (k : Message) (s t : State) :
    operationEvents k.op s t = callHistory s t k.system s.callStack.length t.callStack.length := by cases k <;> rfl

private theorem Message.events (k : Message) (s : State) (pc : UInt256) (inputs rest : List UInt256)
    (arity : inputs.length = k.op.popArity) (lo hi : State) (world : lo.toSharedState = hi.toSharedState)
    (halt : lo.halt = hi.halt) (depth : lo.callStack.length = hi.callStack.length) :
    operationEvents k.op (raw s pc (inputs++rest)) lo = operationEvents k.op (raw s s.pc inputs) hi := by
  obtain ⟨a,p,xs,n,h,fs⟩ := lo; obtain ⟨b,q,ys,m,j,gs⟩ := hi
  change a = b at world; change h = j at halt; change fs.length = gs.length at depth
  subst b; subst j
  rw [k.request,k.request]
  change callHistory (raw s pc (inputs++rest)) _ _ s.callStack.length fs.length =
    callHistory (raw s s.pc inputs) _ _ s.callStack.length gs.length
  rw [depth]
  cases k with
  | call | callcode =>
    obtain ⟨x,y,z,i,o,offset,size,rfl⟩ := seven inputs arity
    rfl
  | delegate | staticCall =>
    obtain ⟨x,y,z,i,o,size,rfl⟩ := six inputs arity
    rfl

private def callerState (s : State) (w : IR.World) (pc : UInt256) (xs : List UInt256) : State :=
  {s with toSharedState := w,pc,stack := xs}

/-- A real child sees the same active environment in both executions. The
    suspended caller differs only in the PC and its live operand binding. -/
private theorem launchPair (s : State) (w : IR.World) (pc : UInt256) (xs rest : List UInt256)
    (empty : s.callStack = []) (req : IR.CallRequest)
    (window : Nat × Nat) (message : outputOf window req) :
    let hi := req.launch (callerState s w s.pc xs) []
    let lo := req.launch (callerState s w pc (xs++rest)) rest
    let f := hi.callStack.head!
    let child := {hi with callStack := []}
    f.executionEnv = w.executionEnv ∧ f.createAddr = none ∧ f.memory = w.memory ∧
      (f.retOffset,f.retSize) = window ∧
      lo = appendFrames child [parent f (pc+1) rest] ∧ hi = appendFrames child [parent f (s.pc+1) []] := by
  cases s; simp only at empty; subst_vars
  cases req <;> first | contradiction | exact ⟨rfl,rfl,rfl,message,rfl,rfl⟩

private def flagExpr (id : Nat) : Expr := .apply "bool.word" [] [.var id]

private def resumedLocals (n : Nat) (v : UInt256) (env : Locals) : Locals :=
  (n,.uint v)::(n+1,.boolean (v.toNat != 0))::env

private theorem resumeCode {src pc rest n port cells arg} (tail : Framed src pc (arg::rest) port cells)
    (d : Document)
    (s : State) (env : Locals) (ks : List Kont) (remaining : List UInt256) (r : Ready src s)
    (h : arguments env rest = some remaining) (facts : HoldsCells cells s.memory)
    (fresh : Fresh n rest) (flagFresh : Fresh (n+1) rest) (safe : floor port ≤ n)
    (v : UInt256) (flag : v = 0 ∨ v = 1) (head : arg.word (resumedLocals n v env) = some v)
    (sc : Scope src port d) (inside : sc.valid env ks) :
    let convert := Expr.bind false [some n] (flagExpr (n+1)) tail.body
    let save := Kont.bind [some (n+1),none] convert
    Open d sc.cut (raw s pc (v::remaining)) (machine s env (save::ks) (.values (resultValues s v))) := by
  let convert := Expr.bind false [some n] (flagExpr (n+1)) tail.body
  let save := Kont.bind [some (n+1),none] convert
  let b := v.toNat != 0
  let withFlag : Locals := (n+1,.boolean b)::env
  let outer := Kont.pop 1::ks
  let inner := Kont.bind [some n] tail.body :: outer
  let op := Target.prim "bool.word" []
  let test := Kont.collect op [] []::inner
  have a : d.step (machine s env (save::ks) (.values (resultValues s v))) =
      some (machine s withFlag outer (.eval convert),[]) := liveStep r rfl
  have b1 : d.step (machine s withFlag outer (.eval convert)) =
      some (machine s withFlag inner (.eval (flagExpr (n+1))),[]) := liveStep r rfl
  have c : d.step (machine s withFlag inner (.eval (flagExpr (n+1)))) =
      some (machine s withFlag inner (.args op [] [.var (n+1)]),[]) := liveStep r rfl
  have enter : d.step (machine s withFlag inner (.args op [] [.var (n+1)])) =
      some (machine s withFlag test (.eval (.var (n+1))),[]) := liveStep r rfl
  have e : d.step (machine s withFlag test (.eval (.var (n+1)))) =
      some (machine s withFlag test (.values [.boolean b]),[]) := by
    apply liveStep r
    change (do let z ← List.lookup (n+1) withFlag; some (machine s withFlag test (.values [z]),[])) = _
    simp [withFlag,List.lookup]
  have f : d.step (machine s withFlag test (.values [.boolean b])) =
      some (machine s withFlag inner (.args op [.boolean b] []),[]) := liveStep r rfl
  have g : d.step (machine s withFlag inner (.args op [.boolean b] [])) =
      some (machine s withFlag inner (.values [.uint v]),[]) := by
    apply liveStep r
    rcases flag with rfl | rfl <;> rfl
  have bind : d.step (machine s withFlag inner (.values [.uint v])) =
      some (machine s (resumedLocals n v env) (Kont.pop 1::outer) (.eval tail.body),[]) := liveStep r rfl
  have kept : arguments withFlag rest = some remaining := (arguments_extend flagFresh).trans h
  have readyArgs : arguments (resumedLocals n v env) (arg::rest) = some (v::remaining) := by
    rw [arguments_cons,head]
    unfold resumedLocals
    rw [arguments_extend fresh,kept]
    rfl
  have linked := tail.closes d s (resumedLocals n v env) (Kont.pop 1::outer) _ r readyArgs facts sc
    (sc.push (.uint v) (sc.push (n := n+1) (.boolean b) inside (Nat.le.step safe)) safe)
  have live := (r.raw pc (v::remaining)).live
  exact Open.before live a (Open.before live b1 (Open.before live c (Open.before live enter
    (Open.before live e (Open.before live f (Open.before live g (Open.before live bind linked)))))))

private def resultState (s : State) (pc : UInt256) (xs rest : List UInt256) :
    Except ExecutionException IR.SystemResult → State
  | .error e => {raw s pc (xs++rest) with halt := .Exception e}
  | .ok (.bind w v) => callerState s w (pc+1) (v::rest)
  | .ok (.invoke w req) => req.launch (callerState s w pc (xs++rest)) rest
  | .ok (.halt w kind keep) => {callerState s w pc (if keep then xs++rest else rest) with halt := kind}

private theorem Message.result (k : Message) (s : State) (pc : UInt256) (xs rest : List UInt256)
    (arity : xs.length = k.op.popArity) :
    runOp k.op (raw s pc (xs++rest)) none = resultState s pc xs rest (kernel k s xs) := by
  apply (k.model s pc xs rest arity).trans
  have drop : (xs++rest).drop k.op.popArity = rest := by rw [← arity,List.drop_left]
  cases kernel k s xs with
  | error => rfl
  | ok a =>
    cases a <;> dsimp only [Proof.systemFrame,resultState,callerState,raw,Bind.bind,Except.bind,Pure.pure,
      Except.pure,DecompilerBase.Formal.finish] <;> rw [drop] <;> rfl

private theorem sameExit (s t : State) (world : s.toSharedState = t.toSharedState) (halt : s.halt = t.halt)
    (depth : s.callStack.length = t.callStack.length) : observeExit s = observeExit t := by
  obtain ⟨w,pc,stack,n,h,fs⟩ := s; obtain ⟨w',pc',stack',n',h',gs⟩ := t
  change w = w' at world; change h = h' at halt; change fs.length = gs.length at depth
  subst w'; subst h'
  cases fs <;> cases gs <;> first | rfl | simp at depth

private theorem Message.enters (k : Message) : EntersPrimitive k.name := by
  intro d s env ks rev; cases k <;> rfl

private theorem afterResult (m : Machine) (name : String) (s : State) (values : List Scalar) (es : List Event) :
    afterNative m name (some (s,values,es)) =
      some ({m with evm := s,control := if s.callStack.isEmpty then .values values else .child name},es) := rfl

def replyKont (id : Option Nat) (body : Expr) : Kont :=
  match id with
  | some n => .bind [some n,none] body
  | none => .next body

def replyExpr (id : Option Nat) (call body : Expr) : Expr :=
  match id with
  | some n => .bind false [some n,none] call body
  | none => .seq call body

/-- A discarded, Boolean or numeric reply starts at the same resumption
    state, for a rejected request as well as a completed child. -/
structure Reply (src : ByteArray) (pc : UInt256) (rest : List Arg) (port : Option Port) where
  id : Option Nat
  body : Expr
  resume : ∀ d s env ks remaining, Ready src s → arguments env rest = some remaining →
    ∀ v : UInt256, (v = 0 ∨ v = 1) → ∀ sc : Scope src port d, sc.valid env ks →
      Open d sc.cut (raw s pc (v::remaining))
        (machine s env (replyKont id body::ks) (.values (resultValues s v)))

/-- Protected cells are checked against the requested output interval.
    The child can return fewer bytes, including none. -/
def Outside (cells : Cells) (window : Nat × Nat) : Prop :=
  ∀ p v, (p,v) ∈ cells →
    p.toNat+32 ≤ window.1 ∨ window.1+window.2 ≤ p.toNat ∨ window.2 = 0

theorem Outside.returned {cells mem off size} (away : Outside cells (off,size))
    (known : HoldsCells cells mem) (out : ByteArray) :
    HoldsCells cells (State.writeReturn mem out off size) := by
  intro p v hit
  have gap := away p v hit
  dsimp only at gap
  unfold State.writeReturn
  dsimp only
  split
  · exact known p v hit
  · rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _
      (by rw [ByteArray.size_extract]; omega)]
    exact known p v hit

structure FrameReply (src : ByteArray) (pc : UInt256) (rest : List Arg)
    (port : Option Port) (cells : Cells) where
  id : Option Nat
  body : Expr
  resume : ∀ d s env ks remaining, Ready src s → arguments env rest = some remaining →
    HoldsCells cells s.memory → ∀ v : UInt256, (v = 0 ∨ v = 1) →
      ∀ sc : Scope src port d, sc.valid env ks →
      Open d sc.cut (raw s pc (v::remaining))
        (machine s env (replyKont id body::ks) (.values (resultValues s v)))

def FrameReply.numeric {src pc rest port n cells}
    (free : Fresh n rest) (flagFree : Fresh (n+1) rest) (safe : floor port ≤ n)
    (tail : Framed src pc (.local n::rest) port cells) : FrameReply src pc rest port cells where
  id := some (n+1)
  body := .bind false [some n] (flagExpr (n+1)) tail.body
  resume d s env ks remaining live read facts v flag :=
    resumeCode tail d s env ks remaining live read facts free flagFree safe v flag
      (by simp [Arg.word,resumedLocals])

/-- A POP of the success word needs no variable. The call still runs,
    including the child, returndata and buffer effects. POP can still
    fail if no gas remains when the parent resumes. -/
def FrameReply.discard {src pc rest port cells} (site : Dispatcher.Valid src pc .POP none)
    (room : List.length rest ≤ 1024) (tail : Framed src (pc+1) rest port cells) :
    FrameReply src pc rest port cells where
  id := none
  body := meterFirst (.fixed 2) tail.body
  resume := by
    intro d s env ks ws r read facts v _ sc inside
    have size : ws.length ≤ 1024 := argLength read ▸ room
    have enter : d.step (machine s env (.next (meterFirst (.fixed 2) tail.body)::ks) (.values (resultValues s v))) =
        some (machine s env ks (.eval (meterFirst (.fixed 2) tail.body)),[]) := liveStep r rfl
    exact Open.before (r.raw pc _).live enter
      (enterValues r sc site (Nat.succ_le_succ size) (fun _ _ => rfl) (pc+1) ws
        (fun _ _ => rfl) (tail.closes d _ env ks ws (r.deduct 2) read facts sc inside))

def FrameReply.plain {src pc rest port} (p : FrameReply src pc rest port []) : Reply src pc rest port :=
  ⟨p.id,p.body,fun d s env ks ws r h => p.resume d s env ks ws r h (emptyCells _)⟩

def Reply.numeric {src pc rest port n}
    (free : Fresh n rest) (flagFree : Fresh (n+1) rest) (safe : floor port ≤ n)
    (tail : Region src pc (.local n::rest) port) : Reply src pc rest port :=
  (FrameReply.numeric free flagFree safe (tail.frame [])).plain

/-- A resumed CALL-family result is always a bit, even when converted
    to the word consumed by ordinary arithmetic. -/
def Reply.bounded {src pc rest port n}
    (free : Fresh n rest) (flagFree : Fresh (n+1) rest) (safe : floor port ≤ n)
    (tail : Region src pc (.bounded n 0 2::rest) port) : Reply src pc rest port where
  id := some (n+1)
  body := .bind false [some n] (flagExpr (n+1)) tail.body
  resume d s env ks remaining live read v flag :=
    resumeCode (tail.frame []) d s env ks remaining live read (emptyCells _) free flagFree safe v flag (by
      apply Arg.bounded_word.mpr
      refine ⟨by simp [resumedLocals],Nat.zero_le _,?_⟩
      rcases flag with rfl | rfl <;> decide)

def Reply.discard {src pc rest port} (site : Dispatcher.Valid src pc .POP none)
    (room : List.length rest ≤ 1024) (tail : Region src (pc+1) rest port) : Reply src pc rest port :=
  (FrameReply.discard site room (tail.frame [])).plain

def Reply.framed {src pc rest port} (p : Reply src pc rest port) : FrameReply src pc rest port [] :=
  ⟨p.id,p.body,fun doc t locals stack ws ready read _ => p.resume doc t locals stack ws ready read⟩

/-- The call starts with explicit values. The preparation may be an
    ordinary operand list or the continuation of an immediately preceding
    word-producing instruction. Child execution and both kinds of reply
    share this one proof. -/
theorem preparedFrame {src pc port rest cells} {d : Document} {s : State} {env ks} {xs remaining : List UInt256}
    (k : Message) (site : Dispatcher.Valid src pc k.op none)
    (reply : FrameReply src (pc+1) rest port cells)
    (known : HoldsCells cells s.memory) (away : Outside cells (Message.output xs))
    (r : Ready src s) (restOK : arguments env rest = some remaining)
    (sc : Scope src port d) (inside : sc.valid env ks)
    (len : xs.length = k.op.popArity)
    (cap : (xs++remaining).length+k.op.pushArity ≤ 1024+k.op.popArity)
    {start : Machine} (prepare : Silent d start
      (machine s env (replyKont reply.id reply.body::ks)
        (.args (.prim k.name []) ((inputShape k.op).values xs).reverse []))) :
    Open d sc.cut (raw s pc (xs++remaining)) start := by
  let convert := reply.body
  let save := replyKont reply.id convert
  let hiArgs := machine s env (save::ks) (.args (.prim k.name []) ((inputShape k.op).values xs).reverse [])
  let lo := raw s pc (xs++remaining)
  let hi := raw s s.pc xs
  have srcStep := (instruction r site cap).trans (k.result s pc xs remaining len)
  have model := k.result s s.pc xs [] len
  rw [List.append_nil] at model
  have actual := k.stage r xs len
  dsimp only at actual
  rw [model] at actual
  let res := kernel k s xs
  let x := resultState s pc xs remaining res
  let y := resultState s s.pc xs [] res
  have low : reference.step lo = some (x,operationEvents k.op lo x ++ observeExit x) := by
    have next := lowStep r srcStep
    rw [instructionEvents r site] at next; exact next
  let ev := operationEvents k.op hi y ++ observeExit y
  have high : d.step hiArgs = afterNative hiArgs k.name (collect k.op y ev) := by
    apply liveStep r
    rw [k.enters,List.reverse_reverse,actual]
  have same (world : x.toSharedState = y.toSharedState) (halt : x.halt = y.halt)
      (depth : x.callStack.length = y.callStack.length) : reference.step lo = some (x,ev) := by
    rw [low,k.events s pc xs remaining len x y world halt depth,sameExit x y world halt depth]
  have resume (st : State) (valid : Ready src st) (facts : HoldsCells cells st.memory)
      (v : UInt256) (flag : v = 0 ∨ v = 1) :=
    reply.resume d st env ks remaining valid restOK facts v flag sc inside
  cases out : kernel k s xs with
  | error e =>
    have lx : x = {lo with halt := .Exception e} := by simp [x,res,out,resultState,lo]
    have hy : y = {hi with halt := .Exception e} := by simp [y,res,out,resultState,hi]
    have low' := same (by rw [lx,hy]; rfl) (by rw [lx,hy]) (by rw [lx,hy]; rfl)
    have ytop : y.callStack = [] := hy ▸ r.top
    have off : y.isRunning = false := by rw [hy]; rfl
    have get : collect k.op y ev = some (y,[],ev) := by simp [collect,off]
    rw [get] at high
    have step : d.step hiArgs = some (machine y env (save::ks) (.values []),ev) := by
      simpa only [afterResult,ytop,List.isEmpty_nil,ite_true] using high
    have doneX : x.isDone = true := by rw [lx]; simp [lo,raw,State.isDone,State.isHalted,State.isRunning,r.top]
    have doneY : y.isDone = true := by simp [State.isDone,State.isHalted,off,ytop]
    exact Open.join ⟨0,Steps.one low'⟩ (prepare.finish ⟨0,Steps.one step⟩) (Open.done doneX doneY)
  | ok result =>
    have allowed := k.allowed len out
    cases result with
    | halt => contradiction
    | bind w v =>
      obtain ⟨envOK,rfl,sameMemory⟩ := allowed
      have lx : x = callerState s w (pc+1) (0::remaining) := by simp [x,res,out,resultState]
      have hy : y = callerState s w (s.pc+1) [0] := by simp [y,res,out,resultState]
      have low' := same (by rw [lx,hy]; rfl) (by rw [lx,hy]; rfl) (by rw [lx,hy]; rfl)
      let st := {y with stack := []}
      have ready : Ready src st := by
        rw [show st = callerState s w (s.pc+1) [] from by simp [st,hy,callerState]]
        refine ⟨r.running,r.top,(congrArg ExecutionEnv.code envOK).trans r.code,?_,?_⟩
        · change w.executionEnv.fork = .Osaka; rw [envOK,r.osaka]
        · change Precompile.isPrecompileWithConfig w.executionEnv.precompileConfig w.executionEnv.fork w.executionEnv.codeAddr = false
          rw [envOK]; exact r.inactive
      have ytop : y.callStack = [] := ready.top
      have get := collectFlag k y 0 ev (by rw [hy]; rfl) ytop ready.running
      rw [get] at high
      have step : d.step hiArgs = some (machine st env (save::ks) (.values (resultValues st 0)),ev) := by
        change d.step hiArgs = some (machine {y with stack := []} env (save::ks) (.values (resultValues y 0)),ev)
        simpa only [afterResult,ytop,List.isEmpty_nil,ite_true] using high
      apply Open.join ⟨0,Steps.one low'⟩ (prepare.finish ⟨0,Steps.one step⟩)
      have eq : x = raw st (pc+1) (0::remaining) := by simp [lx,st,hy,raw,callerState]
      rw [eq]
      have preserved : st.memory = s.memory := by
        change y.memory = _
        rw [hy]; exact sameMemory
      exact resume st ready (preserved ▸ known) 0 (.inl rfl)
    | invoke w req =>
      obtain ⟨envOK,sameMemory,call⟩ := allowed
      obtain ⟨envF,kind,saved,window,l,h⟩ := launchPair s w pc xs remaining r.top req _ call
      let entered := req.launch (callerState s w s.pc xs) []
      let f := entered.callStack.head!
      let c : State := {entered with callStack := []}
      have lx : x = appendFrames c [parent f (pc+1) remaining] := by
        change resultState s pc xs remaining (kernel k s xs) = _; rw [out]; exact l
      have hy : y = appendFrames c [parent f (s.pc+1) []] := by
        change resultState s s.pc xs [] (kernel k s xs) = _; rw [out]; simp only [resultState,List.append_nil]; exact h
      have low' := same (by rw [lx,hy]; rfl) (by rw [lx,hy]; rfl)
        (by rw [lx,hy]; simp [appendFrames])
      have openY : y.callStack.isEmpty = false := by simp [hy,appendFrames]
      have pending : collect k.op y ev = some (y,[],ev) := by simp [collect,openY]
      rw [pending] at high
      have step : d.step hiArgs = some (machine y env (save::ks) (.child k.name),ev) := by
        simpa only [afterResult,openY,Bool.false_eq_true,ite_false] using high
      apply Open.join ⟨0,Steps.one low'⟩ (prepare.finish ⟨0,Steps.one step⟩)
      rw [lx,hy]
      apply k.child d f (pc+1) (s.pc+1) remaining env (save::ks) kind _ c
      intro st caller running top returned v flag
      obtain ⟨out,written⟩ := returned
      have preserved : HoldsCells cells st.memory := by
        rw [written]
        have reqWindow : (f.retOffset,f.retSize) = Message.output xs := window
        have reqMemory : f.memory = s.memory := saved.trans sameMemory
        exact Outside.returned (reqWindow ▸ away) (reqMemory ▸ known) out
      have restored : st.executionEnv = s.executionEnv := caller.trans (envF.trans envOK)
      exact resume st ⟨running,top,(congrArg ExecutionEnv.code restored).trans r.code,by rw [restored,r.osaka],
        by change Precompile.isPrecompileWithConfig st.executionEnv.precompileConfig st.executionEnv.fork st.executionEnv.codeAddr = false; rw [restored]; exact r.inactive⟩ preserved v flag

theorem preparedMessage {src pc port rest} {d : Document} {s : State} {env ks} {xs remaining : List UInt256}
    (k : Message) (site : Dispatcher.Valid src pc k.op none)
    (reply : Reply src (pc+1) rest port)
    (r : Ready src s) (restOK : arguments env rest = some remaining)
    (sc : Scope src port d) (inside : sc.valid env ks)
    (len : xs.length = k.op.popArity)
    (cap : (xs++remaining).length+k.op.pushArity ≤ 1024+k.op.popArity)
    {start : Machine} (prepare : Silent d start
      (machine s env (replyKont reply.id reply.body::ks)
        (.args (.prim k.name []) ((inputShape k.op).values xs).reverse []))) :
    Open d sc.cut (raw s pc (xs++remaining)) start := by
  exact preparedFrame k site reply.framed (emptyCells _) (by simp [Outside]) r restOK sc inside len cap prepare

/-- Only cells proved disjoint from the actual output operands are
    available after this interaction. -/
def messageFramed {src pc port cells} (k : Message) (site : Dispatcher.Valid src pc k.op none) (args rest : List Arg)
    (arity : args.length = k.op.popArity)
    (cap : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity)
    (away : ∀ {env xs}, arguments env args = some xs → Outside cells (Message.output xs))
    (reply : FrameReply src (pc+1) rest port cells) : Framed src pc (args++rest) port cells where
  body := replyExpr reply.id (.apply k.name [] ((inputShape k.op).exprs args))
    reply.body
  closes := by
    intro d s env ks vs r vals facts sc inside
    have original := vals
    rw [arguments_append] at vals
    cases inputsOK : arguments env args <;> simp [inputsOK] at vals
    cases restOK : arguments env rest <;> simp [restOK] at vals
    rename_i xs remaining
    subst vs
    let convert := reply.body
    let save := replyKont reply.id convert
    have len := (argLength inputsOK).trans arity
    have head : d.step (machine s env ks (.eval (replyExpr reply.id (.apply k.name [] ((inputShape k.op).exprs args)) convert))) =
        some (machine s env (save::ks) (.eval (.apply k.name [] ((inputShape k.op).exprs args))),[]) := by
      apply liveStep r
      unfold save
      cases reply.id <;> rfl
    have prepare := (Silent.one head).then ((inputShape k.op).prepare (d := d) (ks := save::ks) r k.name inputsOK)
    exact preparedFrame k site reply facts (away inputsOK) r restOK sc inside len (argLength original ▸ cap) prepare

def message {src pc port} (k : Message) (site : Dispatcher.Valid src pc k.op none) (args rest : List Arg)
    (arity : args.length = k.op.popArity)
    (cap : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity)
    (reply : Reply src (pc+1) rest port) : Region src pc (args++rest) port :=
  (messageFramed k site args rest arity cap (fun _ => by simp [Outside]) reply.framed).region

end Decompiler.High.Flow
