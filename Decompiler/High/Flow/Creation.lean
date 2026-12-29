import Decompiler.High.Flow.Child
import Decompiler.Proof.System

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

inductive Creation where | create | create2
  deriving Repr, DecidableEq

namespace Creation

private def system : Creation → Operation.SystemOps
  | .create => .CREATE | .create2 => .CREATE2

def op (k : Creation) := Operation.System k.system

def name : Creation → String
  | .create => "evm.create_from" | .create2 => "evm.create2_from"

def ofOp : Operation → Option Creation
  | .CREATE => some .create | .CREATE2 => some .create2 | _ => none

/-- The amount and optional salt surround a typed view of the init code.
    Borrowing this view leaves validation and expansion at the creation site. -/
private def inputs : InputShape := .word (.view .words)

private def values (s : State) (v : UInt256) : List Scalar :=
  [.uint v,.bytes s.returnData.data.toList]

private theorem collected (k : Creation) (s : State) (v : UInt256) (es : List Event)
    (stack : s.stack = [v]) (top : s.callStack = []) (running : s.halt = .Running) :
    collect k.op s es = some ({s with stack := []},values s v,es) := by
  cases s; simp only at stack top running; subst_vars; cases k <;> rfl

private theorem tick {d : Document} {s env ks} (k : Creation) (active : s.callStack.isEmpty = false) :
    let m := machine s env ks (.child k.name)
    d.step m = afterNative m k.name (collect k.op (Osaka.next s) (observe s (Osaka.next s))) := by
  have live : s.isDone = false := by simp [State.isDone,active]
  have actual : nested k.name s = collect k.op (Osaka.next s) (observe s (Osaka.next s)) := by
    cases s with
    | mk _ _ _ _ _ frames => cases frames <;> first | contradiction | (cases k <;> rfl)
  dsimp only
  unfold Document.step
  rw [ite_eq_right (Bool.eq_false_iff.mp (show (machine s env ks (.child k.name)).done = false from live))]
  rw [← actual]; rfl

/-- Run init code in lockstep through any depth of nested calls, preserving
    the creation frame's saved world and the complete sequence of events. -/
private theorem child {cut} (k : Creation) (d : Document) (f : Frame) (addr : AccountAddress)
    (loPC hiPC : UInt256) (rest : List UInt256) (env : Locals) (ks : List Kont)
    (create : f.createAddr = some addr)
    (resume : ∀ s : State, s.executionEnv = f.executionEnv → s.halt = .Running → s.callStack = [] →
      ∀ v : UInt256, Open d cut (raw s loPC (v::rest)) (machine s env ks (.values (values s v))))
    (initial : State) :
    Open d cut (appendFrames initial [parent f loPC rest])
      (machine (appendFrames initial [parent f hiPC []]) env ks (.child k.name)) := by
  let left := parent f loPC rest
  let right := parent f hiPC []
  let rel := fun (x : State) (y : Machine) =>
    Open d cut x y ∨ ∃ c, x = appendFrames c [left] ∧ y = machine (appendFrames c [right]) env ks (.child k.name)
  refine ⟨rel,?_,.inr ⟨initial,rfl,rfl⟩⟩
  rintro x y (known|⟨c,rfl,rfl⟩)
  · rcases Open.aligned x y known with done|⟨es,u,v,l,h,t⟩
    · exact .inl done
    · exact .inr ⟨es,u,v,l,h,.inl t⟩
  let lo := appendFrames c [left]
  let hi := appendFrames c [right]
  let ev := observe lo (Osaka.next lo)
  have low : reference.step lo = some (Osaka.next lo,ev) := by simp [reference,lo,appendedLive,ev]
  have active : hi.callStack.isEmpty = false := by simp [hi,appendFrames]
  by_cases live : c.isDone = false
  · let n := Osaka.next c
    have l := next_append c [left] live
    have h := next_append c [right] live
    have events : observe hi (Osaka.next hi) = ev := by
      change observe (appendFrames c [right]) _ = observe (appendFrames c [left]) _
      rw [l,h,observe_append c n right left live]
    have upper : d.step (machine hi env ks (.child k.name)) =
        some (machine (appendFrames n [right]) env ks (.child k.name),ev) := by
      rw [k.tick active,events]
      change afterNative _ _ (collect k.op (Osaka.next (appendFrames c [right])) ev) = _
      rw [h]
      have pending : collect k.op (appendFrames n [right]) ev = some (appendFrames n [right],[],ev) := by
        simp [collect,appendFrames]
      rw [pending]
      simp [afterNative,appendFrames]
    exact .inr ⟨ev,_,_,⟨0,Steps.one low⟩,⟨0,Steps.one upper⟩,.inr ⟨n,l,rfl⟩⟩
  · have ended : c.isDone = true := by cases status : c.isDone <;> simp_all
    have finished : c.isRunning = false ∧ c.callStack = [] := by
      simpa [State.isDone,State.isHalted] using ended
    obtain ⟨v,_,l,words,environment,running,top,_,events⟩ :=
      resume_creation c f loPC hiPC rest addr finished.1 finished.2 create
    let t := Osaka.next hi
    let res := {t with stack := []}
    have upper : d.step (machine hi env ks (.child k.name)) =
        some (machine res env ks (.values (values res v)),ev) := by
      have event : observe hi t = ev := events.symm
      rw [k.tick active,event,k.collected t v ev words top running]
      simp [afterNative,res,show t.callStack = [] from top,values]
    refine .inr ⟨ev,_,_,⟨0,Steps.one low⟩,⟨0,Steps.one upper⟩,.inl ?_⟩
    change Open d cut (Osaka.next (appendFrames c [parent f loPC rest])) _
    rw [l]
    exact resume res environment running top v

private theorem three (xs : List UInt256) (len : xs.length = 3) :
    ∃ a b c, xs = [a,b,c] := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,tail⟩⟩⟩ <;> simp_all

private theorem four (xs : List UInt256) (len : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,tail⟩⟩⟩⟩ <;> simp_all

private theorem stage (k : Creation) {src s} (r : Ready src s) (xs : List UInt256)
    (arity : xs.length = k.op.popArity) :
    let input := raw s s.pc xs
    let t := runOp k.op input none
    native k.name (inputs.values xs) s = collect k.op t (operationEvents k.op input t ++ observeExit t) := by
  let input := raw s s.pc xs
  have nativeEq : native k.name (inputs.values xs) s =
      let t := applyOperation k.op input
      collect k.op t (operationEvents k.op input t ++ observeExit t) := by
    have run := r.running; have top := r.top
    cases s; simp only at run top; subst_vars
    cases k with
    | create => obtain ⟨_,_,_,rfl⟩ := three xs arity; rfl
    | create2 => obtain ⟨_,_,_,_,rfl⟩ := four xs arity; rfl
  have same : applyOperation k.op input = runOp k.op input none := by
    unfold applyOperation runOp
    rw [show input.fork = .Osaka from r.osaka]
    dsimp only
    by_cases paid : Gas.baseCost .Osaka k.op ≤ input.gasAvailable
    · simp only [dite_eq_left paid]; cases k <;> rfl
    · simp only [dite_eq_right paid]; rfl
  dsimp only at nativeEq
  rw [same] at nativeEq; exact nativeEq

private def kernel (k : Creation) (s : State) (xs : List UInt256) : Except ExecutionException IR.SystemResult :=
  let fee := Gas.baseCost .Osaka k.op
  if paid : fee ≤ s.gasAvailable then IR.system k.system s.toSharedState (s.consumeGas _ paid).toSharedState xs
  else .error .OutOfGas

private inductive Outcome (env : ExecutionEnv) : IR.SystemResult → Prop where
  | declined {w : IR.World} (same : w.executionEnv = env) (clear : w.returnData = .empty) :
      Outcome env (.bind w 0)
  | entered {w : IR.World} {address value data gas} (same : w.executionEnv = env) :
      Outcome env (.invoke w (.create address value data gas))

private theorem chargeBind {α : Type} (w : IR.World) (cost : Nat)
    (f : IR.World → Except ExecutionException α) :
    (w.charge cost >>= f) = if cost ≤ w.gasAvailable then f {w with gasAvailable := w.gasAvailable-cost}
      else .error .OutOfGas := by
  unfold IR.World.charge; split <;> rfl

private theorem expandBind {α : Type} (w : IR.World) (words : Nat)
    (f : IR.World → Except ExecutionException α) :
    let cost := MachineState.memCost words - MachineState.memCost w.activeWords.toNat
    (w.expandTo words >>= f) = if cost ≤ w.gasAvailable then
      f {w with gasAvailable := w.gasAvailable-cost,activeWords := UInt256.ofNat words}
      else .error .OutOfGas := by
  dsimp only
  unfold IR.World.expandTo IR.World.charge; split <;> rfl

private theorem createOutcome (salt : Option UInt256) (w : IR.World) (value offset size : UInt256)
    (read : Nat → Nat → ByteArray) {out} (h : IR.create salt w value offset size read = .ok out) :
    Outcome w.executionEnv out := by
  simp only [IR.create,IR.World.touch,expandBind,chargeBind] at h
  simp only [throw,throwThe,MonadExceptOf.throw,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  repeat' first | contradiction | split at h
  all_goals cases h; constructor <;> rfl

set_option maxRecDepth 4096 in
private theorem outcome {k : Creation} {s : State} {xs out}
    (len : xs.length = k.op.popArity) (ok : k.kernel s xs = .ok out) : Outcome s.executionEnv out := by
  unfold kernel at ok; dsimp only at ok
  split at ok <;> try contradiction
  rename_i paid
  let w := (s.consumeGas _ paid).toSharedState
  let read := MachineState.readPadded w.memory
  change Outcome w.executionEnv out
  cases k with
  | create =>
    obtain ⟨v,p,n,rfl⟩ := three xs len
    simp only [system,IR.system,IR.systemReading] at ok
    exact createOutcome none w v p n read (out := out) ok
  | create2 =>
    obtain ⟨v,p,n,salt,rfl⟩ := four xs len
    simp only [system,IR.system,IR.systemReading] at ok
    exact createOutcome (some salt) w v p n read (out := out) ok

private def caller (s : State) (w : IR.World) (pc : UInt256) (xs : List UInt256) : State :=
  {s with toSharedState := w,pc,stack := xs}

private def complete (s : State) (pc : UInt256) (xs rest : List UInt256) :
    Except ExecutionException IR.SystemResult → State
  | .error e => {raw s pc (xs++rest) with halt := .Exception e}
  | .ok (.bind w v) => caller s w (pc+1) (v::rest)
  | .ok (.invoke w req) => req.launch (caller s w pc (xs++rest)) rest
  | .ok (.halt w kind keep) => {caller s w pc (if keep then xs++rest else rest) with halt := kind}

/-- The source and the language use exactly the same creation result.
    Charging, validation, address derivation and collision handling all
    belong to this common computation. Only the saved registers differ. -/
private theorem execute (k : Creation) (s : State) (pc : UInt256) (xs rest : List UInt256)
    (arity : xs.length = k.op.popArity) :
    runOp k.op (raw s pc (xs++rest)) none = complete s pc xs rest (k.kernel s xs) := by
  let t := raw s pc (xs++rest)
  let fee := Gas.baseCost .Osaka k.op
  have model : runOp k.op t none =
      DecompilerBase.Formal.finish t (Proof.systemFrame t k.op.popArity (k.kernel s xs)) := by
    by_cases paid : fee ≤ s.gasAvailable
    · have same : callOperation k.op t (t.consumeGas fee paid) none =
          Proof.systemFrame t k.op.popArity
            (IR.system k.system t.toSharedState (t.consumeGas fee paid).toSharedState (t.stack.take k.op.popArity)) :=
        (Proof.system_eq t k.system fee paid).symm
      have slice : t.stack.take k.op.popArity = xs := by
        change (xs++rest).take k.op.popArity = xs; rw [← arity,List.take_left]
      rw [slice] at same
      simp only [runOp,kernel,dite_eq_left (show Gas.baseCost .Osaka k.op ≤ t.gasAvailable from paid),
        dite_eq_left (show Gas.baseCost .Osaka k.op ≤ s.gasAvailable from paid)]
      exact congrArg (DecompilerBase.Formal.finish t) same
    · simp only [runOp,kernel,dite_eq_right (show ¬ Gas.baseCost .Osaka k.op ≤ t.gasAvailable from paid),
        dite_eq_right (show ¬ Gas.baseCost .Osaka k.op ≤ s.gasAvailable from paid)]
      rfl
  apply model.trans
  have drop : (xs++rest).drop k.op.popArity = rest := by rw [← arity,List.drop_left]
  cases k.kernel s xs with
  | error => rfl
  | ok a =>
    cases a <;> dsimp only [Proof.systemFrame,complete,caller,t,raw,Bind.bind,Except.bind,Pure.pure,
      Except.pure,DecompilerBase.Formal.finish] <;> rw [drop] <;> rfl

private theorem request (k : Creation) (s t : State) :
    operationEvents k.op s t = callHistory s t k.system s.callStack.length t.callStack.length := by
  cases k <;> rfl

private theorem events (k : Creation) (s : State) (pc : UInt256) (xs rest : List UInt256)
    (arity : xs.length = k.op.popArity) (lo hi : State) (world : lo.toSharedState = hi.toSharedState)
    (halt : lo.halt = hi.halt) (depth : lo.callStack.length = hi.callStack.length) :
    operationEvents k.op (raw s pc (xs++rest)) lo ++ observeExit lo =
    operationEvents k.op (raw s s.pc xs) hi ++ observeExit hi := by
  obtain ⟨a,p,u,n,h,fs⟩ := lo; obtain ⟨b,q,v,m,j,gs⟩ := hi
  change a = b at world; change h = j at halt; change fs.length = gs.length at depth
  subst b; subst j
  congr 1
  · rw [k.request,k.request]
    change callHistory (raw s pc (xs++rest)) _ _ s.callStack.length fs.length =
      callHistory (raw s s.pc xs) _ _ s.callStack.length gs.length
    rw [depth]
    cases k with
    | create => obtain ⟨_,_,_,rfl⟩ := three xs arity; rfl
    | create2 => obtain ⟨_,_,_,_,rfl⟩ := four xs arity; rfl
  · cases fs <;> cases gs <;> first | rfl | simp at depth

private theorem launch (s : State) (w : IR.World) (pc : UInt256) (xs rest : List UInt256)
    (empty : s.callStack = []) (addr : AccountAddress) (value : UInt256) (data : ByteArray) (gas : Nat) :
    let req := IR.CallRequest.create addr value data gas
    let hi := req.launch (caller s w s.pc xs) []
    let lo := req.launch (caller s w pc (xs++rest)) rest
    let f := hi.callStack.head!
    let initial := {hi with callStack := []}
    f.executionEnv = w.executionEnv ∧ f.createAddr = some addr ∧
      lo = appendFrames initial [parent f (pc+1) rest] ∧ hi = appendFrames initial [parent f (s.pc+1) []] := by
  cases s; simp only at empty; subst_vars
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem enters (k : Creation) : EntersPrimitive k.name := by
  intro d s env ks rev; cases k <;> rfl

private theorem restore {src s} (r : Ready src s) (t : State) (env : t.executionEnv = s.executionEnv)
    (running : t.halt = .Running) (top : t.callStack = []) : Ready src t :=
  ⟨running,top,(congrArg ExecutionEnv.code env).trans r.code,by rw [env,r.osaka],by
    change Precompile.isPrecompileWithConfig t.executionEnv.precompileConfig t.executionEnv.fork
      t.executionEnv.codeAddr = false
    rw [env]; exact r.inactive⟩

private theorem resume {src pc rest id port} (tail : Region src pc (.local id::rest) port)
    {d env ks remaining} (h : arguments env rest = some remaining) (free : Fresh id rest) (safe : floor port ≤ id)
    (sc : Scope src port d) (inside : sc.valid env ks)
    (s : State) (r : Ready src s) (v : UInt256) :
    Open d sc.cut (raw s pc (v::remaining))
      (machine s env (.bind [some id,none] tail.body::ks) (.values (values s v))) := by
  have bind : d.step (machine s env (.bind [some id,none] tail.body::ks) (.values (values s v))) =
      some (machine s ((id,.uint v)::env) (.pop 1::ks) (.eval tail.body),[]) := liveStep r rfl
  exact Open.before (r.raw pc _).live bind (tail.closes d s _ (.pop 1::ks) _ r
    (pushLocal free h (v := v)) sc (sc.push (.uint v) inside safe))

end Creation

/-- Bind the deployed address (zero on failure). The second component is
    the full return data, also available to subsequent return-data reads. -/
def creation {src pc port} (k : Creation) (site : Dispatcher.Valid src pc k.op none) (args rest : List Arg)
    (arity : args.length = k.op.popArity)
    (cap : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity)
    (id : Nat) (free : Fresh id rest) (safe : floor port ≤ id)
    (tail : Region src (pc+1) (.local id::rest) port) : Region src pc (args++rest) port where
  body := .bind false [some id,none] (.apply k.name [] (Creation.inputs.exprs args)) tail.body
  closes := by
    intro d s env ks vs r vals sc inside
    have original := vals
    rw [arguments_append] at vals
    cases inputsOK : arguments env args <;> simp [inputsOK] at vals
    cases restOK : arguments env rest <;> simp [restOK] at vals
    rename_i xs remaining
    subst vs
    let save := Kont.bind [some id,none] tail.body
    let expr := Expr.apply k.name [] (Creation.inputs.exprs args)
    let hiArgs := machine s env (save::ks) (.args (.prim k.name []) (Creation.inputs.values xs).reverse [])
    let lo := raw s pc (xs++remaining)
    let hi := raw s s.pc xs
    have len := (argLength inputsOK).trans arity
    have head : d.step (machine s env ks (.eval (.bind false [some id,none] expr tail.body))) =
        some (machine s env (save::ks) (.eval expr),[]) := liveStep r rfl
    have prepare := (Silent.one head).then (Creation.inputs.prepare (d := d) (ks := save::ks) r k.name inputsOK)
    have srcStep := (instruction r site (argLength original ▸ cap)).trans (k.execute s pc xs remaining len)
    have model := k.execute s s.pc xs [] len
    rw [List.append_nil] at model
    have actual := k.stage r xs len
    dsimp only at actual
    rw [model] at actual
    let x := Creation.complete s pc xs remaining (k.kernel s xs)
    let y := Creation.complete s s.pc xs [] (k.kernel s xs)
    let ev := operationEvents k.op hi y ++ observeExit y
    have high : d.step hiArgs = afterNative hiArgs k.name (collect k.op y ev) := by
      apply liveStep r
      rw [k.enters,List.reverse_reverse,actual]
    have dispatch {t values} (got : collect k.op y ev = some (t,values,ev)) :
        d.step hiArgs = some (machine t env (save::ks)
          (if t.callStack.isEmpty then .values values else .child k.name),ev) := by
      rw [high,got]; rfl
    have same (world : x.toSharedState = y.toSharedState) (halt : x.halt = y.halt)
        (depth : x.callStack.length = y.callStack.length) : reference.step lo = some (x,ev) := by
      have low := lowStep r srcStep
      rw [instructionEvents r site,k.events s pc xs remaining len x y world halt depth] at low
      exact low
    have resume := Creation.resume tail restOK free safe sc inside
    cases out : k.kernel s xs with
    | error e =>
      have lx : x = {lo with halt := .Exception e} := by simp [x,out,Creation.complete,lo]
      have hy : y = {hi with halt := .Exception e} := by simp [y,out,Creation.complete,hi]
      have low := same (by rw [lx,hy]; rfl) (by rw [lx,hy]) (by rw [lx,hy]; rfl)
      have ytop : y.callStack = [] := hy ▸ r.top
      have off : y.isRunning = false := by rw [hy]; rfl
      have step := dispatch (t := y) (values := []) (by simp [collect,off])
      have doneX : x.isDone = true := by rw [lx]; simp [lo,raw,State.isDone,State.isHalted,State.isRunning,r.top]
      have doneY : y.isDone = true := by simp [State.isDone,State.isHalted,off,ytop]
      exact Open.join ⟨0,Steps.one low⟩ (prepare.finish ⟨0,Steps.one step⟩) (Open.done doneX doneY)
    | ok result =>
      cases k.outcome len out with
      | @declined w envOK clear =>
        have lx : x = Creation.caller s w (pc+1) (0::remaining) := by simp [x,out,Creation.complete]
        have hy : y = Creation.caller s w (s.pc+1) [0] := by simp [y,out,Creation.complete]
        have low := same (by rw [lx,hy]; rfl) (by rw [lx,hy]; rfl) (by rw [lx,hy]; rfl)
        let st := {y with stack := []}
        have top : y.callStack = [] := by rw [hy]; exact r.top
        have running : y.halt = .Running := by rw [hy]; exact r.running
        have ready : Ready src st := Creation.restore r st (by change y.executionEnv = _; rw [hy]; exact envOK) running top
        have step := dispatch (k.collected y 0 ev (by rw [hy]; rfl) top running)
        have empty : st.callStack.isEmpty = true := by change y.callStack.isEmpty = true; rw [top]; rfl
        rw [ite_eq_left empty] at step
        apply Open.join ⟨0,Steps.one low⟩ (prepare.finish ⟨0,Steps.one step⟩)
        have eq : x = raw st (pc+1) (0::remaining) := by simp [lx,st,hy,raw,Creation.caller]
        rw [eq]; exact resume st ready 0
      | @entered w addr value data gas envOK =>
        obtain ⟨envF,kind,l,h⟩ := Creation.launch s w pc xs remaining r.top addr value data gas
        let entered := (IR.CallRequest.create addr value data gas).launch (Creation.caller s w s.pc xs) []
        let f := entered.callStack.head!
        let c : State := {entered with callStack := []}
        have lx : x = appendFrames c [parent f (pc+1) remaining] := by
          unfold x; rw [out]; exact l
        have hy : y = appendFrames c [parent f (s.pc+1) []] := by
          unfold y; rw [out]; simp only [Creation.complete,List.append_nil]; exact h
        have low := same (by rw [lx,hy]; rfl) (by rw [lx,hy]; rfl) (by rw [lx,hy]; simp [appendFrames])
        have pending : y.callStack.isEmpty = false := by simp [hy,appendFrames]
        have step := dispatch (t := y) (values := []) (by simp [collect,pending])
        simp only [pending,Bool.false_eq_true,ite_false] at step
        apply Open.join ⟨0,Steps.one low⟩ (prepare.finish ⟨0,Steps.one step⟩)
        rw [lx,hy]
        apply k.child d f addr (pc+1) (s.pc+1) remaining env (save::ks) kind _ c
        intro st caller running top v
        exact resume st (Creation.restore r st (caller.trans (envF.trans envOK)) running top) v

end Decompiler.High.Flow
