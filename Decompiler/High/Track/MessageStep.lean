import Decompiler.High.Track.Request
import Decompiler.High.Track.MessageMemory
import Decompiler.High.Track.Suspended

/-!
Run one explicit CALL-family primitive on two high-language frames. Both
view operands and the entire input payload must agree. An immediate fault,
a declined call and an invocation have different observable transitions.
-/
namespace Decompiler.High.Track.Transfer
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Erase Simplify
open private Decompiler.High.Flow.Message.stage Decompiler.High.Flow.Message.result
  Decompiler.High.Flow.Message.allowed Decompiler.High.Flow.resultState Decompiler.High.Flow.callerState
  Decompiler.High.Flow.outputOf Decompiler.High.Flow.Allowed from Decompiler.High.Flow.Message

variable {src : ByteArray} {s : State} {x : Locals} {a b : List Kont} {d : Document}
  {k : Message} {vs : List Scalar}

private abbrev target (k : Message) (vs : List Scalar) :=
  Control.args (.prim k.name []) vs.reverse []

private def emitted (k : Message) (p : Params) (s t : State) :=
  operationEvents k.op (raw s s.pc (p.words k)) t ++ observeExit t

private def answer (k : Message) (p : Params) (s : State) (result : Except ExecutionException IR.SystemResult) :=
  let t := Decompiler.High.Flow.resultState s s.pc (p.words k) [] result
  collect k.op t (emitted k p s t)

private theorem entered (p : Params) (r : Ready src s)
    (norm : ∀ t, native k.name vs t = native k.name ((inputShape k.op).values (p.words k)) t) :
    d.step (machine s x a (target k vs)) =
      afterNative (machine s x a (target k vs)) k.name (answer k p s (kernel k s (p.words k))) := by
  have model := Decompiler.High.Flow.Message.result k s s.pc (p.words k) [] (p.length k)
  rw [List.append_nil] at model
  apply liveStep r
  rw [target,enter k,List.reverse_reverse,norm,Decompiler.High.Flow.Message.stage k r _ (p.length k)]
  rw [model]
  rfl

private theorem values {t : State} {vals es}
    (top : t.callStack = []) (act : d.step (machine s x a (target k vs)) =
      afterNative (machine s x a (target k vs)) k.name (some (t,vals,es))) :
    d.step (machine s x a (target k vs)) = some (machine t x a (.values vals),es) := by
  rw [act]; simp [afterNative,top,machine]

private theorem mirror (p : Params) (m : ByteArray) (t : State)
    (equal : MachineState.readPadded s.memory p.i.toNat p.n.toNat = MachineState.readPadded m p.i.toNat p.n.toNat) :
    emitted k p (changeMemory s m) (changeMemory t m) = emitted k p s t := by
  unfold emitted
  rw [events k p s m t (changeMemory t m) equal rfl rfl rfl rfl rfl]
  rfl

private theorem launched (w : IR.World) (req : IR.CallRequest) (xs : List UInt256) (m : ByteArray)
    (parent : s.callStack = []) (window : Nat × Nat)
    (ok : Decompiler.High.Flow.outputOf window req) :
    let u := req.launch (Decompiler.High.Flow.callerState s w s.pc xs) []
    let v := req.launch (Decompiler.High.Flow.callerState (changeMemory s m) {w with memory := m} s.pc xs) []
    ∃ c f, f.createAddr = none ∧ f.stack = [] ∧ f.executionEnv = w.executionEnv ∧
      f.memory = w.memory ∧ (f.retOffset,f.retSize) = window ∧ u = appendFrames c [f] ∧
      v = appendFrames c [{f with memory := m}] := by
  dsimp only
  let t := req.launch (Decompiler.High.Flow.callerState s w s.pc xs) []
  refine ⟨{t with callStack := []},t.callStack.head!,?_⟩
  dsimp only [t]
  cases s; simp only at parent; subst_vars
  cases req <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,ok,rfl,rfl⟩

private theorem pending (t : State) (f : Frame) (es : List Event)
    (act : d.step (machine s x a (target k vs)) =
      afterNative (machine s x a (target k vs)) k.name (collect k.op (appendFrames t [f]) es)) :
    d.step (machine s x a (target k vs)) = some (machine (appendFrames t [f]) x a (.child k.name),es) := by
  rw [act]
  simp [afterNative,collect,appendFrames,machine]

private theorem restored {t : State} (r : Ready src s) (env : t.executionEnv = s.executionEnv)
    (run : t.halt = .Running) (top : t.callStack = []) : Ready src t := by
  refine ⟨run,top,(congrArg ExecutionEnv.code env).trans r.code,?_,?_⟩
  · change t.executionEnv.fork = .Osaka; rw [env,r.osaka]
  · change Precompile.isPrecompileWithConfig t.executionEnv.precompileConfig t.executionEnv.fork
      t.executionEnv.codeAddr = false
    rw [env]; exact r.inactive

/-- The memory result is parameterized by an arbitrary returned prefix.
    The caller decides which facts can survive this precise window. -/
def Respond (J : Machine → Machine → Prop) (src : ByteArray) (x : Locals) (a b : List Kont)
    (before other : ByteArray) (p : Params) : Prop :=
  ∀ t : State, Ready src t → ∀ (out : ByteArray), t.memory = State.writeReturn before out p.o.toNat p.size.toNat →
    ∀ v, J (machine t x a (.values (resultValues t v)))
      (machine (changeMemory t (State.writeReturn other out p.o.toNat p.size.toNat)) x b (.values (resultValues t v)))

private def RespondWithEnv (J : Machine → Machine → Prop) (src : ByteArray) (x : Locals) (a b : List Kont)
    (s : State) (other : ByteArray) (p : Params) : Prop :=
  ∀ t : State, Ready src t → t.executionEnv = s.executionEnv →
    ∀ out, t.memory = State.writeReturn s.memory out p.o.toNat p.size.toNat →
    ∀ v, J (machine t x a (.values (resultValues t v)))
      (machine (changeMemory t (State.writeReturn other out p.o.toNat p.size.toNat)) x b (.values (resultValues t v)))

private theorem pair {J : Machine → Machine → Prop} (mode : Scoped.Matching d J)
    (p : Params) (r : Ready src s) (m : ByteArray)
    (norm : ∀ t, native k.name vs t = native k.name ((inputShape k.op).values (p.words k)) t)
    (equal : MachineState.readPadded s.memory p.i.toNat p.n.toNat = MachineState.readPadded m p.i.toNat p.n.toNat)
    (next : RespondWithEnv J src x a b s m p) :
    J (machine s x a (target k vs)) (machine (changeMemory s m) x b (target k vs)) := by
  have left := entered (d := d) (x := x) (a := a) p r norm
  have right := entered (d := d) (x := x) (a := b) p (ready r m) norm
  rw [kernel_memory k p s m equal] at right
  cases path : kernel k s (p.words k) with
  | error e =>
    rw [path] at left right
    let t := {raw s s.pc (p.words k) with halt := HaltKind.Exception e}
    have off : t.isRunning = false := rfl
    have done : t.isDone = true := by simp [State.isDone,State.isHalted,State.isRunning,t,raw,r.top]
    have leftAct : answer k p s (.error e) = some (t,[],emitted k p s t) := by
      simp only [answer,Decompiler.High.Flow.resultState,List.append_nil]
      change collect k.op t (emitted k p s t) = _
      simp [collect,off]
    have rightAct : answer k p (changeMemory s m) (mapResult (swap m) (.error e)) =
        some (changeMemory t m,[],emitted k p s t) := by
      simp only [answer,mapResult,Decompiler.High.Flow.resultState,List.append_nil]
      change collect k.op (changeMemory t m) (emitted k p (changeMemory s m) (changeMemory t m)) = _
      rw [mirror p m t equal]
      simp [collect,show (changeMemory t m).isRunning = false from off]
    rw [leftAct] at left
    rw [rightAct] at right
    exact mode.step (values (t := t) r.top left) (values (t := changeMemory t m) r.top right) (mode.accept (Run.endAt done done))
  | ok result =>
    have allowed := Decompiler.High.Flow.Message.allowed (k := k) (s := s) (p.length k) path
    rw [p.output k] at allowed
    rw [path] at left right
    cases result with
    | halt => contradiction
    | bind w v =>
      obtain ⟨env,rfl,mem⟩ := allowed
      let t := Decompiler.High.Flow.callerState s w (s.pc+1) [0]
      let z := {t with stack := []}
      have active : Ready src z := restored r env r.running r.top
      have leftAct : answer k p s (.ok (.bind w 0)) = some (z,resultValues z 0,emitted k p s t) :=
        collectFlag k t 0 _ rfl r.top r.running
      have rightAct : answer k p (changeMemory s m) (mapResult (swap m) (.ok (.bind w 0))) =
          some (changeMemory z m,resultValues z 0,emitted k p s t) := by
        rw [← mirror (k := k) p m t equal]
        exact collectFlag k (changeMemory t m) 0 _ rfl r.top r.running
      rw [leftAct] at left
      rw [rightAct] at right
      exact mode.step (values active.top left) (values (t := changeMemory z m) active.top right)
        (next z active env .empty mem 0)
    | invoke w req =>
      obtain ⟨env,mem,call⟩ := allowed
      obtain ⟨c,f,none,stack,valid,stored,whereAt,old,new⟩ :=
        launched w req (p.words k) m r.top (p.o.toNat,p.size.toNat) call
      simp only [answer,Decompiler.High.Flow.resultState,mapResult,swap,List.append_nil] at left right
      rw [old] at left
      rw [new] at right
      let g := {f with memory := m}
      have obs : emitted k p (changeMemory s m) (appendFrames c [g]) = emitted k p s (appendFrames c [f]) := by
        unfold emitted
        rw [events k p s m (appendFrames c [f]) (appendFrames c [g]) equal rfl
          (by simp [appendFrames]) rfl rfl rfl]
        simp [observeExit,appendedLive]
      rw [obs] at right
      refine mode.step (pending c f _ left) (pending c g _ right) ?_
      refine suspended mode k f m c none stack ?_
      intro t fresh live top out result v
      obtain ⟨l,h⟩ := Prod.mk.inj whereAt
      rw [l,h] at result ⊢
      rw [stored,mem] at result
      have kept := fresh.trans (valid.trans env)
      exact next t (restored r kept live top) kept _ result v

/-- Both a declined call and a resumed child preserve the caller's execution environment. -/
theorem messageWithEnv {J : Machine → Machine → Prop} (mode : Scoped.Matching d J)
    (k : Message) (r : Ready src s) (m : ByteArray)
    (read : ∀ p : Params, p.views vs → MachineState.readPadded s.memory p.i.toNat p.n.toNat =
      MachineState.readPadded m p.i.toNat p.n.toNat)
    (resume : ∀ p : Params, p.views vs → RespondWithEnv J src x a b s m p) :
    J (machine s x a (.args (.prim k.name []) vs.reverse []))
      (machine (changeMemory s m) x b (.args (.prim k.name []) vs.reverse [])) := by
  cases hit : native k.name vs s with
  | none =>
    refine mode.accept (Run.stuck r.live (ready r m).live ?_)
    rw [step_live r.live,enter k,List.reverse_reverse,hit]
    rfl
  | some out =>
    obtain ⟨p,views,norm⟩ := normalize k hit
    exact pair mode p r m norm (read p views) (resume p views)

theorem message {J : Machine → Machine → Prop} (mode : Scoped.Matching d J)
    (k : Message) (r : Ready src s) (m : ByteArray)
    (read : ∀ p : Params, p.views vs → MachineState.readPadded s.memory p.i.toNat p.n.toNat =
      MachineState.readPadded m p.i.toNat p.n.toNat)
    (resume : ∀ p : Params, p.views vs → Respond J src x a b s.memory m p) :
    J (machine s x a (.args (.prim k.name []) vs.reverse []))
      (machine (changeMemory s m) x b (.args (.prim k.name []) vs.reverse [])) :=
  messageWithEnv mode k r m read (fun p views t rt _ => resume p views t rt)

end Decompiler.High.Track.Transfer
