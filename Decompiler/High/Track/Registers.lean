import Decompiler.High.Track.Lockstep
import Decompiler.High.Flow.Child

/-!
The high machine stages every native operand. Only child bytecode inspects
its physical PC and stack. During child execution keep those registers
identical and allow only the saved caller's PC to differ.
-/
namespace Decompiler.High.Track
open EvmLang EvmLang.High EvmSemantics EVM Flow

namespace Registers

/-- Once the operands have been staged, only the PC can differ.
    On child entry that difference moves into the suspended frame. -/
private inductive Positioned : State → State → Prop
  | here (s : State) (pc : UInt256) (top : s.callStack = []) :
      Positioned s {s with pc}
  | child (s : State) (f : Frame) (pc : UInt256) :
      Positioned {s with callStack := [f]} {s with callStack := [{f with pc}]}

private theorem effect (s : State) (pc : UInt256) (top : s.callStack = [])
    (arity : Nat) (res : IR.EffectResult) :
    Positioned (Proof.finish s (Proof.effectFrame s arity res))
      (Proof.finish {s with pc} (Proof.effectFrame {s with pc} arity res)) := by
  cases res with
  | error => exact .here _ pc top
  | ok pair =>
    obtain ⟨w,v⟩ := pair
    exact .here _ pc.succ top

private theorem system (s : State) (pc : UInt256) (top : s.callStack = [])
    (arity : Nat) (res : Except ExecutionException IR.SystemResult) :
    Positioned (Proof.finish s (Proof.systemFrame s arity res))
      (Proof.finish {s with pc} (Proof.systemFrame {s with pc} arity res)) := by
  cases res with
  | error => exact .here _ pc top
  | ok out =>
    cases out with
    | bind => exact .here _ pc.succ top
    | halt => exact .here _ pc top
    | invoke w req =>
      let t := req.launch {s with toSharedState := w} (s.stack.drop arity)
      change Positioned t _
      cases s
      simp only at top
      subst_vars
      cases req <;> exact .child t t.callStack.head! (pc+1)

private theorem memory (s : State) (pc : UInt256) (top : s.callStack = [])
    (op : Operation.StackMemFlowOps) (fee : Nat) (paid : fee ≤ s.gasAvailable)
    (plain : op ≠ .JUMP) (branch : op ≠ .JUMPI) (hidden : op ≠ .PC) :
    Positioned (Proof.finish s (stepF.stackMemFlow s (s.consumeGas fee paid) op))
      (Proof.finish {s with pc}
        (stepF.stackMemFlow {s with pc} (({s with pc} : State).consumeGas fee paid) op)) := by
  have same (w z : IR.World) (xs : List UInt256) :
      IR.memoryStorage op pc w z xs = IR.memoryStorage op s.pc w z xs := by
    cases op <;> try contradiction
    all_goals rcases xs with _ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩ <;> rfl
  rw [← Proof.memory_eq _ _ _ _ plain branch,← Proof.memory_eq _ _ _ _ plain branch]
  simp only [same]
  exact effect s pc top _ _

/-- The native evaluator accepts only these handlers. In particular its
    stack and memory operations exclude PC and both jumps. -/
private def handles : Operation → Bool
  | .Env .CALLDATACOPY | .Env .CODECOPY | .Env .EXTCODECOPY | .Env .RETURNDATACOPY
  | .System .RETURN | .System .REVERT => false
  | .Env _ | .Block _ | .Log _ | .System _
  | .SLOAD | .SSTORE | .TLOAD | .TSTORE | .GAS => true
  | _ => false

private theorem paidOp (op : Operation) (s : State)
    (paid : Gas.baseCost s.fork op ≤ s.gasAvailable) :
    applyOperation op s =
      if handles op then Proof.finish s (callOperation op s (s.consumeGas _ paid) none)
      else {s with halt := .Exception .InvalidInstruction} := by
  simp only [applyOperation,dite_eq_left paid]
  cases op <;> try rfl
  case' Env e => cases e
  case' StackMemFlow o => cases o
  case' System k => cases k
  all_goals try rfl
  all_goals dsimp only [handles,callOperation,ite_true]
  all_goals split <;> rename_i hit <;> rw [hit] <;> rfl

private theorem operation (op : Operation) (s : State) (pc : UInt256) (top : s.callStack = []) :
    Positioned (applyOperation op s) (applyOperation op {s with pc}) := by
  by_cases paid : Gas.baseCost s.fork op ≤ s.gasAvailable
  · rw [paidOp op s paid,paidOp op {s with pc} paid]
    by_cases ok : handles op = true
    · rw [ite_eq_left ok,ite_eq_left ok]
      cases op <;> try contradiction
      case Env e =>
        simp only [callOperation,← Proof.env_eq]
        exact effect s pc top _ _
      case Block b =>
        simp only [callOperation,← Proof.context_eq]
        exact effect s pc top _ _
      case StackMemFlow o =>
        exact memory s pc top o _ paid (by rintro rfl; contradiction)
          (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      case Log l =>
        simp only [callOperation,← Proof.log_eq]
        exact effect s pc top _ _
      case System k =>
        simp only [callOperation,← Proof.system_eq]
        exact system s pc top _ _
    · rw [ite_eq_right ok,ite_eq_right ok]
      exact .here _ pc top
  · simp only [applyOperation,dite_eq_right paid]
    exact .here _ pc top

open private EvmLang.High.stage EvmLang.High.unstage EvmLang.High.invoke from EvmLang.Native

private inductive Answers : Option NativeResult → Option NativeResult → Prop
  | none : Answers none none
  | here {s : State} {vs es} (pc : UInt256) (ws : List UInt256) (top : s.callStack = []) :
      Answers (some (s,vs,es)) (some (raw s pc ws,vs,es))
  | child (s : State) (f : Frame) (pc : UInt256) (es : List Event) :
      Answers (some (appendFrames s [f],[],es))
        (some (appendFrames s [{f with pc}],[],es))

private theorem Answers.bind {α : Type} {v : Option α} {f g : α → Option NativeResult}
    (paired : ∀ a, Answers (f a) (g a)) : Answers (v >>= f) (v >>= g) := by
  cases v with
  | none => exact .none
  | some a => exact paired a

private theorem collected (op : Operation) (es : List Event) (s : State)
    (pc : UInt256) (top : s.callStack = []) :
    Answers (collect op s es) (collect op {s with pc} es) := by
  simp only [collect,show ({s with pc} : State).isRunning = s.isRunning from rfl]
  split
  · split <;> first
      | exact .none
      | exact .here pc [] top
      | (apply Answers.bind; intro _; exact .here pc [] top)
  · exact .here pc s.stack top

private theorem observed (op : Operation) (s : State) (pc : UInt256)
    {t u : State} (same : Positioned t u) :
    operationEvents op s t ++ observeExit t =
      operationEvents op {s with pc} u ++ observeExit u := by
  cases same <;> cases op <;> try rfl
  all_goals rename_i k; cases k <;> rfl

private theorem restore (s : State) (pc : UInt256) (ws : List UInt256)
    (scratch : Bool) {t u : State} (same : Positioned t u) :
    Positioned (if scratch then EvmLang.High.unstage s t else t)
      (if scratch then EvmLang.High.unstage (raw s pc ws) u else u) := by
  cases scratch with
  | false => exact same
  | true =>
    cases same with
    | here t p empty =>
      simp only [ite_true,EvmLang.High.unstage,empty]
      exact .here _ p rfl
    | child t f p =>
      exact .child t {f with memory := s.memory, activeWords := s.activeWords} p

private theorem result (op : Operation) (s : State) (pc : UInt256)
    {t u : State} (same : Positioned t u) :
    Answers (collect op t (operationEvents op s t ++ observeExit t))
      (collect op u (operationEvents op {s with pc} u ++ observeExit u)) := by
  rw [← observed op s pc same]
  cases same with
  | here t p empty => exact collected _ _ t p empty
  | child t f p =>
    exact .child {t with callStack := []} f p _

private theorem staged (s : State) (pc : UInt256) (ws : List UInt256)
    (args : List Scalar) (op : Operation) {t : State} {b : Bool}
    (hit : EvmLang.High.stage s args op = some (t,b)) :
    EvmLang.High.stage (raw s pc ws) args op = some ({t with pc},b) ∧
      t.callStack = s.callStack := by
  unfold EvmLang.High.stage at hit ⊢
  simp only [bind,Option.bind_eq_some_iff] at hit ⊢
  obtain ⟨a,h,tail⟩ := hit
  refine ⟨⟨a,h,?_⟩,?_⟩ <;> split at tail <;> cases tail <;> rfl

private theorem invoked (s : State) (pc : UInt256) (ws : List UInt256)
    (top : s.callStack = []) (name : String) (args : List Scalar) :
    Answers (EvmLang.High.invoke name args s) (EvmLang.High.invoke name args (raw s pc ws)) := by
  unfold EvmLang.High.invoke
  apply Answers.bind
  intro op
  apply Answers.bind
  intro _
  cases h : EvmLang.High.stage s args op with
  | none =>
    cases other : EvmLang.High.stage (raw s pc ws) args op with
    | none => exact .none
    | some pair =>
      obtain ⟨t,b⟩ := pair
      have eq := (staged _ s.pc s.stack _ _ other).1
      change EvmLang.High.stage s args op = _ at eq
      rw [h] at eq
      contradiction
  | some pair =>
    obtain ⟨t,b⟩ := pair
    obtain ⟨step,empty⟩ := staged _ pc ws _ _ h
    rw [step]
    exact result op t pc (restore s pc ws b (operation op t pc (empty.trans top)))

private theorem nativeAt (s : State) (pc : UInt256) (ws : List UInt256)
    (top : s.callStack = []) (name : String) (args : List Scalar) :
    Answers (native name args s) (native name args (raw s pc ws)) := by
  unfold native
  split <;> repeat' first
    | exact invoked s pc ws top _ _
    | exact .here pc ws top
    | (apply Answers.bind; intro _)

open private Decompiler.High.Flow.halted_next from Decompiler.High.Flow.Child

/-- On return the PC is restored from the bottom frame. The child status,
    returned bytes, refund and word pushed onto its caller's stack agree. -/
private theorem resumed (s : State) (f : Frame) (pc : UInt256)
    (ended : s.isRunning = false) (empty : s.callStack = []) :
    let a := appendFrames s [f]
    let b := appendFrames s [{f with pc}]
    let t := Osaka.next a
    let u := Osaka.next b
    t.callStack = [] ∧ u = {t with pc} ∧ observe a t = observe b u := by
  dsimp only
  rw [Decompiler.High.Flow.halted_next _ _ ended empty,
      Decompiler.High.Flow.halted_next _ _ ended empty]
  have frame (g : Frame) : (appendFrames s [g]).callStack = [g] := by
    simp [appendFrames,empty]
  have done (g : Frame) : (appendFrames s [g]).isRunning = false := ended
  simp only [observe,done,Bool.false_eq_true,ite_false,frame]
  cases h : s.halt with
  | Running => simp [State.isRunning,h] at ended
  | Success | Returned | Reverted | Exception =>
    cases k : f.createAddr <;>
      simp only [State.resumeByHalt,h,k] <;> try exact ⟨rfl,rfl,rfl⟩
    all_goals simp only [State.resumeCreateSuccess]; repeat' split
    all_goals exact ⟨rfl,rfl,rfl⟩

private theorem childResult (op : Operation) (s : State) (f : Frame) (pc : UInt256) :
    let a := appendFrames s [f]
    let b := appendFrames s [{f with pc}]
    Answers (collect op (Osaka.next a) (observe a (Osaka.next a)))
      (collect op (Osaka.next b) (observe b (Osaka.next b))) := by
  dsimp only
  cases live : s.isDone with
  | false =>
    rw [next_append _ _ live,next_append _ _ live,observe_append _ _ _ _ live]
    have keep (g : Frame) (es : List Event) :
        collect op (appendFrames (Osaka.next s) [g]) es =
          some (appendFrames (Osaka.next s) [g],[],es) := by
      simp [collect,appendFrames]
    rw [keep,keep]
    exact .child _ _ _ _
  | true =>
    have ended : s.isRunning = false ∧ s.callStack = [] := by
      simpa [State.isDone,State.isHalted] using live
    obtain ⟨top,returned,events⟩ := resumed s f pc ended.1 ended.2
    rw [← events,returned]
    exact collected _ _ _ _ top

private theorem nestedAt (s : State) (f : Frame) (pc : UInt256) (name : String) :
    Answers (nested name (appendFrames s [f])) (nested name (appendFrames s [{f with pc}])) := by
  have frame (g : Frame) : (appendFrames s [g]).callStack.isEmpty = false := by
    simp [appendFrames]
  simp only [nested,frame]
  apply Answers.bind
  intro _
  apply Answers.bind
  intro op
  split <;> first | exact .none | exact childResult _ s f pc

/-- At a structured program point the staged operands are dead. Only a
    child executes bytecode, and its active PC and stack must agree. -/
private inductive Related : Machine → Machine → Prop
  | here {s : State} {x ks c} (pc : UInt256) (ws : List UInt256) (top : s.callStack = []) :
      Related (machine s x ks c) (machine (raw s pc ws) x ks c)
  | child {x ks name} (s : State) (f : Frame) (pc : UInt256) :
      Related (machine (appendFrames s [f]) x ks (.child name))
        (machine (appendFrames s [{f with pc}]) x ks (.child name))

private inductive Paired : Transition → Transition → Prop
  | none : Paired none none
  | step {m n es} (h : Related m n) : Paired (some (m,es)) (some (n,es))

private theorem Paired.bind {α : Type} {v : Option α} {f g : α → Transition}
    (paired : ∀ a, Paired (f a) (g a)) : Paired (v >>= f) (v >>= g) := by
  cases v with
  | none => exact .none
  | some a => exact paired a

private theorem Answers.after {a b} (same : Answers a b) (s t : State) (x ks c name) :
    Paired (afterNative (machine s x ks c) name a) (afterNative (machine t x ks c) name b) := by
  cases same with
  | none => exact .none
  | @here u vs es p ws empty =>
    have other : (raw u p ws).callStack = [] := empty
    simp [afterNative,empty,other]
    exact .step (.here p ws empty)
  | child z f p =>
    simp [afterNative,appendFrames]
    exact .step (.child z f p)

open private EvmLang.High.contextual from EvmLang.Resources

private theorem charged (s : State) (pc : UInt256) (ws : List UInt256) (x : Locals) (fee : Fee)
    {t : State} (hit : charge x s fee = some t) :
    charge x (raw s pc ws) fee = some (raw t pc ws) ∧ t.callStack = s.callStack := by
  have paid (c w : Nat) : pay (raw s pc ws) c w = raw (pay s c w) pc ws ∧
      (pay s c w).callStack = s.callStack := by
    by_cases h : c ≤ s.gasAvailable <;> simp [pay,raw,h]
  unfold charge at hit ⊢
  have words : (raw s pc ws).activeWords = s.activeWords := rfl
  rw [words]
  cases q : fee.quote x s.activeWords.toNat with
  | some bill =>
    obtain ⟨cost,size⟩ := bill
    rw [q] at hit
    cases hit
    exact ⟨congrArg some (paid cost size).1,(paid cost size).2⟩
  | none =>
    simp only [q] at hit
    cases fee <;> try contradiction
    case returnRange base dst source n rate =>
      cases off : source.resolve x <;> simp [EvmLang.High.contextual,off,words] at hit ⊢
      cases size : n.resolve x <;> simp [size] at hit ⊢
      cases quoted : (Fee.memory base dst n rate).quote x s.activeWords.toNat <;>
        simp [quoted] at hit ⊢
      split at hit <;> rename_i bounds <;> cases hit
      · erw [ite_eq_left bounds]; exact ⟨rfl,rfl⟩
      · erw [ite_eq_right bounds,Option.some.injEq]; exact paid _ _
    case accountRange base owner dst n rate =>
      cases a : owner.resolve x <;> simp [EvmLang.High.contextual,a,words] at hit ⊢
      cases quoted : (Fee.memory base dst n rate).quote x s.activeWords.toNat <;>
        simp [quoted] at hit ⊢
      subst t
      exact paid _ _

variable (d : Document) (s : State) (pc : UInt256) (ws : List UInt256)
  (x : Locals) (ks : List Kont)

private theorem metering (top : s.callStack = []) (f : Fee) (fs : List Fee) (body : EvmLang.High.Expr) :
    Paired (transition d (machine s x ks (.eval (.meter (f::fs) body))))
      (transition d (machine (raw s pc ws) x ks (.eval (.meter (f::fs) body)))) := by
  let go := fun (t : State) => do
    let u ← charge x t f
    some (machine u x ks (.eval (.meter fs body)),observeExit u)
  change Paired (go s) (go (raw s pc ws))
  unfold go
  cases h : charge x s f with
  | none =>
    cases other : charge x (raw s pc ws) f with
    | none => exact .none
    | some t =>
      have eq := (charged _ s.pc s.stack _ _ other).1
      change charge x s f = _ at eq
      rw [h] at eq
      contradiction
  | some t =>
    obtain ⟨other,empty⟩ := charged _ pc ws _ _ h
    rw [other]
    exact .step (.here pc ws (empty.trans top))

open private EvmLang.High.deliver EvmLang.High.applyTarget from EvmLang.Machine

private theorem beginAt (top : s.callStack = []) (e : EvmLang.High.Expr) :
    Paired (transition d (machine s x ks (.eval e)))
      (transition d (machine (raw s pc ws) x ks (.eval e))) := by
  cases e <;> try exact .step (.here pc ws top)
  case var =>
    apply Paired.bind
    intro _
    exact .step (.here pc ws top)
  case meter fs body =>
    cases fs with
    | nil => exact .step (.here pc ws top)
    | cons f rest => exact metering d s pc ws x ks top f rest body

private theorem deliverAt (top : s.callStack = []) (k : Kont) (vs : List Scalar) :
    Paired (EvmLang.High.deliver (machine s x ks (.values vs)) k vs)
      (EvmLang.High.deliver (machine (raw s pc ws) x ks (.values vs)) k vs) := by
  cases k <;> simp only [EvmLang.High.deliver,machine]
  all_goals repeat' first
    | exact .none
    | exact .step (.here pc ws (by exact top))
    | (apply Paired.bind; intro _)
    | split

private theorem targetAt (top : s.callStack = []) (t : Target) (rev : List Scalar) :
    Paired (transition d (machine s x ks (.args t rev [])))
      (transition d (machine (raw s pc ws) x ks (.args t rev []))) := by
  cases t with
  | tuple => exact .step (.here pc ws top)
  | fn =>
    apply Paired.bind
    intro _
    apply Paired.bind
    intro _
    exact .step (.here pc ws top)
  | prim name fields =>
    simp only [transition,EvmLang.High.applyTarget,machine]
    split
    · apply Paired.bind
      intro _
      exact .step (.here pc ws top)
    · apply Paired.bind
      intro _
      exact (nativeAt s pc ws top name rev.reverse).after s (raw s pc ws) x ks _ name

private theorem startAt (top : s.callStack = []) (body : EvmLang.High.Expr) :
    Paired (transition d (machine s x ks (.start body)))
      (transition d (machine (raw s pc ws) x ks (.start body))) := by
  have same : precompileActive (raw s pc ws) = precompileActive s := rfl
  simp only [transition,machine,same]
  split
  · rename_i active
    simp only [dispatchPrecompile,dite_eq_left active,dite_eq_left (same.trans active)]
    simp only [raw]
    cases Precompile.runWithConfig s.executionEnv.precompileConfig s.fork
        s.executionEnv.codeAddr s.executionEnv.calldata s.gasAvailable active <;>
      exact .step (.here pc ws (by exact top))
  · exact .step (.here pc ws top)

private theorem transitionAt (top : s.callStack = []) (c : Control) :
    Paired (transition d (machine s x ks c)) (transition d (machine (raw s pc ws) x ks c)) := by
  cases c with
  | start body => exact startAt d s pc ws x ks top body
  | eval e => exact beginAt d s pc ws x ks top e
  | values vs =>
    cases ks with
    | nil => exact .none
    | cons k rest => exact deliverAt s pc ws x rest top k vs
  | args t rev es =>
    cases es with
    | nil => exact targetAt d s pc ws x ks top t rev
    | cons => exact .step (.here pc ws top)
  | runLoop mode =>
    cases mode with
    | repeatBody => exact .step (.here pc ws top)
    | range =>
      simp only [transition,machine]
      split <;> exact .step (.here pc ws top)
  | transfer out =>
    cases ks with
    | nil => exact .none
    | cons k rest => cases k <;> first | exact .none | exact .step (.here pc ws top)
  | child name =>
    have other : (raw s pc ws).callStack = [] := top
    simp [transition,nested,top,other,guard,afterNative]
    exact .none

private theorem Related.done {m n : Machine} (h : Related m n) : m.done = n.done := by
  cases h with
  | here => rfl
  | child => exact (appendedLive _ _).trans (appendedLive _ _).symm

private theorem Related.step {m n : Machine} (h : Related m n) :
    Paired (d.step m) (d.step n) := by
  unfold Document.step
  rw [h.done]
  split
  · exact .none
  cases h with
  | here p vs empty => exact transitionAt d _ p vs _ _ empty _
  | child z f p => exact (nestedAt z f p _).after _ _ _ _ _ _

private theorem Related.move {m n : Machine} (h : Related m n)
    {t es} (step : d.step m = some (t,es)) :
    ∃ u, d.step n = some (u,es) ∧ Related t u := by
  have paired := h.step d
  rw [step] at paired
  generalize d.step n = other at *
  cases paired with
  | step kept => exact ⟨_,rfl,kept⟩

/-- Replace the target's scratch registers, leaving the active control
    and all language continuations intact. A suspended parent can hide
    this difference throughout a nested execution. -/
theorem replace {m : Machine} {s : State} {x ks c}
    (run : Run d m (machine s x ks c)) (top : s.callStack = []) (pc : UInt256) (vs : List UInt256) :
    Run d m (machine (raw s pc vs) x ks c) :=
  run.followed (R := Related) (fun _ _ h => ⟨h.done,fun _ _ => h.move d⟩) (.here pc vs top)

end Registers
end Decompiler.High.Track
