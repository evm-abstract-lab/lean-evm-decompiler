import Decompiler.High.Flow.Steps

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Imm)
open Dispatcher (Valid)

theorem argLength {env args words} (ok : arguments env args = some words) : words.length = args.length := by
  induction args generalizing words with
  | nil => cases ok; rfl
  | cons a rest ih =>
    cases av : a.word env with
    | none => simp [arguments,List.mapM_cons,av] at ok
    | some v =>
      cases xs : arguments env rest with
      | none => simp [arguments,List.mapM_cons,av,show rest.mapM (Arg.word env) = none from xs] at ok
      | some tail =>
        have same : v::tail = words := by
          simpa [arguments,List.mapM_cons,av,show rest.mapM (Arg.word env) = some tail from xs] using ok
        subst words
        simp [ih xs]

theorem observeLive {src s} (r : Ready src s) : observeExit s = [] := by simp [observeExit,r.live]

theorem lowStep {src s pc vs t} (r : Ready src s) (step : Osaka.next (raw s pc vs) = t) :
    (reference.step (raw s pc vs)) = some (t,observe (raw s pc vs) t) := by
  simp [reference,(r.raw pc vs).live,step]

theorem Ready.faultDone {src s} (r : Ready src s) : (fault s).isDone = true := by
  simp [fault,State.isDone,State.isHalted,State.isRunning,r.top]

private theorem rawFault {s pc vs} :
    observeExit (fault (raw s pc vs)) = observeExit (fault s) := rfl

/-- Put a source checkpoint on the first evaluated operand of a lexical
    statement. Entering a binding or sequence is a silent machine step. -/
def meterInOperand : Expr → Bool
  | .bind .. | .seq .. => true
  | _ => false

private def feeOperand : Expr → Expr
  | .bind _ _ value _ | .seq value _ => value
  | other => other

private def feeStack (body : Expr) (ks : List Kont) : List Kont :=
  match body with
  | .bind _ names _ next => .bind names next::ks
  | .seq _ next => .next next::ks
  | _ => ks

private def metered (cost : Nat) : Expr → Expr
  | .bind writable names v next => .bind writable names (.meter [.fixed cost] v) next
  | .seq v next => .seq (.meter [.fixed cost] v) next
  | other => .meter [.fixed cost] other

private theorem enterFee {d src s env ks} (ready : Ready src s) (cost : Nat) (e : Expr) :
    Silent d (machine s env ks (.eval (metered cost e)))
      (machine s env (feeStack e ks) (.eval (.meter [.fixed cost] (feeOperand e)))) := by
  cases e <;> first | exact ⟨0,Steps.nil _⟩ | exact Silent.one (liveStep ready rfl)

private theorem sameFirst {d : Document} {a b z endAt n es}
    (before : d.step a = some (z,[])) (after : d.step b = some (z,[]))
    (steps : Steps (language d) (n+1) a es endAt) :
    Steps (language d) (n+1) b es endAt := by
  cases steps with
  | cons first tail =>
    cases (Option.some.inj (before.symm.trans first))
    exact Steps.cons after tail

private theorem replaceFirst {d : Document} {cut x a b z} (live : State.isDone x = false)
    (atValue : ¬cut x a) (before : d.step a = some (z,[])) (after : d.step b = some (z,[]))
    (body : Open d cut x a) : Open d cut x b := by
  rcases Open.aligned x a body with (⟨n,endAt,steps,arrived⟩|done)|⟨es,u,v,l,⟨n,r⟩,more⟩
  · cases n with
    | zero => cases steps; exact (atValue arrived).elim
    | succ k => exact Open.boundary ⟨k+1,endAt,sameFirst before after steps,arrived⟩
  · simp_all
  · exact Open.join l ⟨n,sameFirst before after r⟩ more

private theorem resumeFee {d src port s env ks x} (ready : Ready src s) (sc : Scope src port d)
    (lowLive : State.isDone x = false) (e : Expr)
    (body : Open d sc.cut x (machine s env ks (.eval e))) :
    Open d sc.cut x (machine s env (feeStack e ks) (.eval (.meter [] (feeOperand e)))) := by
  have initial : ¬sc.cut x (machine s env ks (.eval e)) := by
    intro h
    obtain ⟨_,impossible⟩ := sc.values _ _ h
    contradiction
  cases e <;> first
    | exact Open.before lowLive (afterFee ready) body
    | exact replaceFirst lowLive initial (liveStep ready rfl) (afterFee ready) body

/-- Wiring is paid at the source checkpoint even when its only visible
    effect is an alias or a statically resolved control transfer. -/
def wiring {src pc slots next after op imm port}
    (site : Valid src pc op imm)
    (cap : slots.length+op.pushArity ≤ 1024+op.popArity)
    (quiet : ∀ x y, operationEvents op x y = [])
    (execute : ∀ s env vs, Ready src s → arguments env slots = some vs →
      ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable, ∃ ws,
        arguments env after = some ws ∧
        callOperation op (raw s pc vs) ((raw s pc vs).consumeGas _ h) imm =
          .ok (raw (deduct s (Gas.baseCost .Osaka op)) next ws))
    (tail : Region src next after port) : Region src pc slots port where
  body := metered (Gas.baseCost .Osaka op) tail.body
  closes := by
    intro d s env ks vs r vals sc inside
    let cost := Gas.baseCost .Osaka op
    let lo := raw s pc vs
    have fits : vs.length+op.pushArity ≤ 1024+op.popArity := argLength vals ▸ cap
    have srcStep := instruction r site fits
    have enter := enterFee (d := d) (env := env) (ks := ks) r cost tail.body
    have high := feeStep (d := d) (env := env) (ks := feeStack tail.body ks) r cost (feeOperand tail.body)
    by_cases enough : cost ≤ s.gasAvailable
    · obtain ⟨ws,eq,act⟩ := execute s env vs r vals enough
      let s' := deduct s cost
      have live : Ready src s' := r.deduct cost
      have low : Osaka.next lo = raw s' next ws := by
        apply srcStep.trans
        simp only [runOp,dif_pos (show Gas.baseCost .Osaka op ≤ (raw s pc vs).gasAvailable from enough)]
        rw [act]; rfl
      have head := lowStep r low
      simp only [instructionEvents r site,quiet,observeLive (live.raw next ws)] at head
      dsimp only at high
      rw [if_pos enough,observeLive (r.deduct cost)] at high
      exact Open.join ⟨0,Steps.one head⟩ (enter.finish ⟨0,Steps.one high⟩)
        (resumeFee live sc (live.raw next ws).live tail.body (tail.closes d s' env ks ws live eq sc inside))
    · have low : Osaka.next lo = fault lo := by
        apply srcStep.trans
        simp only [runOp,dif_neg (show ¬ Gas.baseCost .Osaka op ≤ (raw s pc vs).gasAvailable from enough)]
        rfl
      have head := lowStep r low
      rw [instructionEvents r site,quiet,List.nil_append,rawFault] at head
      rw [if_neg enough] at high
      exact Open.join ⟨0,Steps.one head⟩ (enter.finish ⟨0,Steps.one high⟩) (Open.done (r.raw pc vs).faultDone r.faultDone)

inductive Halt where | stop | invalid

def Halt.op : Halt → Operation | .stop => .STOP | .invalid => .INVALID
def Halt.name : Halt → String | .stop => "stop" | .invalid => "invalid"

private def Halt.state (s : State) : Halt → State
  | .stop => {s with halt := .Success,hReturn := .empty}
  | .invalid => {s with halt := .Exception .InvalidInstruction}

def halt {src pc port} (how : Halt) (slots : List Arg) (site : Valid src pc how.op none)
    (cap : slots.length+how.op.pushArity ≤ 1024+how.op.popArity) : Region src pc slots port where
  body := .apply how.name [] []
  closes := by
    intro d s env ks vs r vals sc inside
    let lo := raw s pc vs
    let endLo := how.state lo
    let endHi := how.state s
    have low : Osaka.next lo = endLo := by
      apply (instruction r site (argLength vals ▸ cap)).trans
      cases how <;> rfl
    have step := lowStep r low
    rw [instructionEvents r site] at step
    have observed : operationEvents how.op lo endLo ++ observeExit endLo = observeExit endHi := by
      cases how <;> rfl
    change reference.step lo = some (endLo,operationEvents how.op lo endLo ++ observeExit endLo) at step
    rw [observed] at step
    have enter : d.step (machine s env ks (.eval (.apply how.name [] []))) =
        some (machine s env ks (.args (.prim how.name []) [] []),[]) := by apply liveStep r; cases how <;> rfl
    have finish : d.step (machine s env ks (.args (.prim how.name []) [] [])) =
        some (machine endHi env ks (.values []),observeExit endHi) := by
      apply liveStep r
      have top : endHi.callStack = [] := by cases how <;> exact r.top
      have invoke : transition d (machine s env ks (.args (.prim how.name []) [] [])) =
          afterNative (machine s env ks (.args (.prim how.name []) [] [])) how.name (native how.name [] s) := by
        cases how <;> rfl
      rw [invoke]
      have result : native how.name [] s = some (endHi,[],observeExit endHi) := by cases how <;> rfl
      rw [result]; simp [afterNative,top]
    have done : endHi.isDone = true := by
      cases how <;> simp [endHi,Halt.state,State.isDone,State.isHalted,State.isRunning,r.top]
    have loDone : endLo.isDone = true := by cases how <;> exact done
    exact Open.join (show Segment reference _ (observeExit endHi) endLo from ⟨0,Steps.one step⟩)
      (scopes enter ⟨0,Steps.one finish⟩) (Open.done loDone done)

end Decompiler.High.Flow
