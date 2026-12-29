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

def feeOperand : Expr → Expr
  | .bind _ _ value _ | .seq value _ => value
  | other => other

def feeStack (body : Expr) (ks : List Kont) : List Kont :=
  match body with
  | .bind _ names _ next => .bind names next::ks
  | .seq _ next => .next next::ks
  | _ => ks

/-- Group adjacent checkpoints, never their costs. The machine still
    evaluates each price in the state left by the preceding payment.
    A bounded list keeps single attributes well inside the codec limit. -/
private def pending : Expr → List Fee × Expr
  | .meter fs e => if (fs.drop 127).isEmpty then (fs,e) else ([],.meter fs e)
  | e => ([],e)

def prependFee (fee : Fee) (e : Expr) :=
  let p := pending e
  Expr.meter (fee::p.1) p.2

def afterFirst (e : Expr) :=
  let p := pending e
  Expr.meter p.1 p.2

def meterFirst (fee : Fee) : Expr → Expr
  | .bind writable names v next => .bind writable names (prependFee fee v) next
  | .seq v next => .seq (prependFee fee v) next
  | other => prependFee fee other

theorem enterFee {d src s env ks} (ready : Ready src s) (fee : Fee) (e : Expr) :
    Silent d (machine s env ks (.eval (meterFirst fee e)))
      (machine s env (feeStack e ks) (.eval (prependFee fee (feeOperand e)))) := by
  cases e <;> first | exact ⟨0,Steps.nil _⟩ | exact Silent.one (liveStep ready rfl)

/-- Paying the first checkpoint has exactly the same result in a group.
    On failure the machine halts before any remaining charge is tried. -/
theorem firstStep {d src s env ks f e t es} (ready : Ready src s)
    (one : Document.step d (machine s env ks (.eval (.meter [f] e))) =
      some (machine t env ks (.eval (.meter [] e)),es)) :
    d.step (machine s env ks (.eval (prependFee f e))) =
      some (machine t env ks (.eval (afterFirst e)),es) := by
  have notDone : (machine s env ks (.eval (.meter [f] e))).done = false := ready.live
  rw [Document.step,ite_eq_right (Bool.eq_false_iff.mp notDone)] at one
  change (do let v ← charge env s f
             some (machine v env ks (.eval (.meter [] e)),observeExit v)) = _ at one
  cases paid : charge env s f with
  | none => simp [paid] at one
  | some v =>
    rw [paid] at one
    cases Option.some.inj one
    apply liveStep ready
    change (do let w ← charge env s f
               some (machine w env ks (.eval (afterFirst e)),observeExit w)) = _
    rw [paid]; rfl

private theorem noEvalCut {src port d} (sc : Scope src port d) {x s env ks e} :
    ¬sc.cut x (machine s env ks (.eval e)) := by
  intro h
  obtain ⟨_,impossible⟩ := sc.values _ _ h
  contradiction

private theorem dropStep {d : Document} {a b z n es}
    (step : d.step a = some (b,[])) (steps : Steps (language d) (n+1) a es z) :
    Steps (language d) n b es z := by
  cases steps with
  | cons first tail =>
    cases Option.some.inj (step.symm.trans first)
    exact tail

/-- The binding/sequence entry can already have been taken before the
    charge. Remove that single silent step without allowing a zero-length
    simulation segment. If it was the whole segment, use the next segment
    or the remaining nonempty path to a port. -/
private theorem entered {src port d x s env ks e next body} (r : Ready src s)
    (sc : Scope src port d) (live : State.isDone x = false)
    (enter : Document.step d (machine s env ks (.eval e)) =
      some (machine s env next (.eval body),[]))
    (ok : Open d sc.cut x (machine s env ks (.eval e))) :
    Open d sc.cut x (machine s env next (.eval body)) := by
  rcases Open.aligned _ _ ok with (⟨n,z,path,arrived⟩|done)|⟨events,u,v,lo,⟨n,hi⟩,rest⟩
  · cases n with
    | zero => cases path; exact (noEvalCut sc arrived).elim
    | succ n => exact Open.boundary ⟨n,z,dropStep enter path,arrived⟩
  · exact (Bool.false_ne_true (live.symm.trans done.1)).elim
  · have path := dropStep enter hi
    cases n with
    | succ n => exact Open.join lo ⟨n,path⟩ rest
    | zero =>
      cases path
      rcases Open.aligned _ _ rest with (⟨m,z,admin,hit⟩|ended)|⟨es,y,b,⟨k,l⟩,h,more⟩
      · cases m with
        | zero => cases admin; exact (noEvalCut sc hit).elim
        | succ m => exact Open.join lo ⟨m,admin⟩ (Open.boundary ⟨0,z,.nil _,hit⟩)
      · exact (Bool.false_ne_true (r.live.symm.trans ended.2)).elim
      · obtain ⟨n,steps⟩ := lo
        exact Open.join ⟨k+1+n,by simpa only [Nat.add_succ,List.nil_append] using steps.append l⟩ h more

private theorem afterFirst_eq (e : Expr) :
    afterFirst e = e ∨ afterFirst e = .meter [] e := by
  cases e <;> first | exact Or.inr rfl | skip
  case meter fs e =>
    simp only [afterFirst,pending]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem resumeFirst {d src s env ks} (r : Ready src s) (e : Expr) :
    Silent d (machine s env ks (.eval (afterFirst e))) (machine s env ks (.eval e)) := by
  rcases afterFirst_eq e with same | empty
  · rw [same]; exact ⟨0,.nil _⟩
  · rw [empty]; exact Silent.one (afterFee r)

theorem resumeFee {d src port s env ks x} (ready : Ready src s) (sc : Scope src port d)
    (lowLive : State.isDone x = false) (e : Expr)
    (body : Open d sc.cut x (machine s env ks (.eval e))) :
    Open d sc.cut x (machine s env (feeStack e ks) (.eval (afterFirst (feeOperand e)))) := by
  have rest : Open d sc.cut x (machine s env (feeStack e ks) (.eval (feeOperand e))) := by
    cases e <;> first | exact body | exact entered ready sc lowLive (liveStep ready rfl) body
  rcases afterFirst_eq (feeOperand e) with same | empty
  · rw [same]; exact rest
  · rw [empty]; exact Open.before lowLive (afterFee ready) rest

/-- Pay an instruction with the concrete frame in scope. The continuation
    may use a fact established by an earlier read of the same message. -/
theorem enterWireAt {src pc next op imm port d s env ks} {vs : List UInt256}
    (site : Valid src pc op imm)
    (cap : vs.length+op.pushArity ≤ 1024+op.popArity)
    (quiet : ∀ x y, operationEvents op x y = [])
    (mem : ByteArray) (r : Ready src s) (sc : Scope src port d) (body : Expr)
    (execute : ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable, ∃ ws,
      let lo := raw {s with memory := mem} pc vs
      let t := deduct s (Gas.baseCost .Osaka op)
      callOperation op lo (lo.consumeGas _ h) imm = .ok (raw {t with memory := mem} next ws) ∧
        Open d sc.cut (raw {t with memory := mem} next ws) (machine t env ks (.eval body))) :
    Open d sc.cut (raw {s with memory := mem} pc vs)
      (machine s env ks (.eval (meterFirst (.fixed (Gas.baseCost .Osaka op)) body))) := by
    let cost := Gas.baseCost .Osaka op
    let lowState := {s with memory := mem}
    have rd : Ready src lowState := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
    let lo := raw lowState pc vs
    have fits : vs.length+op.pushArity ≤ 1024+op.popArity := cap
    have srcStep := instruction rd site fits
    have enter := enterFee (d := d) (env := env) (ks := ks) r (.fixed cost) body
    have high := firstStep r (feeStep (d := d) (env := env) (ks := feeStack body ks) r cost (feeOperand body))
    by_cases enough : cost ≤ s.gasAvailable
    · obtain ⟨ws,act,resume⟩ := execute enough
      let s' := deduct s cost
      have live : Ready src s' := r.deduct cost
      have low : Osaka.next lo = raw (deduct lowState cost) next ws := by
        apply srcStep.trans
        simp only [runOp,dite_eq_left (show Gas.baseCost .Osaka op ≤ (raw lowState pc vs).gasAvailable from enough)]
        rw [act]; rfl
      have head := lowStep rd low
      simp only [instructionEvents rd site,quiet,observeLive ((rd.deduct cost).raw next ws)] at head
      rw [ite_eq_left enough,observeLive (r.deduct cost)] at high
      exact Open.join ⟨0,Steps.one head⟩ (enter.finish ⟨0,Steps.one high⟩)
        (resumeFee live sc ((rd.deduct cost).raw next ws).live body resume)
    · have low : Osaka.next lo = fault lo := by
        apply srcStep.trans
        simp only [runOp,dite_eq_right (show ¬ Gas.baseCost .Osaka op ≤ (raw lowState pc vs).gasAvailable from enough)]
        rfl
      have head := lowStep rd low
      rw [instructionEvents rd site,quiet,List.nil_append,rawFault] at head
      rw [ite_eq_right enough] at high
      exact Open.join ⟨0,Steps.one head⟩ (enter.finish ⟨0,Steps.one high⟩) (Open.done (r.raw pc vs).faultDone r.faultDone)

theorem enterWiring {src pc slots next after op imm port}
    (site : Valid src pc op imm)
    (cap : slots.length+op.pushArity ≤ 1024+op.popArity)
    (quiet : ∀ x y, operationEvents op x y = [])
    (execute : ∀ s env vs, Ready src s → arguments env slots = some vs →
      ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable, ∃ ws,
        arguments env after = some ws ∧
        callOperation op (raw s pc vs) ((raw s pc vs).consumeGas _ h) imm =
          .ok (raw (deduct s (Gas.baseCost .Osaka op)) next ws))
    {d s env ks vs aliases} (mem : ByteArray) (r : Ready src s) (vals : arguments aliases slots = some vs)
    (sc : Scope src port d) (body : Expr)
    (tail : ∀ ws, arguments aliases after = some ws →
      let t := deduct s (Gas.baseCost .Osaka op)
      Open d sc.cut (raw {t with memory := mem} next ws) (machine t env ks (.eval body))) :
    Open d sc.cut (raw {s with memory := mem} pc vs)
      (machine s env ks (.eval (meterFirst (.fixed (Gas.baseCost .Osaka op)) body))) := by
  apply enterWireAt (next := next) site (argLength vals ▸ cap) quiet mem r sc body
  intro enough
  have rd : Ready src {s with memory := mem} := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
  obtain ⟨ws,eq,act⟩ := execute _ aliases vs rd vals enough
  exact ⟨ws,act,tail ws eq⟩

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
  body := meterFirst (.fixed (Gas.baseCost .Osaka op)) tail.body
  closes := by
    intro d s env ks vs r vals sc inside
    exact enterWiring site cap quiet execute s.memory r vals sc tail.body (fun ws eq =>
      tail.closes d _ env ks ws (r.deduct _) eq sc inside)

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
