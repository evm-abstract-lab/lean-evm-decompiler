import Decompiler.High.Flow.Branch
import EvmSemantics.EVM.StepComplete.Underflow
import EvmSemantics.EVM.StepComplete.Exceptions
import EvmSemantics.EVM.StepComplete.Flow

/-!
Terminal rules for exceptional transfers and the physical end of code.
A source exception preserves the gas at the beginning of the instruction,
even if its base fee was affordable. Only a successful transfer deducts it.
-/
namespace Decompiler.High.Flow.Faults
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Imm)
open Dispatcher (Valid)

private inductive Ending where
  | invalid | stop | badJump | badBranch | underflow (minimum : UInt256)

private def Ending.name : Ending → String
  | .invalid => "invalid"
  | .stop => "stop"
  | .badJump => "evm.bad_jump"
  | .badBranch => "evm.bad_branch"
  | .underflow _ => "evm.stack_underflow"

private def Ending.args : Ending → List UInt256
  | .underflow minimum => [minimum]
  | _ => []

private def Ending.body (e : Ending) : Expr :=
  .apply e.name [] ((e.args.map Arg.literal).map Arg.expr)

private def reject (s : State) (minimum : Nat) (reason : ExecutionException) : State :=
  {s with halt := .Exception (if minimum ≤ s.gasAvailable then reason else .OutOfGas)}

private def Ending.out (e : Ending) (s : State) : State :=
  match e with
  | .invalid => {s with halt := .Exception .InvalidInstruction}
  | .stop => {s with halt := .Success, hReturn := .empty}
  | .badJump => reject s 8 .BadJumpDestination
  | .badBranch => reject s 10 .BadJumpDestination
  | .underflow minimum => reject s minimum.toNat .StackUnderflow

private theorem Ending.done (e : Ending) {src s} (r : Ready src s) : (e.out s).isDone = true := by
  cases e <;> simp [out,reject,State.isDone,State.isHalted,State.isRunning,r.top]

private theorem Ending.segment (e : Ending) {d src s env ks} (r : Ready src s) :
    Segment (language d) (machine s env ks (.eval e.body)) (observeExit (e.out s))
      (machine (e.out s) env ks (.values [])) := by
  have inputs : arguments env (e.args.map Arg.literal) = some e.args := by cases e <;> rfl
  have enters : EntersPrimitive e.name := by
    intro d s env ks rev
    have typ : pureTypes e.name [] = none := by cases e <;> simp only [Ending.name] <;> decide +kernel
    let m := machine s env ks (.args (.prim e.name []) rev [])
    change (match pureTypes e.name [] with
      | some _ => do
        let out ← pureValues e.name [] rev.reverse
        some (machine s env ks (.values out),[])
      | none => afterNative m e.name (native e.name rev.reverse s)) = _
    rw [typ]
  have result : native e.name (e.args.map Scalar.uint) s = some (e.out s,[],observeExit (e.out s)) := by
    cases e <;> rfl
  have top : (e.out s).callStack = [] := by cases e <;> exact r.top
  exact (primArgs r e.name inputs).finish ⟨0,Steps.one (nativeStep r enters result top)⟩

private theorem Ending.close (e : Ending) {d cut src s env ks pc vs body} (r : Ready src s)
    (low : Osaka.next (raw s pc vs) = e.out (raw s pc vs))
    (quiet : ∀ t, observe (raw s pc vs) t = observeExit t)
    (start : Silent d (machine s env ks (.eval body)) (machine s env ks (.eval e.body))) :
    Open d cut (raw s pc vs) (machine s env ks (.eval body)) := by
  have step := lowStep r low
  have same : observeExit (e.out (raw s pc vs)) = observeExit (e.out s) := by cases e <;> rfl
  rw [quiet,same] at step
  exact Open.join ⟨0,Steps.one step⟩ (start.finish (e.segment r))
    (Open.done (e.done (r.raw pc vs)) (e.done r))

private theorem decoded {src s} (r : Ready src s) (pc vs) :
    (raw s pc vs).decoded = DecompilerBase.Formal.decode src pc.toNat := by
  change (do let (o,j) ← Decode.decodeAt s.executionEnv.code pc.toNat
             if o.availableInFork s.executionEnv.fork then some (o,j) else none) = _
  rw [r.code,r.osaka]
  rfl

private theorem quietOp {src s op imm} (r : Ready src s)
    (rd : s.decoded = some (op,imm)) (quiet : ∀ x y, operationEvents op x y = [])
    (t : State) : observe s t = observeExit t := by
  simp [observe,State.isRunning,r.running,r.inactive,State.decodedOp,rd,quiet]

private theorem finishedStep {s t : State} (step : EVM.stepF s = t) (halted : t.isRunning = false) :
    Osaka.next s = t := by
  rw [Osaka.next,step]
  unfold Osaka.padFinalPush
  cases h : s.executionEnv.code[s.pc.toNat]? <;> simp [h,halted]

/-- A byte which fails Osaka decoding, including an unavailable opcode.
    Fetches past the code end decode as STOP and cannot use this rule. -/
def unknown {src : ByteArray} {pc : UInt256} {port} (slots : List Arg)
    (missing : DecompilerBase.Formal.decode src pc.toNat = none) : Region src pc slots port where
  body := Ending.invalid.body
  closes := by
    intro d s env ks vs r _ sc _
    have a := r.raw pc vs
    have rd := (decoded r pc vs).trans missing
    have base := stepF_eq_error (stepFE_decodeNone a.running a.inactive rd)
    refine Ending.invalid.close r (finishedStep base rfl) ?_ ⟨0,.nil _⟩
    intro t
    simp [observe,State.isRunning,a.running,a.inactive,State.decodedOp,rd]

private theorem beyond {d cut src s env ks pc vs} (r : Ready src s)
    (atEnd : src.size ≤ pc.toNat) (cap : vs.length ≤ 1024) :
    Open d cut (raw s pc vs) (machine s env ks (.eval Ending.stop.body)) := by
  have a := r.raw pc vs
  have rd : (raw s pc vs).decoded = some (.STOP,none) := by
    rw [decoded r,DecompilerBase.Formal.decode,Decode.decodeAt,dite_eq_right (Nat.not_lt.mpr atEnd)]
    rfl
  have base : EVM.stepF (raw s pc vs) = Ending.stop.out (raw s pc vs) := by
    apply stepF_eq_ok
    rw [stepFE_dispatch a.running a.inactive rd cap (Nat.zero_le _)]
    rfl
  exact Ending.stop.close r (finishedStep base rfl) (quietOp a rd (fun _ _ => rfl)) ⟨0,.nil _⟩

/-- Running off the end of the code is a successful zero-cost stop. -/
def implicitStop {src : ByteArray} {pc : UInt256} {port} (slots : List Arg)
    (atEnd : src.size ≤ pc.toNat) (cap : slots.length ≤ 1024) : Region src pc slots port where
  body := Ending.stop.body
  closes := fun _ _ _ _ _ r read _ _ => beyond r atEnd (argLength read ▸ cap)

private theorem checked {src s op imm} (r : Ready src s) (rd : s.decoded = some (op,imm))
    (cap : s.stack.length + op.pushArity ≤ 1024 + op.popArity) (reason : ExecutionException)
    (failure : Gas.baseCost s.fork op ≤ s.gasAvailable →
      EVM.stepF s = {s with halt := .Exception reason}) :
    Osaka.next s = reject s (Gas.baseCost .Osaka op) reason := by
  have fork : s.fork = .Osaka := r.osaka
  unfold reject
  rw [← fork]
  split
  · rename_i paid
    exact finishedStep (failure paid) rfl
  · rename_i low
    exact finishedStep (stepF_eq_error
      (stepFE_baseOog r.running r.inactive rd cap (Nat.lt_of_not_ge low))) rfl

private theorem decodedOp {s : State} {op imm} (rd : s.decoded = some (op,imm)) :
    s.decodedOp = some op := by simp [State.decodedOp,rd]

/-- An invalid target is a fault only after the base gas check. -/
def badJump {src pc addr rest port} (site : Valid src pc .JUMP none)
    (cap : (.literal addr::rest : List Arg).length ≤ 1024+1)
    (target : Decode.isValidJumpDest src addr.toNat = false) :
    Region src pc (.literal addr::rest) port where
  body := Ending.badJump.body
  closes := by
    intro d s env ks vs r vals sc _
    have fits : vs.length + Operation.JUMP.pushArity ≤ 1024 + Operation.JUMP.popArity := argLength vals ▸ cap
    rw [arguments_cons] at vals
    cases h : arguments env rest <;> simp [h,Arg.word] at vals
    rename_i ws
    subst vs
    have a := r.raw pc (addr::ws)
    have rd := (decoded r pc (addr::ws)).trans site.2.2
    have bad : Decode.isValidJumpDest s.executionEnv.code addr.toNat = false := by rw [r.code]; exact target
    have low := checked a rd fits .BadJumpDestination (fun paid =>
      StepComplete.complete_jumpBadDest _ addr ws (decodedOp rd) fits paid rfl bad a.running a.inactive)
    exact Ending.badJump.close r low (quietOp a rd (fun _ _ => rfl)) ⟨0,.nil _⟩

private theorem takenStep {src pc s addr cond} (r : Ready src s) (ws : List UInt256)
    (site : Valid src pc .JUMPI none)
    (fits : (addr::cond::ws).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = false) (taken : cond.toNat ≠ 0) :
    Osaka.next (raw s pc (addr::cond::ws)) = Ending.badBranch.out (raw s pc (addr::cond::ws)) := by
  have a := r.raw pc (addr::cond::ws)
  have rd := (decoded r pc (addr::cond::ws)).trans site.2.2
  have bad : Decode.isValidJumpDest s.executionEnv.code addr.toNat = false := by rw [r.code]; exact target
  exact checked a rd fits .BadJumpDestination (fun paid =>
    StepComplete.complete_jumpiBadDest _ addr cond ws (decodedOp rd) fits paid rfl taken bad a.running a.inactive)

def badTaken {src pc addr cond rest port} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::.literal cond::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = false) (taken : cond.toNat ≠ 0) :
    Region src pc (.literal addr::.literal cond::rest) port where
  body := Ending.badBranch.body
  closes := by
    intro d s env ks vs r vals sc _
    have fits : vs.length ≤ 1024+2 := argLength vals ▸ cap
    rw [arguments_cons,arguments_cons] at vals
    cases h : arguments env rest <;> simp [h,Arg.word] at vals
    rename_i ws
    subst vs
    exact Ending.badBranch.close r (takenStep r ws site fits target taken)
      (fun t => (instructionEvents r site t).trans rfl) ⟨0,.nil _⟩

/-- Operations whose own exceptional events or earlier permission checks
    require a separate rule are never replaced by a plain stack fault. -/
private def plain : Operation → Bool
  | .SLOAD | .SSTORE | .TLOAD | .TSTORE | .GAS | .Log _ => false
  | .RETURN | .REVERT => true
  | .System _ => false
  | _ => true

private theorem plainFacts {op} (yes : plain op = true) (s : State) :
    s.underflowReach op ∧ ∀ x y, operationEvents op x y = [] := by
  cases op <;> first | exact ⟨True.intro,fun _ _ => rfl⟩ | contradiction | skip
  case StackMemFlow o => cases o <;> first | exact ⟨True.intro,fun _ _ => rfl⟩ | contradiction
  case System o => cases o <;> first | exact ⟨True.intro,fun _ _ => rfl⟩ | contradiction

private def underflow {src pc slots port op imm} (site : Valid src pc op imm)
    (cap : slots.length+op.pushArity ≤ 1024+op.popArity)
    (yes : plain op = true) (short : slots.length < op.popArity)
    (small : Gas.baseCost .Osaka op < UInt256.size) :
    Region src pc slots port where
  body := (Ending.underflow (.ofNat (Gas.baseCost .Osaka op))).body
  closes := by
    intro d s env ks vs r vals sc _
    have a := r.raw pc vs
    have rd := (decoded r pc vs).trans site.2.2
    have fits : vs.length+op.pushArity ≤ 1024+op.popArity := argLength vals ▸ cap
    have missing : vs.length < op.popArity := argLength vals ▸ short
    obtain ⟨reach,qui⟩ := plainFacts yes (raw s pc vs)
    have low := checked a rd fits .StackUnderflow (fun paid =>
      StepComplete.complete_stackUnderflow _ op (decodedOp rd) fits paid reach missing a.running a.inactive)
    let minimum := UInt256.ofNat (Gas.baseCost .Osaka op)
    have exactCost : minimum.toNat = Gas.baseCost .Osaka op := Nat.mod_eq_of_lt small
    rw [← exactCost] at low
    exact (Ending.underflow minimum).close r low (quietOp a rd qui) ⟨0,.nil _⟩

def underflow? {src pc slots port op imm} (site : Valid src pc op imm)
    (cap : slots.length+op.pushArity ≤ 1024+op.popArity) : Option (Region src pc slots port) :=
  if ok : slots.length < op.popArity ∧ plain op = true ∧ Gas.baseCost .Osaka op < UInt256.size then
    some (underflow site cap ok.2.1 ok.1 ok.2.2)
  else none

private def test (c : Arg) : Expr := .apply "!=" [] [c.expr,.literal (.uint 0)]

private theorem choose {d : Document} {src s env ks c v} (r : Ready src s) (read : Arg.word env c = some v)
    (yes no : Expr) :
    Silent d (machine s env ks (.eval (.branch (test c) yes no)))
      (machine s env ks (.eval (if v.toNat = 0 then no else yes))) := by
  let k := Kont.choose yes no
  have enter : d.step (machine s env ks (.eval (.branch (test c) yes no))) =
      some (machine s env (k::ks) (.eval (test c)),[]) := liveStep r rfl
  have args : arguments env [c,.literal 0] = some [v,0] := by rw [arguments_cons,read]; rfl
  have eval : d.step (machine s env (k::ks) (.args (.prim "!=" []) [.uint 0,.uint v] [])) =
      some (machine s env (k::ks) (.values [.boolean (v != 0)]),[]) := liveStep r rfl
  have pick : d.step (machine s env (k::ks) (.values [.boolean (v != 0)])) =
      some (machine s env ks (.eval (if v.toNat = 0 then no else yes)),[]) := by
    apply liveStep r
    change some (machine s env ks (.eval (if (v != 0) then yes else no)),[]) = _
    by_cases zero : v.toNat = 0
    · have eq : v = 0 := by cases v; exact congrArg UInt256.mk (Fin.ext zero)
      rw [ite_eq_left zero,show (v != 0) = false by simp [eq]]; rfl
    · have ne : v ≠ 0 := fun h => zero (h ▸ rfl)
      simp [zero,ne]
  exact (Silent.one enter).then ((primArgs (ks := k::ks) r "!=" args).then
    ((Silent.one eval).then (Silent.one pick)))

/-- Only a taken JUMPI checks the destination. Testing a named condition is
    silent, so both arms retain the gas at the start of the instruction. -/
def badIfFramed {src pc addr c rest port cells} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = false)
    (no : Framed src (pc+1) rest port cells) : Framed src pc (.literal addr::c::rest) port cells where
  body := .branch (test c) Ending.badBranch.body (.meter [.fixed 10] no.body)
  closes := by
    intro d s env ks vs r vals known sc inside
    have fits : vs.length ≤ 1024+2 := argLength vals ▸ cap
    rw [arguments_cons,arguments_cons] at vals
    simp only [show (Arg.literal addr).word env = some addr from rfl] at vals
    cases val : c.word env <;> simp [val] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i cond ws
    subst vs
    have pick := choose (d := d) (ks := ks) r val Ending.badBranch.body (.meter [.fixed 10] no.body)
    by_cases zero : cond.toNat = 0
    · rw [ite_eq_left zero] at pick
      let lo := raw s pc (addr::cond::ws)
      have base := instruction (vs := addr::cond::ws) r site fits
      have high := feeStep (d := d) (env := env) (ks := ks) r 10 no.body
      dsimp only at high
      have quiet : ∀ x y, operationEvents .JUMPI x y = [] := fun _ _ => rfl
      by_cases paid : 10 ≤ s.gasAvailable
      · have low : Osaka.next lo = raw (deduct s 10) (pc+1) ws := by
          apply base.trans
          unfold runOp; dsimp only
          rw [dite_eq_left (show Gas.baseCost .Osaka .JUMPI ≤ lo.gasAvailable from paid)]
          simp only [callOperation,stepF.stackMemFlow,raw,ite_eq_left zero]; rfl
        have step := lowStep r low
        have live := r.deduct 10
        rw [instructionEvents r site,quiet,observeLive (live.raw (pc+1) ws)] at step
        rw [ite_eq_left paid,observeLive live] at high
        exact Open.join ⟨0,Steps.one step⟩ (pick.finish (scopes high ⟨0,Steps.one (afterFee live)⟩))
          (no.closes d _ _ _ ws live rv known sc inside)
      · have low : Osaka.next lo = fault lo := by
          apply base.trans
          unfold runOp; dsimp only
          rw [dite_eq_right (show ¬Gas.baseCost .Osaka .JUMPI ≤ lo.gasAvailable from paid)]
          rfl
        have step := lowStep r low
        rw [instructionEvents r site,quiet] at step
        rw [ite_eq_right paid] at high
        exact Open.join ⟨0,Steps.one step⟩ (pick.finish ⟨0,Steps.one high⟩)
          (Open.done (r.raw pc _).faultDone r.faultDone)
    · rw [ite_eq_right zero] at pick
      exact Ending.badBranch.close r (takenStep r ws site fits target zero)
        (fun t => (instructionEvents r site t).trans rfl) pick

def badIf {src pc addr c rest port} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = false)
    (no : Region src (pc+1) rest port) : Region src pc (.literal addr::c::rest) port :=
  (badIfFramed site cap target (no.frame [])).region

private theorem padded {src s pc vs byte} (r : Ready src s)
    (physical : src[pc.toNat]? = some byte) (short : src.size - (pc.toNat+1) < pushWidth byte)
    (next value : UInt256) :
    let missing := pushWidth byte - (src.size - (pc.toNat+1))
    Osaka.padFinalPush (raw s pc vs) (raw (deduct s 3) next (value::vs)) =
      raw (deduct s 3) next (UInt256.ofNat (value.toNat <<< (8*missing))::vs) := by
  have miss : (pushWidth byte - (src.size-(pc.toNat+1)) == 0) = false :=
    beq_eq_false_iff_ne.mpr (by omega)
  have active : s.isRunning = true := by simp [State.isRunning,r.running]
  have live : (raw (deduct s 3) next (value::vs)).isRunning = true := active
  have prior : (raw s pc vs).isRunning = true := active
  have np : Precompile.isPrecompileWithConfig (raw s pc vs).executionEnv.precompileConfig
      (raw s pc vs).fork (raw s pc vs).executionEnv.codeAddr = false := r.inactive
  simp only [Osaka.padFinalPush,show (raw s pc vs).executionEnv.code = src from r.code,
    show (raw s pc vs).pc = pc from rfl,physical,miss,prior,live,np]
  rfl

/-- The physical PUSH has a short immediate. Its nominal width still
    advances the PC, and the Osaka adapter pads the newly pushed word on
    the right. The next fetch is past the code end. -/
private def shortPush {src : ByteArray} {pc : UInt256} {slots : List Arg} {port}
    (byte : UInt8) (op : Operation.PushOp) (v : UInt256) (n : Nat)
    (physical : src[pc.toNat]? = some byte)
    (site : DecompilerBase.Formal.decode src pc.toNat = some (.Push op,some (v,n)))
    (wide : 0 < op.width.val) (short : src.size - (pc.toNat+1) < pushWidth byte)
    (next : src.size ≤ (pc + UInt256.ofNat (n+1)).toNat) (cap : slots.length+1 ≤ 1024) :
    Region src pc slots port where
  body := .meter [.fixed 3] Ending.stop.body
  closes := by
    intro d s env ks vs r vals sc _
    let lo := raw s pc vs
    have a := r.raw pc vs
    have rd := (decoded r pc vs).trans site
    have room : vs.length+1 ≤ 1024 := argLength vals ▸ cap
    have gas : Gas.baseCost lo.fork (.Push op) = 3 := by simp [Gas.baseCost,Nat.ne_of_gt wide]
    have high := feeStep (d := d) (env := env) (ks := ks) r 3 Ending.stop.body
    dsimp only at high
    have quiet := quietOp a rd (fun _ _ => rfl)
    by_cases paid : 3 ≤ s.gasAvailable
    · let dest := pc + UInt256.ofNat (n+1)
      let missing := pushWidth byte - (src.size-(pc.toNat+1))
      let word := UInt256.ofNat (v.toNat <<< (8*missing))
      have enough : Gas.baseCost lo.fork (.Push op) ≤ lo.gasAvailable := gas.symm ▸ paid
      have base : EVM.stepF lo = raw (deduct s 3) dest (v::vs) := by
        have step := StepComplete.complete_pushN lo op.width v n wide rd enough room a.running a.inactive
        simp only [Gas.baseCost,ite_eq_right (Nat.ne_of_gt wide)] at step
        exact step
      have low : Osaka.next lo = raw (deduct s 3) dest (word::vs) := by
        rw [Osaka.next,base]
        exact padded r physical short dest v
      have advance := lowStep r low
      have live := r.deduct 3
      rw [quiet,observeLive (live.raw dest (word::vs))] at advance
      rw [ite_eq_left paid,observeLive live] at high
      exact Open.join ⟨0,Steps.one advance⟩ (scopes high ⟨0,Steps.one (afterFee live)⟩) (beyond live next room)
    · have notEnough : lo.gasAvailable < Gas.baseCost lo.fork (.Push op) := by
        rw [gas]; exact Nat.lt_of_not_ge paid
      have low : Osaka.next lo = fault lo :=
        finishedStep (stepF_eq_error (stepFE_baseOog a.running a.inactive rd room notEnough)) rfl
      have step := lowStep r low
      rw [quiet] at step
      rw [ite_eq_right paid] at high
      exact Open.join ⟨0,Steps.one step⟩ ⟨0,Steps.one high⟩
        (Open.done a.faultDone r.faultDone)

def shortPush? (src : ByteArray) (pc : UInt256) (slots : List Arg) {port : Option Port} :
    Option (Region src pc slots port) := do
  match h : src[pc.toNat]? with
  | none => none
  | some b =>
    match site : DecompilerBase.Formal.decode src pc.toNat with
    | some (.Push op,some (v,n)) =>
      if ok : 0 < op.width.val ∧ src.size - (pc.toNat+1) < pushWidth b ∧
          src.size ≤ (pc + UInt256.ofNat (n+1)).toNat ∧ slots.length+1 ≤ 1024 then
        return shortPush b op v n h site ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
      else none
    | _ => none

end Decompiler.High.Flow.Faults
