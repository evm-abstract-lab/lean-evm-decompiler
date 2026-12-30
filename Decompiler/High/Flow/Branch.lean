import Decompiler.High.Flow.Stack

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

theorem jumpStep {src pc addr rest} (target : Decode.isValidJumpDest src addr.toNat = true) :
    ∀ s env vs, Ready src s → arguments env (.literal addr::rest) = some vs →
      ∀ h : Gas.baseCost .Osaka .JUMP ≤ s.gasAvailable, ∃ ws,
        arguments env rest = some ws ∧
        callOperation .JUMP (raw s pc vs) ((raw s pc vs).consumeGas _ h) none =
          .ok (raw (deduct s (Gas.baseCost .Osaka .JUMP)) addr ws) :=
  fun s env vs r vals _ => by
    rw [arguments_cons] at vals
    cases h : arguments env rest <;> simp [h,Arg.word] at vals
    subst vs
    refine ⟨_,rfl,?_⟩
    simp only [callOperation,stepF.stackMemFlow,raw,r.code,target,ite_true]; rfl

def jump {src pc addr rest port} (site : Valid src pc .JUMP none)
    (cap : (.literal addr::rest : List Arg).length ≤ 1024+1)
    (target : Decode.isValidJumpDest src addr.toNat = true)
    (tail : Region src addr rest port) : Region src pc (.literal addr::rest) port :=
  wiring site cap (fun _ _ => rfl) (jumpStep target) tail

theorem knownIfStep {src pc addr cond rest}
    (target : cond.toNat = 0 ∨ Decode.isValidJumpDest src addr.toNat = true) :
    ∀ s env vs, Ready src s → arguments env (.literal addr::.literal cond::rest) = some vs →
      ∀ h : Gas.baseCost .Osaka .JUMPI ≤ s.gasAvailable, ∃ ws,
        arguments env rest = some ws ∧
        callOperation .JUMPI (raw s pc vs) ((raw s pc vs).consumeGas _ h) none =
          .ok (raw (deduct s (Gas.baseCost .Osaka .JUMPI)) (if cond.toNat = 0 then pc+1 else addr) ws) := by
  intro s env vs r vals paid
  rw [arguments_cons,arguments_cons] at vals
  cases h : arguments env rest <;> simp [h,Arg.word] at vals
  subst vs
  refine ⟨_,rfl,?_⟩
  simp only [callOperation,stepF.stackMemFlow,raw,r.code]
  by_cases zero : cond.toNat = 0
  · simp only [ite_eq_left zero]; rfl
  · rw [ite_eq_right zero,ite_eq_left (target.resolve_left zero),ite_eq_right zero]; rfl

/-- A zero condition never validates its destination on the EVM. This
    matters when disassembly contains an otherwise invalid taken edge. -/
def knownIf {src pc addr cond rest port} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::.literal cond::rest : List Arg).length ≤ 1024+2)
    (target : cond.toNat = 0 ∨ Decode.isValidJumpDest src addr.toNat = true)
    (tail : Region src (if cond.toNat = 0 then pc+1 else addr) rest port) :
    Region src pc (.literal addr::.literal cond::rest) port :=
  wiring site cap (fun _ _ => rfl) (knownIfStep target) tail

private def test (c : Arg) := Expr.apply "!=" [] [c.expr,.literal (.uint 0)]

private theorem chooses {d : Document} {src s env ks c v} (r : Ready src s) (h : Arg.word env c = some v)
    (yes no : Expr) :
    Silent d (machine s env ks (.eval (.branch (test c) yes no)))
      (machine s env ks (.eval (if v.toNat = 0 then no else yes))) := by
  let k := Kont.choose yes no
  have enter : d.step (machine s env ks (.eval (.branch (test c) yes no))) =
      some (machine s env (k::ks) (.eval (test c)),[]) := liveStep r rfl
  have args : arguments env [c,.literal 0] = some [v,0] := by rw [arguments_cons,h]; rfl
  have eval : d.step (machine s env (k::ks) (.args (.prim "!=" []) [.uint 0,.uint v] [])) =
      some (machine s env (k::ks) (.values [.boolean (v != 0)]),[]) := liveStep r rfl
  have finish : d.step (machine s env (k::ks) (.values [.boolean (v != 0)])) =
      some (machine s env ks (.eval (if v.toNat = 0 then no else yes)),[]) := by
    apply liveStep r
    change some (machine s env ks (.eval (if (v != 0) then yes else no)),[]) = _
    by_cases zero : v.toNat = 0
    · have eq : v = 0 := by cases v; exact congrArg UInt256.mk (Fin.ext zero)
      rw [ite_eq_left zero,show (v != 0) = false from by simp [eq]]; rfl
    · have ne : v ≠ 0 := fun eq => zero (eq ▸ rfl)
      simp [zero,ne]
  exact (Silent.one enter).then ((primArgs (d := d) (ks := k::ks) r "!=" args).then
    ((Silent.one eval).then (Silent.one finish)))

private theorem jumpIfOpen {src pc addr c rest} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = true)
    {d s env ks vs cut} (r : Ready src s) (vals : arguments env (.literal addr::c::rest) = some vs)
    (yes no : Expr)
    (taken : ∀ t ws, Ready src t → t.memory = s.memory → arguments env rest = some ws →
      ∀ v, c.word env = some v → v.toNat ≠ 0 →
      Open d cut (raw t addr ws) (machine t env ks (.eval yes)))
    (notTaken : ∀ t ws, Ready src t → t.memory = s.memory → arguments env rest = some ws → c.word env = some 0 →
      Open d cut (raw t (pc+1) ws) (machine t env ks (.eval no))) :
    Open d cut (raw s pc vs) (machine s env ks (.eval (.meter [.fixed 10] (.branch (test c) yes no)))) := by
  have fits : vs.length + Operation.JUMPI.pushArity ≤ 1024+Operation.JUMPI.popArity := argLength vals ▸ cap
  rw [arguments_cons,arguments_cons] at vals
  simp only [show (Arg.literal addr).word env = some addr from rfl] at vals
  cases val : c.word env <;> simp [val] at vals
  cases rv : arguments env rest <;> simp [rv] at vals
  rename_i cond tail
  subst vs
  let lo := raw s pc (addr::cond::tail)
  let s' := deduct s 10
  let body := Expr.branch (test c) yes no
  have srcStep := instruction r site fits
  have high := feeStep (d := d) (env := env) (ks := ks) r 10 body
  dsimp only at high
  by_cases paid : 10 ≤ s.gasAvailable
  · have live : Ready src s' := r.deduct 10
    have low : Osaka.next lo = raw s' (if cond.toNat = 0 then pc+1 else addr) tail := by
      apply srcStep.trans
      change runOp .JUMPI lo none = _
      unfold runOp; dsimp only
      rw [dite_eq_left (show Gas.baseCost .Osaka .JUMPI ≤ lo.gasAvailable from paid)]
      change DecompilerBase.Formal.finish lo (stepF.stackMemFlow lo (lo.consumeGas 10 paid) .JUMPI) = _
      simp only [stepF.stackMemFlow,show lo.stack = addr::cond::tail from rfl,show lo.executionEnv.code = src from r.code,target,ite_true]
      split <;> rfl
    have first := lowStep r low
    rw [instructionEvents r site] at first
    have endLive := observeLive (live.raw (if cond.toNat = 0 then pc+1 else addr) tail)
    change reference.step lo = some (raw s' _ tail,[] ++ observeExit (raw s' _ tail)) at first
    rw [endLive] at first
    rw [ite_eq_left paid,observeLive (r.deduct 10)] at high
    have hi := (Silent.one (afterFee live)).then (chooses (d := d) (ks := ks) live val yes no)
    obtain ⟨k,steps⟩ := hi
    have segment := (show Segment (language d) _ [] _ from ⟨k,Steps.cons (a := []) high steps⟩)
    by_cases z : cond.toNat = 0
    · rw [ite_eq_left z] at first segment
      exact Open.join ⟨0,Steps.one first⟩ segment
        (notTaken _ _ live rfl rv (by rw [val,show cond = 0 by cases cond; exact congrArg UInt256.mk (Fin.ext z)]))
    · rw [ite_eq_right z] at first segment
      exact Open.join ⟨0,Steps.one first⟩ segment (taken _ _ live rfl rv cond val z)
  · have low : Osaka.next lo = fault lo := by
      apply srcStep.trans
      change runOp .JUMPI lo none = _
      unfold runOp; dsimp only
      rw [dite_eq_right (show ¬ Gas.baseCost .Osaka .JUMPI ≤ lo.gasAvailable from paid)]
      rfl
    have first := lowStep r low
    rw [instructionEvents r site] at first
    rw [ite_eq_right paid] at high
    exact Open.join ⟨0,Steps.one first⟩ ⟨0,Steps.one high⟩ (Open.done (r.raw pc _).faultDone r.faultDone)

/-- JUMPI modifies neither the buffer nor its established words. Both
    successors retain the same memory requirement. -/
def branchFramed {src pc addr c rest port cells} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = true)
    (yes : Framed src addr rest port cells) (no : Framed src (pc+1) rest port cells) :
    Framed src pc (.literal addr::c::rest) port cells where
  body := .meter [.fixed 10] (.branch (test c) yes.body no.body)
  closes := fun d _ env ks _ r vals facts sc inside =>
    jumpIfOpen site cap target r vals yes.body no.body
      (fun t ws live same kept _ _ _ => yes.closes d t env ks ws live kept (same ▸ facts) sc inside)
      (fun t ws live same kept _ => no.closes d t env ks ws live kept (same ▸ facts) sc inside)

/-- A conditional transfer may include the comparison and its use. The
    proof relates both successor states under any enclosing continuation,
    so the same header serves a branch, a guard or a tuple-valued join. -/
structure Decision (src : ByteArray) (pc : UInt256) (slots : List Arg) where
  addr : UInt256
  jumpPC : UInt256
  yesArgs : List Arg
  noArgs : List Arg
  header : Expr → Expr → Expr
  leading : List DecompilerBase.Formal.Row := []
  opens : ∀ {d s env ks vs cut}, Ready src s → arguments env slots = some vs →
    ∀ yes no,
    (∀ t ws, Ready src t → arguments env yesArgs = some ws →
      Open d cut (raw t addr ws) (machine t env ks (.eval yes))) →
    (∀ t ws, Ready src t → arguments env noArgs = some ws →
      Open d cut (raw t (jumpPC+1) ws) (machine t env ks (.eval no))) →
    Open d cut (raw s pc vs) (machine s env ks (.eval (header yes no)))

/-- Refine copies of the tested word independently on the two edges. -/
def Decision.ofWordWith {src pc addr c rest} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = true) (takenArgs fallArgs : List Arg)
    (preserve : ∀ {env ws v}, arguments env rest = some ws → c.word env = some v → v.toNat ≠ 0 →
      arguments env takenArgs = some ws)
    (zero : ∀ {env ws}, arguments env rest = some ws → c.word env = some 0 →
      arguments env fallArgs = some ws) : Decision src pc (.literal addr::c::rest) where
  addr := addr
  jumpPC := pc
  yesArgs := takenArgs
  noArgs := fallArgs
  header yes no := .meter [.fixed 10] (.branch (test c) yes no)
  opens := fun live vals yes no taken fall => jumpIfOpen site cap target live vals yes no
    (fun t ws r _ keep _ val nz => taken t ws r (preserve keep val nz))
    (fun t ws r _ keep val => fall t ws r (zero keep val))

def Decision.ofWord {src pc addr c rest} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = true) :
    Decision src pc (.literal addr::c::rest) :=
  ofWordWith site cap target rest rest (fun keep _ _ => keep) (fun keep _ => keep)

def Decision.split {src pc slots port} (b : Decision src pc slots)
    (yes : Region src b.addr b.yesArgs port) (no : Region src (b.jumpPC+1) b.noArgs port) :
    Region src pc slots port where
  body := b.header yes.body no.body
  closes := by
    intro d s env ks vs r vals sc inside
    exact b.opens r vals yes.body no.body
      (fun t ws live kept => yes.closes d t env ks ws live kept sc inside)
      (fun t ws live kept => no.closes d t env ks ws live kept sc inside)

/-- The closed arm is certified with no return port, even though it runs
    with the continuing arm below it on the machine's continuation stack.
    Its proof can only reach a common exit or keep making matched steps. -/
theorem closedArm {src pc rest d s env ks ws cut} (arm : Region src pc rest none)
    (live : Ready src s) (kept : arguments env rest = some ws) :
    Open d cut (raw s pc ws) (machine s env ks (.eval arm.body)) :=
  Open.weaken (fun _ _ h => False.elim h)
    (arm.closes d s env ks ws live kept (rootScope src d) True.intro)

theorem continueArm {src pc rest port d s env ks ws} (tail : Region src pc rest port)
    (sc : Scope src port d) (inside : sc.valid env ks)
    (live : Ready src s) (kept : arguments env rest = some ws) :
    Open d sc.cut (raw s pc ws) (machine s env (.next tail.body::ks) (.eval (.literal .unit))) := by
  have pass : d.step (machine s env (.next tail.body::ks) (.eval (.literal .unit))) =
      some (machine s env (.next tail.body::ks) (.values [.unit]),[]) := liveStep live rfl
  have next : d.step (machine s env (.next tail.body::ks) (.values [.unit])) =
      some (machine s env ks (.eval tail.body),[]) := liveStep live rfl
  exact Open.before (live.raw pc ws).live pass (Open.before (live.raw pc ws).live next
    (tail.closes d s env ks ws live kept sc inside))

/-- Emit a guard when only one arm needs the current continuation. The
    passing edge keeps every live binding, including literals and aliases. -/
def Decision.guardIf {src pc slots port} (b : Decision src pc slots) (continueOnTrue : Bool)
    (yes : Region src b.addr b.yesArgs (if continueOnTrue then port else none))
    (no : Region src (b.jumpPC+1) b.noArgs (if continueOnTrue then none else port)) :
    Region src pc slots port where
  body := if continueOnTrue then
      .seq (b.header (.literal .unit) no.body) yes.body
    else .seq (b.header yes.body (.literal .unit)) no.body
  closes := by
    intro d s env ks vs r vals sc inside
    have enter (first tail : Expr) : d.step (machine s env ks (.eval (.seq first tail))) =
        some (machine s env (.next tail::ks) (.eval first),[]) := liveStep r rfl
    cases continueOnTrue
    · exact Open.before (r.raw pc vs).live (enter _ no.body)
        (b.opens r vals yes.body (.literal .unit)
          (fun _ _ live kept => closedArm yes live kept)
          (fun _ _ live kept => continueArm no sc inside live kept))
    · exact Open.before (r.raw pc vs).live (enter _ yes.body)
        (b.opens r vals (.literal .unit) no.body
          (fun _ _ live kept => continueArm yes sc inside live kept)
          (fun _ _ live kept => closedArm no live kept))

end Decompiler.High.Flow
