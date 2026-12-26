import Decompiler.High.Flow.BranchFacts
import Decompiler.High.Flow.Candidates
import Decompiler.High.Flow.Stack

/-!
Solidity often retains a copy of a call's success word across a branch
that decodes the result. Its two arms can reach the same byte address at
different stack heights. The taken edge of ISZERO proves that the retained
word is zero, so a subsequent test of that word can use the ordinary
constant-branch rule.
-/
namespace Decompiler.High.Flow.ZeroBranch

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

structure Site (src : ByteArray) (pc : UInt256) where
  push : Operation.PushOp
  addr : UInt256
  width : Nat
  positive : push.width.val ≠ 0
  literal : Valid src (pc+1) (.Push push) (some (addr,width))
  branch : Valid src (pc+1+UInt256.ofNat (width+1)) .JUMPI none
  target : Decode.isValidJumpDest src addr.toNat = true

def Site.jumpPC {src pc} (b : Site src pc) := pc+1+UInt256.ofNat (b.width+1)

/-- Validate the literal destination and transfer following an operation. -/
def site? {src : ByteArray} (g : SourceInfo src) (pc : UInt256) : Option (Site src pc) := do
  let (.Push op,some (addr,width)) ← DecompilerBase.Formal.decode src (pc+1).toNat | none
  if ok : op.width.val ≠ 0 ∧ Valid src (pc+1) (.Push op) (some (addr,width)) ∧
      Valid src (pc+1+UInt256.ofNat (width+1)) .JUMPI none ∧ g.targets.accepts addr.toNat = true then
    return ⟨op,addr,width,ok.1,ok.2.1,ok.2.2.1,g.target ok.2.2.2⟩
  else none

/-- A decoder ending with PUSH1 1 on the fallthrough path supplies a
    fresh success flag. The destination tests that flag or its negation.
    This lookahead chooses when to specialize. Only the checked sites and
    stack alias are used in the proof. -/
def at? {src : ByteArray} (g : SourceInfo src) (pc : UInt256) : Option (Site src pc) := do
  let site ← site? g pc
  guard (Context.splitStatus src site.jumpPC.toNat site.addr.toNat)
  return site

/-- Discharge a single checkpoint at the actual stack values. Each of the
    three source operations can independently fail before entering an arm. -/
theorem advance {src s pc op imm} {vs : List UInt256} {doc cut env ks body endpoint}
    (r : Ready src s) (site : Valid src pc op imm)
    (cap : vs.length + op.pushArity ≤ 1024 + op.popArity)
    (quiet : ∀ u v, operationEvents op u v = [])
    (next : UInt256) (ws : List UInt256)
    (exec : ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable,
      callOperation op (raw s pc vs) ((raw s pc vs).consumeGas _ h) imm =
        .ok (raw (deduct s (Gas.baseCost .Osaka op)) next ws))
    (select : Silent doc (machine (deduct s (Gas.baseCost .Osaka op)) env ks (.eval body)) endpoint)
    (tail : Open doc cut (raw (deduct s (Gas.baseCost .Osaka op)) next ws) endpoint) :
    Open doc cut (raw s pc vs) (machine s env ks (.eval (prependFee (.fixed (Gas.baseCost .Osaka op)) body))) := by
  let cost := Gas.baseCost .Osaka op
  let lo := raw s pc vs
  have high := firstStep r (feeStep (d := doc) (env := env) (ks := ks) r cost body)
  by_cases paid : cost ≤ s.gasAvailable
  · have low : Osaka.next lo = raw (deduct s cost) next ws := by
      apply (instruction r site cap).trans
      simp only [runOp,dif_pos (show Gas.baseCost .Osaka op ≤ (raw s pc vs).gasAvailable from paid)]
      rw [exec]; rfl
    have live := r.deduct cost
    have step := lowStep r low
    rw [instructionEvents r site,quiet,observeLive (live.raw next ws)] at step
    rw [if_pos paid,observeLive live] at high
    obtain ⟨n,steps⟩ := (resumeFirst live body).then select
    exact Open.join ⟨0,Steps.one step⟩ ⟨n,Steps.cons (a := []) high steps⟩ tail
  · have low : Osaka.next lo = fault lo := by
      apply (instruction r site cap).trans
      simp only [runOp,dif_neg (show ¬Gas.baseCost .Osaka op ≤ (raw s pc vs).gasAvailable from paid)]
      rfl
    have step := lowStep r low
    rw [instructionEvents r site,quiet,List.nil_append] at step
    rw [if_neg paid] at high
    exact Open.join ⟨0,Steps.one step⟩ ⟨0,Steps.one high⟩ (Open.done (r.raw pc vs).faultDone r.faultDone)

private def test (a : Arg) : Expr := .apply "==" [] [a.expr,.literal (.uint 0)]

private theorem choose {doc src s env ks a v} (r : Ready src s) (value : Arg.word env a = some v)
    (yes no : Expr) :
    Silent doc (machine s env ks (.eval (.branch (test a) yes no)))
      (machine s env ks (.eval (if v = 0 then yes else no))) := by
  let k := Kont.choose yes no
  have enter : doc.step (machine s env ks (.eval (.branch (test a) yes no))) =
      some (machine s env (k::ks) (.eval (test a)),[]) := liveStep r rfl
  have args : arguments env [a,.literal 0] = some [v,0] := by rw [arguments_cons,value]; rfl
  have compare : doc.step (machine s env (k::ks) (.args (.prim "==" []) [.uint 0,.uint v] [])) =
      some (machine s env (k::ks) (.values [.boolean (v == 0)]),[]) := liveStep r rfl
  have finish : doc.step (machine s env (k::ks) (.values [.boolean (v == 0)])) =
      some (machine s env ks (.eval (if v = 0 then yes else no)),[]) := by
    apply liveStep r
    change some (machine s env ks (.eval (if (v == 0) then yes else no)),[]) = _
    simp
  exact (Silent.one enter).then ((primArgs (d := doc) (ks := k::ks) r "==" args).then
    ((Silent.one compare).then (Silent.one finish)))

def lift {src pc port} (b : Site src pc) (a : Arg) (rest : List Arg)
    (site : Valid src pc .ISZERO none) (room : rest.length + 3 ≤ 1024)
    (yes : Region src b.addr (.literal 0::rest) port)
    (no : Region src (b.jumpPC+1) (BranchFacts.tighten a (1,UInt256.size)::rest) port) : Region src pc (a::a::rest) port where
  body := prependFee (.fixed 3) (prependFee (.fixed (Gas.baseCost .Osaka (.Push b.push)))
    (prependFee (.fixed 10) (.branch (test a) yes.body no.body)))
  closes := by
    intro doc s env ks vs r vals sc inside
    rw [arguments_cons,arguments_cons] at vals
    cases av : a.word env <;> simp [av] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    have size : ws.length + 3 ≤ 1024 := argLength rv ▸ room
    let flag := v.isZero
    let r₁ := r.deduct 3
    let r₂ := r₁.deduct (Gas.baseCost .Osaka (.Push b.push))
    let r₃ := r₂.deduct 10
    refine advance r site (by change ws.length+1+1+1 ≤ 1024+1; omega)
      (fun _ _ => rfl) (pc+1) (flag::v::ws) (fun _ => rfl) ⟨0,.nil _⟩ ?_
    refine advance r₁ b.literal (by change ws.length+1+1+1 ≤ 1024; omega)
      (fun _ _ => rfl) b.jumpPC (b.addr::flag::v::ws)
      (paidPush b.push _ b.addr (b.width+1) (by simp [b.positive]) _ _ _) ⟨0,.nil _⟩ ?_
    refine advance r₂ b.branch (by change ws.length+1+1+1+0 ≤ 1024+2; omega)
      (fun _ _ => rfl) (if v = 0 then b.addr else b.jumpPC+1) (v::ws)
      ?_ (choose r₃ av yes.body no.body) ?_
    · intro paid
      have dest : Decode.isValidJumpDest s.executionEnv.code b.addr.toNat = true := r.code ▸ b.target
      simp only [callOperation,stepF.stackMemFlow,State.consumeGas,raw,deduct,flag,UInt256.isZero,dest,if_true]
      by_cases zero : v = 0
      · subst v; rfl
      · have ne : v.toNat ≠ 0 := fun h => zero (by cases v; exact congrArg UInt256.mk (Fin.ext h))
        rw [if_neg ne,if_neg zero]; rfl
    · split
      · rename_i zero
        subst v
        have known : arguments env (.literal 0::rest) = some (0::ws) := by rw [arguments_cons,rv]; rfl
        exact yes.closes doc _ env ks _ r₃ known sc inside
      · rename_i nonzero
        have ne : v.toNat ≠ 0 := fun h => nonzero (by cases v; exact congrArg UInt256.mk (Fin.ext h))
        have same : arguments env (BranchFacts.tighten a (1,UInt256.size)::rest) = some (v::ws) := by
          rw [arguments_cons,BranchFacts.tight av (by exact ⟨Nat.pos_of_ne_zero ne,v.val.isLt⟩),rv]
          rfl
        exact no.closes doc _ env ks _ r₃ same sc inside

end Decompiler.High.Flow.ZeroBranch
