import Decompiler.High.Flow.Stack

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

def jump {src pc addr rest port} (site : Valid src pc .JUMP none)
    (cap : (.literal addr::rest : List Arg).length ≤ 1024+1)
    (target : Decode.isValidJumpDest src addr.toNat = true)
    (tail : Region src addr rest port) : Region src pc (.literal addr::rest) port :=
  wiring site cap (fun _ _ => rfl) (fun s env vs r vals _ => by
    rw [arguments_cons] at vals
    cases h : arguments env rest <;> simp [h,Arg.word] at vals
    subst vs
    refine ⟨_,rfl,?_⟩
    simp only [callOperation,stepF.stackMemFlow,raw,r.code,target,if_true]; rfl) tail

/-- A zero condition never validates its destination on the EVM. This
    matters when disassembly contains an otherwise invalid taken edge. -/
def knownIf {src pc addr cond rest port} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::.literal cond::rest : List Arg).length ≤ 1024+2)
    (target : cond.toNat = 0 ∨ Decode.isValidJumpDest src addr.toNat = true)
    (tail : Region src (if cond.toNat = 0 then pc+1 else addr) rest port) :
    Region src pc (.literal addr::.literal cond::rest) port :=
  wiring site cap (fun _ _ => rfl) (fun s env vs r vals _ => by
    rw [arguments_cons,arguments_cons] at vals
    cases h : arguments env rest <;> simp [h,Arg.word] at vals
    subst vs
    refine ⟨_,rfl,?_⟩
    simp only [callOperation,stepF.stackMemFlow,raw,r.code]
    by_cases zero : cond.toNat = 0
    · simp only [if_pos zero]; rfl
    · rw [if_neg zero,if_pos (target.resolve_left zero),if_neg zero]; rfl) tail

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
      rw [if_pos zero,show (v != 0) = false from by simp [eq]]; rfl
    · have ne : v ≠ 0 := fun eq => zero (eq ▸ rfl)
      simp [zero,ne]
  exact (Silent.one enter).then ((primArgs (d := d) (ks := k::ks) r "!=" args).then
    ((Silent.one eval).then (Silent.one finish)))

def jumpIf {src pc addr c rest port} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = true)
    (yes : Region src addr rest port) (no : Region src (pc+1) rest port) :
    Region src pc (.literal addr::c::rest) port where
  body := .meter [.fixed 10] (.branch (test c) yes.body no.body)
  closes := by
    intro d s env ks vs r vals sc inside
    have fits : vs.length + Operation.JUMPI.pushArity ≤ 1024+Operation.JUMPI.popArity := argLength vals ▸ cap
    rw [arguments_cons,arguments_cons] at vals
    simp only [show (Arg.literal addr).word env = some addr from rfl] at vals
    cases val : c.word env <;> simp [val] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i cond tail
    subst vs
    let lo := raw s pc (addr::cond::tail)
    let s' := deduct s 10
    let body := Expr.branch (test c) yes.body no.body
    have srcStep := instruction r site fits
    have high := feeStep (d := d) (env := env) (ks := ks) r 10 body
    dsimp only at high
    by_cases paid : 10 ≤ s.gasAvailable
    · have live : Ready src s' := r.deduct 10
      have low : Osaka.next lo = raw s' (if cond.toNat = 0 then pc+1 else addr) tail := by
        apply srcStep.trans
        change runOp .JUMPI lo none = _
        unfold runOp; dsimp only
        rw [dif_pos (show Gas.baseCost .Osaka .JUMPI ≤ lo.gasAvailable from paid)]
        change DecompilerBase.Formal.finish lo (stepF.stackMemFlow lo (lo.consumeGas 10 paid) .JUMPI) = _
        simp only [stepF.stackMemFlow,show lo.stack = addr::cond::tail from rfl,show lo.executionEnv.code = src from r.code,target,if_true]
        split <;> rfl
      have first := lowStep r low
      rw [instructionEvents r site] at first
      have endLive := observeLive (live.raw (if cond.toNat = 0 then pc+1 else addr) tail)
      change reference.step lo = some (raw s' _ tail,[] ++ observeExit (raw s' _ tail)) at first
      rw [endLive] at first
      rw [if_pos paid,observeLive (r.deduct 10)] at high
      have hi := (Silent.one (afterFee live)).then (chooses (d := d) (ks := ks) live val yes.body no.body)
      obtain ⟨k,steps⟩ := hi
      have segment := (show Segment (language d) _ [] _ from ⟨k,Steps.cons (a := []) high steps⟩)
      by_cases z : cond.toNat = 0
      · rw [if_pos z] at first segment
        exact Open.join ⟨0,Steps.one first⟩ segment (no.closes d s' env ks tail live rv sc inside)
      · rw [if_neg z] at first segment
        exact Open.join ⟨0,Steps.one first⟩ segment (yes.closes d s' env ks tail live rv sc inside)
    · have low : Osaka.next lo = fault lo := by
        apply srcStep.trans
        change runOp .JUMPI lo none = _
        unfold runOp; dsimp only
        rw [dif_neg (show ¬ Gas.baseCost .Osaka .JUMPI ≤ lo.gasAvailable from paid)]
        rfl
      have first := lowStep r low
      rw [instructionEvents r site] at first
      rw [if_neg paid] at high
      exact Open.join ⟨0,Steps.one first⟩ ⟨0,Steps.one high⟩ (Open.done (r.raw pc _).faultDone r.faultDone)

end Decompiler.High.Flow
