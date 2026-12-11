import Decompiler.High.Flow.Primitive
import Decompiler.Proof.Segments

namespace Decompiler.High.Flow

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

inductive Exit where | returned | reverted
  deriving Repr, DecidableEq

def Exit.op : Exit → Operation
  | .returned => .RETURN | .reverted => .REVERT

def Exit.name : Exit → String
  | .returned => "evm.return.memory" | .reverted => "evm.revert.memory"

def Exit.halt : Exit → HaltKind
  | .returned => .Returned | .reverted => .Reverted

def Exit.complete (action : Exit) (s : State) (p n : UInt256) (rest : List UInt256) : State :=
  if h : s.canExpandMemory p.toNat n.toNat then
    {s.consumeMemExp p.toNat n.toNat h with
      halt := action.halt
      stack := rest
      hReturn := MachineState.readPadded s.memory p.toNat n.toNat}
  else fault s

theorem Exit.windowStep (a : Exit) (s : State) (pc p n : UInt256) (rest : List UInt256) :
    runOp a.op (raw s pc (p::n::rest)) none = Exit.complete a (raw s pc (p::n::rest)) p n rest := by
  cases a <;> unfold runOp <;>
    simp only [Exit.op,show Gas.baseCost .Osaka .RETURN = 0 from rfl,
      show Gas.baseCost .Osaka .REVERT = 0 from rfl,Nat.zero_le,dif_pos,callOperation,stepF.system,
      show (raw s pc (p::n::rest)).stack = p::n::rest from rfl]
  all_goals unfold chargeMem Exit.complete
  all_goals
    by_cases fit : s.canExpandMemory p.toNat n.toNat
    · rw [dif_pos (show ((raw s pc (p::n::rest)).consumeGas 0 (Nat.zero_le _)).canExpandMemory _ _ from fit),
        dif_pos (show (raw s pc (p::n::rest)).canExpandMemory _ _ from fit)]
      rfl
    · rw [dif_neg (show ¬ ((raw s pc (p::n::rest)).consumeGas 0 (Nat.zero_le _)).canExpandMemory _ _ from fit),
        dif_neg (show ¬ (raw s pc (p::n::rest)).canExpandMemory _ _ from fit)]
      rfl

private theorem Exit.high (a : Exit) {src s} (r : Ready src s) (p n : UInt256) :
    let input := {s with stack := [p,n]}
    let output := Exit.complete a input p n []
    native a.name [.uint p,.uint n] s = some (output,[],observeExit output) := by
  let input := raw s s.pc [p,n]
  have stage : native a.name [.uint p,.uint n] s =
      let t := applyOperation a.op input
      collect a.op t (operationEvents a.op input t ++ observeExit t) := by
    have live := r.running; have top := r.top
    cases s; simp only at live top; subst_vars; cases a <;> rfl
  have applied : applyOperation a.op input = runOp a.op input none := by
    unfold applyOperation runOp
    have fork : input.fork = .Osaka := r.osaka
    rw [fork]; cases a <;> rfl
  have low := a.windowStep s s.pc p n []
  dsimp only
  rw [stage,applied,low]
  change collect a.op (Exit.complete a input p n [])
    (operationEvents a.op input (Exit.complete a input p n []) ++ observeExit (Exit.complete a input p n [])) = _
  have quiet : ∀ x y, operationEvents a.op x y = [] := by cases a <;> exact fun _ _ => rfl
  have no : (Exit.complete a input p n []).isRunning = false := by
    unfold Exit.complete; split <;> cases a <;> rfl
  rw [quiet,List.nil_append]
  simp only [collect,no,Bool.and_false,Bool.false_eq_true,if_false]
  rfl

private theorem Exit.enters (a : Exit) : EntersPrimitive a.name := by
  intro d s env ks rev; cases a <;> rfl

def window {src pc port} (a : Exit) (p n : Arg) (rest : List Arg) (site : Valid src pc a.op none)
    (cap : (p::n::rest).length+a.op.pushArity ≤ 1024+a.op.popArity) : Region src pc (p::n::rest) port where
  body := .apply a.name [] [p.expr,n.expr]
  closes := by
    intro d s env ks vs r contents sc inside
    have all := contents
    rw [arguments_cons,arguments_cons] at contents
    cases wp : p.word env <;> simp [wp] at contents
    cases wn : n.word env <;> simp [wn] at contents
    cases tail : arguments env rest <;> simp [tail] at contents
    rename_i pval nval rem
    subst vs
    have inputs : arguments env [p,n] = some [pval,nval] := by simp [arguments,List.mapM_cons,wp,wn]
    let lo := raw s pc (pval::nval::rem)
    let hi := raw s s.pc [pval,nval]
    let x := Exit.complete a lo pval nval rem
    let y := Exit.complete a hi pval nval []
    have step := lowStep r ((instruction r site (argLength all ▸ cap)).trans (a.windowStep s pc pval nval rem))
    have exactEvents : observe lo x = observeExit y := by
      rw [instructionEvents r site]
      have quiet : operationEvents a.op lo x = [] := by cases a <;> rfl
      rw [quiet,List.nil_append]
      dsimp only [x,y,Exit.complete]
      by_cases fits : s.canExpandMemory pval.toNat nval.toNat
      · rw [dif_pos (show lo.canExpandMemory _ _ from fits),dif_pos (show hi.canExpandMemory _ _ from fits)]
        rfl
      · rw [dif_neg (show ¬ lo.canExpandMemory _ _ from fits),dif_neg (show ¬ hi.canExpandMemory _ _ from fits)]
        rfl
    have top : y.callStack = [] := by dsimp only [y,Exit.complete]; split <;> exact r.top
    have done : ∀ (e : State) (tail : List UInt256), e.callStack = [] → (Exit.complete a e pval nval tail).isDone = true := by
      intro e args ht; unfold Exit.complete; split <;> cases a <;> simp [State.isDone,State.isHalted,State.isRunning,ht,fault,State.consumeMemExp,State.consumeGas,Exit.halt]
    have high := nativeStep (d := d) (env := env) (ks := ks) r a.enters (a.high r pval nval) top
    change reference.step lo = some (x,observe lo x) at step
    rw [exactEvents] at step
    exact Open.join ⟨0,Steps.one step⟩
      ((primArgs (d := d) (ks := ks) r a.name inputs).finish ⟨0,Steps.one high⟩)
      (Open.done (done lo rem r.top) (done hi [] r.top))

def Exit.bytesName : Exit → String
  | .returned => "return" | .reverted => "revert"

private theorem complete_empty (action : Exit) (s : State) (p : UInt256) (rest : List UInt256) :
    Exit.complete action s p 0 rest = {s with halt := action.halt,stack := rest,hReturn := .empty} := by
  have words : UInt256.ofNat s.activeWords.toNat = s.activeWords := by unfold UInt256.ofNat UInt256.toNat; simp
  simp [Exit.complete,State.canExpandMemory,State.consumeMemExp,State.consumeGas,
    MachineState.memExpansionDelta,MachineState.activeWordsAfter,show (0 : UInt256).toNat = 0 from rfl,words]

/-- A zero-size exit never reads or expands memory, including when the
    offset is an arbitrary input word. Every preceding source fee still runs. -/
def emptyWindow {src pc port} (a : Exit) (p : Arg) (rest : List Arg) (site : Valid src pc a.op none)
    (cap : (p::.literal 0::rest).length+a.op.pushArity ≤ 1024+a.op.popArity) :
    Region src pc (p::.literal 0::rest) port where
  body := .apply a.bytesName [] [.literal (.bytes [])]
  closes := by
    intro d s env ks vs ready contents sc inside
    have all := contents
    rw [arguments_cons,arguments_cons] at contents
    simp only [show (Arg.literal 0).word env = some 0 from rfl] at contents
    cases offset : p.word env <;> simp [offset] at contents
    cases tail : arguments env rest <;> simp [tail] at contents
    rename_i addr remaining
    subst vs
    let lo := raw s pc (addr::0::remaining)
    let hi := {s with halt := a.halt,hReturn := ByteArray.empty}
    let endLo := {lo with halt := a.halt,stack := remaining,hReturn := ByteArray.empty}
    have low : Osaka.next lo = endLo := ((instruction ready site (argLength all ▸ cap)).trans
      (a.windowStep s pc addr 0 remaining)).trans (complete_empty a lo addr remaining)
    have step := lowStep ready low
    have events : observe lo endLo = observeExit hi := by
      rw [instructionEvents ready site]
      cases a <;> rfl
    change reference.step lo = some (endLo,observe lo endLo) at step
    rw [events] at step
    let target := Target.prim a.bytesName []
    let data := Expr.literal (.bytes [])
    have enter : d.step (machine s env ks (.eval (.apply a.bytesName [] [data]))) =
        some (machine s env ks (.args target [] [data]),[]) := liveStep ready rfl
    have eval : d.step (machine s env ks (.args target [] [data])) =
        some (machine s env (.collect target [] []::ks) (.eval data),[]) := liveStep ready rfl
    have value : d.step (machine s env (.collect target [] []::ks) (.eval data)) =
        some (machine s env (.collect target [] []::ks) (.values [.bytes []]),[]) := liveStep ready rfl
    have collect : d.step (machine s env (.collect target [] []::ks) (.values [.bytes []])) =
        some (machine s env ks (.args target [.bytes []] []),[]) := liveStep ready rfl
    have primitive : EntersPrimitive a.bytesName := by cases a <;> intro _ _ _ _ _ <;> rfl
    have result : native a.bytesName [.bytes []] s = some (hi,[],observeExit hi) := by cases a <;> rfl
    have finish := nativeStep (d := d) (env := env) (ks := ks) ready primitive result (show hi.callStack = [] from ready.top)
    have done : hi.isDone = true := by
      cases a <;> simp [hi,Exit.halt,State.isDone,State.isHalted,State.isRunning,ready.top]
    have lowDone : endLo.isDone = true := by cases a <;> exact done
    exact Open.join ⟨0,Steps.one step⟩ (scopes enter (scopes eval (scopes value (scopes collect ⟨0,Steps.one finish⟩))))
      (Open.done lowDone done)

end Decompiler.High.Flow
