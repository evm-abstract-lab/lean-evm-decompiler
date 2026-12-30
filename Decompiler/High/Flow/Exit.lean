import Decompiler.High.Flow.ByteValues
import Decompiler.Proof.Segments

namespace Decompiler.High.Flow

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

inductive Exit where | returned | reverted
  deriving Repr, DecidableEq

def Exit.op : Exit → Operation
  | .returned => .RETURN | .reverted => .REVERT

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
      show Gas.baseCost .Osaka .REVERT = 0 from rfl,Nat.zero_le,dite_eq_left,callOperation,stepF.system,
      show (raw s pc (p::n::rest)).stack = p::n::rest from rfl]
  all_goals unfold chargeMem Exit.complete
  all_goals
    by_cases fit : s.canExpandMemory p.toNat n.toNat
    · rw [dite_eq_left (show ((raw s pc (p::n::rest)).consumeGas 0 (Nat.zero_le _)).canExpandMemory _ _ from fit),
        dite_eq_left (show (raw s pc (p::n::rest)).canExpandMemory _ _ from fit)]
      rfl
    · rw [dite_eq_right (show ¬ ((raw s pc (p::n::rest)).consumeGas 0 (Nat.zero_le _)).canExpandMemory _ _ from fit),
        dite_eq_right (show ¬ (raw s pc (p::n::rest)).canExpandMemory _ _ from fit)]
      rfl

def Exit.bytesName : Exit → String
  | .returned => "return" | .reverted => "revert"

def Exit.finish (a : Exit) (s : State) (data : ByteArray) : State :=
  {s with halt := a.halt,hReturn := data}

theorem Exit.done (a : Exit) {src s} (r : Ready src s) (data : ByteArray) :
    (a.finish s data).isDone = true := by
  cases a <;> simp [finish,Exit.halt,State.isDone,State.isHalted,State.isRunning,r.top]

/-- All exits consume a single immutable byte expression. A call to this rule
    must already account for the size and cost of the source operation. -/
theorem Exit.deliver (a : Exit) {d src s env ks arg data} (r : Ready src s)
    (get : Bytes.Eval d s env arg (Bytes.snapshot data)) :
    Segment (language d) (machine s env ks (.eval (.apply a.bytesName [] [arg])))
      (observeExit (a.finish s data)) (machine (a.finish s data) env ks (.values [])) := by
  let target := Target.prim a.bytesName []
  have enter : d.step (machine s env ks (.eval (.apply a.bytesName [] [arg]))) =
      some (machine s env ks (.args target [] [arg]),[]) := liveStep r rfl
  have primitive : EntersPrimitive a.bytesName := by cases a <;> intro _ _ _ _ _ <;> rfl
  have result : native a.bytesName [Bytes.snapshot data] s =
      some (a.finish s data,[],observeExit (a.finish s data)) := by
    have same : (⟨data.data.toList.toArray⟩ : ByteArray) = data := by simp
    cases a <;> change some (_,[],observeExit _) = some (_,[],observeExit _) <;> rw [same] <;> rfl
  have exit := nativeStep (d := d) (env := env) (ks := ks) r primitive result
    (show (a.finish s data).callStack = [] from r.top)
  exact scopes enter ((evalArg r r get).finish ⟨0,Steps.one exit⟩)

def window {src pc port} (a : Exit) (p n : Arg) (rest : List Arg) (site : Valid src pc a.op none)
    (cap : (p::n::rest).length+a.op.pushArity ≤ 1024+a.op.popArity) : Region src pc (p::n::rest) port where
  body := .meter [.memory 0 (Bytes.operand p) (Bytes.operand n) 0]
    (.apply a.bytesName [] [Bytes.slice .buffer p n])
  closes := by
    intro d s env ks vs r contents sc inside
    have all := contents
    rw [arguments_cons,arguments_cons] at contents
    cases wp : p.word env <;> simp [wp] at contents
    cases wn : n.word env <;> simp [wn] at contents
    cases tail : arguments env rest <;> simp [tail] at contents
    rename_i addr count rem
    subst vs
    let lo := raw s pc (addr::count::rem)
    let cost := MachineState.memExpansionDelta s.activeWords.toNat addr.toNat count.toNat
    let words := MachineState.activeWordsAfter s.activeWords.toNat addr.toNat count.toNat
    let fee := Fee.memory 0 (Bytes.operand p) (Bytes.operand n) 0
    let expr := Expr.apply a.bytesName [] [Bytes.slice .buffer p n]
    have fits := Bytes.bound s.activeWords.toNat addr count s.activeWords.val.isLt
    have q : fee.quote env s.activeWords.toNat = some (cost,words) := by
      simp [fee,Fee.quote,Bytes.resolve wp,Bytes.resolve wn,fits,guard,words,cost]
    have high := Bytes.charged (d := d) (ks := ks) (e := expr) r q
    have low := (instruction r site (argLength all ▸ cap)).trans (a.windowStep s pc addr count rem)
    have quiet : ∀ x y, operationEvents a.op x y = [] := by cases a <;> exact fun _ _ => rfl
    by_cases enough : cost ≤ s.gasAvailable
    · let next := pay s cost words
      have live : Ready src next := by
        simp only [next,pay,ite_eq_left enough]
        exact ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
      let data := MachineState.readPadded next.memory addr.toNat count.toNat
      have advance : Osaka.next lo = a.finish (raw next pc rem) data := by
        apply low.trans
        unfold Exit.complete
        rw [dite_eq_left (show lo.canExpandMemory addr.toNat count.toNat from enough)]
        dsimp only [next,data,pay]
        rw [ite_eq_left enough]; rfl
      have step := lowStep r advance
      rw [instructionEvents r site,quiet,List.nil_append] at step
      have same : observeExit (a.finish (raw next pc rem) data) = observeExit (a.finish next data) := rfl
      rw [same] at step
      have blank : observeExit (pay s cost words) = [] := observeLive live
      rw [blank] at high
      have deliver := a.deliver (d := d) (ks := ks) live (Bytes.slice_eval live (Bytes.buffer live) wp wn)
      exact Open.join ⟨0,Steps.one step⟩ (scopes high (scopes (afterFee live) deliver))
        (Open.done (a.done (live.raw pc rem) data) (a.done live data))
    · have advance : Osaka.next lo = fault lo := by
        apply low.trans
        unfold Exit.complete
        rw [dite_eq_right (show ¬lo.canExpandMemory addr.toNat count.toNat from enough)]
      have step := lowStep r advance
      rw [instructionEvents r site,quiet,List.nil_append] at step
      have same : observeExit (fault lo) = observeExit (fault s) := rfl
      rw [same] at step
      rw [show pay s cost words = fault s from ite_eq_right enough] at high
      exact Open.join ⟨0,Steps.one step⟩ ⟨0,Steps.one high⟩ (Open.done (r.raw pc _).faultDone r.faultDone)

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
    have get : Bytes.Eval d s env (.literal (.bytes [])) (Bytes.snapshot .empty) :=
      fun _ => Silent.one (liveStep ready rfl)
    have lowDone : endLo.isDone = true := a.done (ready.raw pc remaining) .empty
    exact Open.join ⟨0,Steps.one step⟩ (a.deliver ready get) (Open.done lowDone (a.done ready .empty))

end Decompiler.High.Flow
