import Decompiler.High.Flow.Arithmetic

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

open Dispatcher (Valid)

private def expFee : List Arg → Fee
  | [_,p] => .exponent (Gas.baseCost .Osaka .EXP) (Bytes.operand p)
  | _ => .fixed 0

private def expCost (xs : List UInt256) := Gas.baseCost .Osaka .EXP + Gas.expByteCost .Osaka (xs[1]?.getD 0)
private def expWord (xs : List UInt256) := UInt256.expFast (xs[0]?.getD 0) (xs[1]?.getD 0)

private theorem pair {α : Type} (xs : List α) (len : xs.length = 2) : ∃ x y, xs = [x,y] := by
  rcases xs with _|⟨a,_|⟨b,rest⟩⟩ <;> simp_all

def powerRule : Metered where
  op := .EXP
  expr := fun xs => .apply "evm.exp" [] (xs.map Arg.expr)
  value := expWord
  fee := expFee
  cost := expCost
  quiet := fun _ _ => rfl
  quote := by
    intro env args xs words vals arity
    obtain ⟨a,b,rfl⟩ := pair args ((argLength vals).symm.trans arity)
    rw [arguments_cons,arguments_cons] at vals
    cases av : a.word env <;> simp [av] at vals
    cases bv : b.word env <;> simp [bv,arguments] at vals
    rename_i x y
    subst xs
    have narrow : UInt256.ofNat y.toNat = y := by unfold UInt256.ofNat UInt256.toNat; simp
    simp [expFee,Fee.quote,Bytes.resolve bv,expCost,narrow,guard,show y.toNat < UInt256.size from y.val.isLt]
  source := by
    intro src s pc xs rest r arity
    obtain ⟨x,y,rfl⟩ := pair xs arity
    let lo := raw s pc (x::y::rest)
    let base := Gas.baseCost .Osaka .EXP
    let extra := Gas.expByteCost .Osaka y
    change runOp .EXP lo none = if base+extra ≤ s.gasAvailable then raw (deduct s (base+extra)) (pc+1) (UInt256.expFast x y::rest) else fault lo
    unfold runOp
    dsimp only
    by_cases paid : base ≤ s.gasAvailable
    · rw [dite_eq_left (show Gas.baseCost .Osaka .EXP ≤ lo.gasAvailable from paid)]
      change DecompilerBase.Formal.finish lo (stepF.stopArith lo (lo.consumeGas base paid) .EXP) = _
      simp only [stepF.stopArith,show lo.stack = x::y::rest from rfl,show lo.fork = .Osaka from r.osaka]
      by_cases fits : extra ≤ s.gasAvailable-base
      · rw [dite_eq_left (show Gas.expByteCost .Osaka y ≤ (lo.consumeGas base paid).gasAvailable from fits),ite_eq_left (by omega)]
        simp [DecompilerBase.Formal.finish,deduct,raw,State.consumeGas,State.replaceStackAndIncrPC,lo,extra,Nat.sub_sub]
        rfl
      · rw [dite_eq_right (show ¬ Gas.expByteCost .Osaka y ≤ (lo.consumeGas base paid).gasAvailable from fits),ite_eq_right (by omega)]
        rfl
    · rw [dite_eq_right (show ¬ Gas.baseCost .Osaka .EXP ≤ lo.gasAvailable from paid),ite_eq_right (by omega)]
      rfl
  high := by
    intro src d s env ks args xs r vals arity
    obtain ⟨x,y,rfl⟩ := pair xs arity
    exact (primArgs (d := d) (ks := ks) r "evm.exp" vals).then (Silent.one (liveStep r rfl))

/-- Fold the result of a metered operation without replacing its price by
    a base fee. In particular EXP still pays for the exponent bytes even
    if the resulting word is later discarded. -/
def constantMetered {src pc static port} (o : Metered) (site : Valid src pc o.op none)
    (args rest : List Arg) (fixed : constants args = some static)
    (arity : args.length = o.op.popArity)
    (cap : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity)
    (tail : Region src (pc+1) (.literal (o.value static)::rest) port) :
    Region src pc (args++rest) port where
  body := meterFirst (o.fee args) tail.body
  closes := by
    intro d s env ks vs r vals sc inside
    have original := vals
    have inputs := constants_read fixed env
    rw [arguments_append,inputs] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i ws
    subst vs
    let lo := raw s pc (static++ws)
    let fee := o.cost static
    let after := raw (deduct s fee) (pc+1) (o.value static::ws)
    have len := (argLength inputs).trans arity
    have srcStep : Osaka.next lo = (if fee ≤ s.gasAvailable then after else fault lo) :=
      (instruction r site (argLength original ▸ cap)).trans (o.source s pc static ws r len)
    have enter := enterFee (d := d) (env := env) (ks := ks) r (o.fee args) tail.body
    have high := firstStep r (resolvedFee (d := d) (env := env) (ks := feeStack tail.body ks)
      r (o.fee args) fee (feeOperand tail.body) (o.quote env args static _ inputs len))
    by_cases paid : fee ≤ s.gasAvailable
    · have live := r.deduct fee
      rw [ite_eq_left paid] at srcStep
      have first := lowStep r srcStep
      rw [instructionEvents r site,o.quiet,observeLive (live.raw _ _)] at first
      rw [ite_eq_left paid,observeLive live] at high
      apply Open.join ⟨0,Steps.one first⟩ (enter.finish ⟨0,Steps.one high⟩)
      apply resumeFee live sc (live.raw _ _).live
      exact tail.closes d _ env ks _ live (by rw [arguments_cons,kept]; rfl) sc inside
    · rw [ite_eq_right paid] at srcStep high
      have first := lowStep r srcStep
      rw [instructionEvents r site,o.quiet] at first
      exact Open.join ⟨0,Steps.one first⟩ (enter.finish ⟨0,Steps.one high⟩)
        (Open.done (r.raw pc _).faultDone r.faultDone)

end Decompiler.High.Flow
