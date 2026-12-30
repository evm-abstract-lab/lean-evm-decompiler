import Decompiler.High.Flow.Arithmetic

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

private def operand : Arg → Operand
  | .literal v => .const v.toNat | .local id | .signed id _ => .var id

private theorem resolveOperand (env : Locals) (a : Arg) (v : UInt256) (read : a.word env = some v) :
    (operand a).resolve env = some v.toNat := by
  cases a with
  | literal n => have eq : n = v := Option.some.inj read; subst v; rfl
  | signed id neg =>
    have found := (Arg.signed_word.mp read).1
    simp [operand,Operand.resolve,found,Scalar.numeric]
  | «local» id =>
    cases found : env.lookup id with
    | none => simp [Arg.word,found] at read
    | some val =>
      cases val <;> simp [Arg.word,found] at read
      subst v; simp [operand,Operand.resolve,found,Scalar.numeric]

private def expFee : List Arg → Fee
  | [_,p] => .exponent (Gas.baseCost .Osaka .EXP) (operand p)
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
    simp [expFee,Fee.quote,resolveOperand env b y bv,expCost,narrow,guard,show y.toNat < UInt256.size from y.val.isLt]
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
    · rw [dif_pos (show Gas.baseCost .Osaka .EXP ≤ lo.gasAvailable from paid)]
      change DecompilerBase.Formal.finish lo (stepF.stopArith lo (lo.consumeGas base paid) .EXP) = _
      simp only [stepF.stopArith,show lo.stack = x::y::rest from rfl,show lo.fork = .Osaka from r.osaka]
      by_cases fits : extra ≤ s.gasAvailable-base
      · rw [dif_pos (show Gas.expByteCost .Osaka y ≤ (lo.consumeGas base paid).gasAvailable from fits),if_pos (by omega)]
        simp [DecompilerBase.Formal.finish,deduct,raw,State.consumeGas,State.replaceStackAndIncrPC,lo,extra,Nat.sub_sub]
        rfl
      · rw [dif_neg (show ¬ Gas.expByteCost .Osaka y ≤ (lo.consumeGas base paid).gasAvailable from fits),if_neg (by omega)]
        rfl
    · rw [dif_neg (show ¬ Gas.baseCost .Osaka .EXP ≤ lo.gasAvailable from paid),if_neg (by omega)]
      rfl
  high := by
    intro src d s env ks args xs r vals arity
    obtain ⟨x,y,rfl⟩ := pair xs arity
    exact (primArgs (d := d) (ks := ks) r "evm.exp" vals).then (Silent.one (liveStep r rfl))

end Decompiler.High.Flow
