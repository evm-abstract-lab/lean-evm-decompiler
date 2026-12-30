import Decompiler.High.Flow.ByteValues
import EvmIR.IR.Scalar

/-!
Offsets and mask complements written in two's complement become short
expressions in the executable language. All laws are about EVM words,
including additions and subtractions that wrap. The source operator and
its gas schedule are unchanged.
-/
namespace Decompiler.High.Flow.SmallConstants
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

structure Form (f : IR.Binary) (a b : Arg) where
  expr : Expr
  eval : ∀ {d src s env x y}, Ready src s → a.word env = some x → b.word env = some y →
    Bytes.Eval d s env expr (.uint (f.apply x y))

private def short (k : UInt256) := UInt256.size - 2^32 ≤ k.toNat
private instance (k : UInt256) : Decidable (short k) := by unfold short; infer_instance

private def amount (k : UInt256) := UInt256.ofNat (UInt256.size - k.toNat)

private theorem amount_nat (k : UInt256) (ok : short k) :
    (amount k).toNat = UInt256.size - k.toNat := by
  change (UInt256.size - k.toNat) % UInt256.size = _
  apply Nat.mod_eq_of_lt
  unfold short UInt256.size at *
  omega

private theorem add_right (x k : UInt256) (ok : short k) :
    x.add k = x.sub (amount k) := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (x.toNat + k.toNat) % UInt256.size =
    (UInt256.size - (amount k).toNat + x.toNat) % UInt256.size
  rw [amount_nat k ok,Nat.sub_sub_self (show k.toNat ≤ UInt256.size from Nat.le_of_lt k.val.isLt),
    Nat.add_comm]

private theorem add_left (k x : UInt256) (ok : short k) :
    k.add x = x.sub (amount k) := by
  rw [← add_right x k ok]
  apply congrArg UInt256.mk
  apply Fin.ext
  change (k.toNat + x.toNat) % UInt256.size = (x.toNat + k.toNat) % UInt256.size
  rw [Nat.add_comm]

private theorem subtract (x k : UInt256) (ok : short k) :
    x.sub k = x.add (amount k) := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (UInt256.size - k.toNat + x.toNat) % UInt256.size =
    (x.toNat + (amount k).toNat) % UInt256.size
  rw [amount_nat k ok,Nat.add_comm]

private theorem complement (k : UInt256) : k.lnot.lnot = k := by
  have fits : k.toNat < UInt256.size := k.val.isLt
  apply congrArg UInt256.mk
  apply Fin.ext
  change (UInt256.size - 1 - ((UInt256.size - 1 - k.toNat) % UInt256.size)) %
    UInt256.size = k.toNat
  rw [Nat.mod_eq_of_lt (show UInt256.size-1-k.toNat < UInt256.size by omega),
    Nat.sub_sub_self (show k.toNat ≤ UInt256.size-1 by omega),Nat.mod_eq_of_lt fits]

/-- A left-aligned byte, four-byte call selector or 20-byte value is
    often pushed with a long run of zero bytes. Restore the alignment
    only after checking the full 256-bit result. In particular a nonzero
    suffix cannot be dropped when it is overwritten by a later store. -/
private structure Aligned (k : UInt256) where
  value : UInt256
  bits : UInt256
  same : value.shiftLeft bits = k

private def padded (k : UInt256) : Bool :=
  2^96 ≤ k.toNat && k.toNat % 2^96 == 0

private def aligned? (k : UInt256) : Option (Aligned k) := do
  guard (padded k)
  let n := if k.toNat % 2^248 == 0 then 248 else if k.toNat % 2^224 == 0 then 224 else 96
  let value := UInt256.ofNat (k.toNat >>> n)
  let bits := UInt256.ofNat n
  if ok : value.shiftLeft bits = k then return ⟨value,bits,ok⟩ else none

private def alignedWord (v : UInt256) : Option (Aligned v) → Expr
  | some p => .apply "<<" [] [.literal (.uint p.value),.literal (.uint p.bits)]
  | none => .literal (.uint v)

private theorem aligned_eval {d src s env} (r : Ready src s) (v : UInt256) (a : Option (Aligned v)) :
    Bytes.Eval d s env (alignedWord v a) (.uint v) := by
  cases a with
  | none => exact Bytes.word (a := .literal v) (v := v) r rfl
  | some p =>
    have step : pureValues "<<" [] [.uint p.value,.uint p.bits] = some [.uint v] := by
      change some [Scalar.uint (p.value.shiftLeft p.bits)] = _
      rw [p.same]
    exact Bytes.binary (name := "<<") (a := .literal (.uint p.value)) (b := .literal (.uint p.bits))
      r (Bytes.word (a := .literal p.value) (v := p.value) r rfl)
      (Bytes.word (a := .literal p.bits) (v := p.bits) r rfl) step

/-- These are pure expressions in the executable AST. The producing
    checkpoint still pays the original price, even when the spelling
    of the operand exposes its alignment or complement. -/
def compactArg : Arg → Expr
  | .literal k =>
    if short k then .apply "evm.not" [] [.literal (.uint k.lnot)]
    else alignedWord k (aligned? k)
  | a => a.expr

private theorem inverted (k : UInt256) :
    pureValues "evm.not" [] [.uint k.lnot] = some [.uint k] := by
  change some [Scalar.uint k.lnot.lnot] = _
  rw [complement]

private theorem bitLiteral {d src s env} (r : Ready src s) (v : UInt256) :
    Bytes.Eval d s env (compactArg (.literal v)) (.uint v) := by
  change Bytes.Eval d s env
    (if short v then .apply "evm.not" [] [.literal (.uint v.lnot)] else alignedWord v (aligned? v)) (.uint v)
  by_cases ok : short v
  · rw [ite_eq_left ok]
    exact Bytes.unary (arg := .literal (.uint v.lnot)) (name := "evm.not") (fields := [])
      r (Bytes.word (a := .literal v.lnot) (v := v.lnot) r rfl) (inverted v)
  · rw [ite_eq_right ok]
    exact aligned_eval r v _

theorem compactArg_eval {d src s env a x} (r : Ready src s) (read : Arg.word env a = some x) :
    Bytes.Eval d s env (compactArg a) (.uint x) := by
  cases a with
  | literal k =>
    have eq : k = x := Option.some.inj read
    subst x
    exact bitLiteral r k
  | _ => exact Bytes.word r read

/-- The field width is in bits. This cast states only the low-bit
    operation, with no assumption about the type of the input. -/
private theorem castValue (x : UInt256) (n : Nat) (lo : 0 < n) (hi : n ≤ 256) :
    pureValues "cast" [.uint n] [.uint x] = some [.uint (.ofNat (x.toNat % 2^n))] := by
  conv => lhs; unfold pureValues valueEval; arg 1; whnf
  simp only [lo,hi,decide_true,Bool.and_self]
  rfl

private theorem narrow (x mask : UInt256) (n : Nat) (width : mask.toNat = 2^n-1) :
    x.land mask = UInt256.ofNat (x.toNat % 2^n) := by
  change UInt256.ofNat (x.toNat &&& mask.toNat) = _
  rw [width,Nat.and_two_pow_sub_one_eq_mod]

private def lowMask (a b : Arg) : Option (Form .and a b) :=
  match (generalizing := true) a,b with
  | .literal m,b =>
    let n := m.toNat.log2 + 1
    if ok : 48 ≤ n ∧ n < 256 ∧ m.toNat = 2^n-1 then
      some ⟨.apply "cast" [.uint n] [b.expr],by
        intro d src s env x y r first second
        have eq : m = x := Option.some.inj first
        subst x
        have flipped : m.land y = y.land m := by
          change UInt256.ofNat (m.toNat &&& y.toNat) = UInt256.ofNat (y.toNat &&& m.toNat)
          rw [Nat.and_comm]
        rw [IR.Binary.apply,flipped,narrow y m n ok.2.2]
        exact Bytes.unary r (Bytes.word r second) (castValue y n (by omega) (by omega))⟩
    else none
  | a,.literal m =>
    let n := m.toNat.log2 + 1
    if ok : 48 ≤ n ∧ n < 256 ∧ m.toNat = 2^n-1 then
      some ⟨.apply "cast" [.uint n] [a.expr],by
        intro d src s env x y r first second
        have eq : m = y := Option.some.inj second
        subst y
        rw [IR.Binary.apply,narrow x m n ok.2.2]
        exact Bytes.unary r (Bytes.word r first) (castValue x n (by omega) (by omega))⟩
    else none
  | _,_ => none

def recover? : (f : IR.Binary) → (a b : Arg) → Option (Form f a b)
  | .add, .literal k, b =>
    if ok : short k then some ⟨.apply "-" [] [b.expr,.literal (.uint (amount k))],by
      intro d src s env x y r first second
      cases first
      rw [IR.Binary.apply,add_left k y ok]
      exact Bytes.binary r (Bytes.word r second) (Bytes.word (a := .literal (amount k)) r rfl) rfl⟩
    else none
  | .add, a, .literal k =>
    if ok : short k then some ⟨.apply "-" [] [a.expr,.literal (.uint (amount k))],by
      intro d src s env x y r first second
      cases second
      rw [IR.Binary.apply,add_right x k ok]
      exact Bytes.binary r (Bytes.word r first) (Bytes.word (a := .literal (amount k)) r rfl) rfl⟩
    else none
  | .sub, a, .literal k =>
    if ok : short k then some ⟨.apply "+" [] [a.expr,.literal (.uint (amount k))],by
      intro d src s env x y r first second
      cases second
      rw [IR.Binary.apply,subtract x k ok]
      exact Bytes.binary r (Bytes.word r first) (Bytes.word (a := .literal (amount k)) r rfl) rfl⟩
    else none
  | .and, a, b => lowMask a b
  | _, _, _ => none

end Decompiler.High.Flow.SmallConstants
