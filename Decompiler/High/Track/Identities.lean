import Decompiler.High.Track.Derive

/-!
An earlier load or cursor update can make one operand exact while the
other stays dynamic. Only inspect atoms. In particular, replacing a use
of a sampled word never drops the binding that performed the sample.
-/
namespace Decompiler.High.Track
open EvmLang EvmLang.High EvmSemantics Simplify
open private Decompiler.High.Track.Fact.two from Decompiler.High.Track.Values

namespace Identities

private inductive Choice where
  | left | right | zero

private def Choice.pick {α : Type} (c : Choice) (a b zero : α) : α :=
  match c with
  | .left => a
  | .right => b
  | .zero => zero

private abbrev Rule (op : String) (l r : Info) :=
  {c : Choice // ∀ x y, l.matches (.uint x) → r.matches (.uint y) →
    oneValue op [] [.uint x,.uint y] = some (.uint (c.pick x y 0))}

private def right? (l r : Info) {op : String} (n : UInt256) (c : Choice)
    (law : ∀ x, oneValue op [] [.uint x,.uint n] = some (.uint (c.pick x n 0))) :
    Option (Rule op l r) :=
  if h : r.word? = some n then some ⟨c,by
    intro x y _ hy
    cases Scalar.uint.inj (Info.known hy h)
    exact law x⟩
  else none

private def left? (l r : Info) {op : String} (n : UInt256) (c : Choice)
    (law : ∀ y, oneValue op [] [.uint n,.uint y] = some (.uint (c.pick n y 0))) :
    Option (Rule op l r) :=
  if h : l.word? = some n then some ⟨c,by
    intro x y hx _
    cases Scalar.uint.inj (Info.known hx h)
    exact law y⟩
  else none

private theorem reduced {n : Nat} (x : UInt256) (h : n = x.toNat) :
    some (Scalar.uint (UInt256.ofNat n)) = some (.uint x) := by
  rw [h]
  unfold UInt256.ofNat UInt256.toNat
  simp

private theorem same (x y : UInt256) (h : x.toNat = y.toNat) :
    some (Scalar.uint x) = some (.uint y) :=
  congrArg (fun v => some (Scalar.uint (UInt256.mk v))) (Fin.ext h)

private theorem signedRoundTrip (x : UInt256) : UInt256.ofSignedInt x.toSignedNat = x := by
  have small : (x.toNat : Int) < UInt256.size := Int.ofNat_lt.mpr x.val.isLt
  have rem := Int.emod_eq_of_lt (Int.natCast_nonneg x.toNat) small
  unfold UInt256.ofSignedInt UInt256.toSignedNat
  dsimp only
  split <;> simp only [Int.sub_emod_right,rem,Int.toNat_natCast] <;>
    simp [UInt256.ofNat,UInt256.toNat]

private def allBits := UInt256.ofNat (UInt256.size-1)

private theorem fullMask (x : UInt256) : x.toNat &&& allBits.toNat = x.toNat :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (n := 256) x.val.isLt

private def rule? (l r : Info) : (op : String) → Option (Rule op l r)
  | "+" => right? l r 0 .left (fun x => by exact reduced x (Nat.add_zero x.toNat)) <|>
           left? l r 0 .right (fun x => by exact reduced x (Nat.zero_add x.toNat))
  | "-" => right? l r 0 .left (fun x => same (x-0) x (by
      change (UInt256.size-0+x.toNat)%UInt256.size = x.toNat
      rw [Nat.sub_zero,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
      exact Nat.mod_eq_of_lt x.val.isLt))
  | "*" => right? l r 1 .left (fun x => by exact reduced x (Nat.mul_one x.toNat)) <|>
           left? l r 1 .right (fun x => by exact reduced x (Nat.one_mul x.toNat)) <|>
           right? l r 0 .zero (fun x => by exact reduced 0 (Nat.mul_zero x.toNat)) <|>
           left? l r 0 .zero (fun x => by exact reduced 0 (Nat.zero_mul x.toNat))
  | "/" => right? l r 1 .left (fun x => by exact same (x/1) x (Nat.div_one x.toNat)) <|>
           right? l r 0 .zero (fun _ => rfl)
  | "%" => right? l r 0 .zero (fun _ => rfl) <|>
           right? l r 1 .zero (fun x => by exact same (x%1) 0 (Nat.mod_one x.toNat))
  | "&" => right? l r 0 .zero (fun x => by exact reduced 0 (Nat.and_zero x.toNat)) <|>
           left? l r 0 .zero (fun x => by exact reduced 0 (Nat.zero_and x.toNat)) <|>
           right? l r allBits .left (fun x => by exact reduced x (fullMask x)) <|>
           left? l r allBits .right (fun x => by exact reduced x ((Nat.and_comm ..).trans (fullMask x)))
  | "|" => right? l r 0 .left (fun x => by exact reduced x (Nat.or_zero x.toNat)) <|>
           left? l r 0 .right (fun x => by exact reduced x (Nat.zero_or x.toNat))
  | "^" => right? l r 0 .left (fun x => by exact reduced x (Nat.xor_zero x.toNat)) <|>
           left? l r 0 .right (fun x => by exact reduced x (Nat.zero_xor x.toNat))
  | "<<" => right? l r 0 .left (fun x =>
      reduced x (n := (x.toNat <<< 0) % UInt256.size) (by
        rw [Nat.shiftLeft_zero]; exact Nat.mod_eq_of_lt x.val.isLt))
  | ">>" => right? l r 0 .left (fun x => reduced x (n := x.toNat >>> 0) Nat.shiftRight_zero)
  -- SAR uses the EVM order (count, value) and returns an unsigned word.
  | "evm.sar" => left? l r 0 .right (fun x => by
      change some (Scalar.uint (UInt256.ofSignedInt (x.toSignedNat / 1))) = some (.uint x)
      rw [Int.ediv_one,signedRoundTrip])
  | "evm.sdiv" => right? l r 0 .zero (fun _ => rfl) <|>
      right? l r 1 .left (fun x => by
        change some (Scalar.uint (UInt256.ofSignedInt (x.toSignedNat.tdiv 1))) = some (.uint x)
        rw [Int.tdiv_one,signedRoundTrip])
  | "evm.smod" => right? l r 0 .zero (fun _ => rfl) <|>
      right? l r 1 .zero (fun x => by
        change some (Scalar.uint (UInt256.ofSignedInt (x.toSignedNat.tmod 1))) = some (.uint 0)
        rw [Int.tmod_one]; rfl)
  | _ => none

private def binary? (q : Context) (op : String) (a b : EvmLang.High.Expr) :
    Option (InputValue q (.apply op [] [a,b])) := do
  let l := Fact.atom q a
  let r := Fact.atom q b
  if typed : l.info.isUnsigned ∧ r.info.isUnsigned then
    guard (l.info.word?.isSome || r.info.word?.isSome)
    let ⟨c,law⟩ ← rule? l.info r.info op
    if ok : admissible true limit (.apply op [] [a,b]) then
      return ⟨c.pick l.info r.info (.word 0),c.pick a b (.literal (.uint 0)),1,
        Prefix.pure ok (limit' := limit) (by
          simp only [admissible,admissibleList,Bool.and_eq_true] at ok
          cases c
          · exact ok.2.1
          · exact ok.2.2.1
          · rfl) (by
          intro m env v pre hit
          obtain ⟨i,j,first,last,result⟩ := Decompiler.High.Track.Fact.two hit
          have hi := l.sound pre first
          have hj := r.sound pre last
          obtain ⟨x,rfl⟩ := Info.uint typed.1 hi
          obtain ⟨y,rfl⟩ := Info.uint typed.2 hj
          rw [law x y hi hj] at result
          cases result
          cases c
          · exact ⟨first,pre,_,rfl,hi⟩
          · exact ⟨last,pre,_,rfl,hj⟩
          · exact ⟨rfl,pre,_,rfl,rfl⟩)⟩
    else none
  else none

end Identities

/-- Reuse an unsigned atom or return an exact zero after propagation. -/
def identity? (q : Context) : (e : EvmLang.High.Expr) → Option (InputValue q e)
  | .apply op [] [a,b] => Identities.binary? q op a b
  | _ => none

private theorem atomShape {q : Context} {e : EvmLang.High.Expr}
    (h : (Fact.atom q e).info.isUnsigned) :
    (∃ n, e = .var n) ∨ ∃ w, e = .literal (.uint w) := by
  cases e <;> try contradiction
  case var => exact .inl ⟨_,rfl⟩
  case literal v => cases v <;> first | contradiction | exact .inr ⟨_,rfl⟩

/-- Every success removes an application and counts exactly one edit. -/
theorem identity?_edit {q e} {v : InputValue q e} (h : identity? q e = some v) :
    v.edits = 1 ∧ v.output ≠ e ∧
      ((∃ n, v.output = .var n) ∨ ∃ w, v.output = .literal (.uint w)) := by
  unfold identity? at h
  split at h <;> try contradiction
  unfold Identities.binary? at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i typed
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨c,_⟩,_,hit⟩ := h
  dsimp only at hit
  split at hit <;> try contradiction
  cases hit
  refine ⟨rfl,?_⟩
  suffices shape : (∃ n, _ = EvmLang.High.Expr.var n) ∨ ∃ w, _ = EvmLang.High.Expr.literal (.uint w) from
    ⟨by rcases shape with ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [eq] <;> simp,shape⟩
  cases c
  · exact atomShape typed.1
  · exact atomShape typed.2
  · exact .inr ⟨_,rfl⟩

end Decompiler.High.Track
