import Decompiler.High.Flow.BoundsCompile

/-!
Prove interval transfers on mathematical endpoints, then project back
to a word. Handle intervals wholly in the first or second period
modulo 2^256. A larger product or an interval straddling a wrap keeps
the ordinary expression without the proposed bound.
-/
namespace Decompiler.High.Flow.Bounds
open EvmSemantics EVM
open Dispatcher (Valid)

private structure Range (op : IR.Binary) (a b : Arg) where
  lo : Nat
  hi : Nat
  holds : ∀ {env x y}, a.word env = some x → b.word env = some y →
    lo ≤ (op.apply x y).toNat ∧ (op.apply x y).toNat < hi

/-- The endpoint `last` is inclusive. In particular a sum equal to one
    full period belongs to the next interval, even for a singleton. -/
private def project {a b} (op : IR.Binary) (lo last : Nat)
    (raw : ∀ {env x y}, Arg.word env a = some x → Arg.word env b = some y →
      ∃ r, lo ≤ r ∧ r ≤ last ∧ (op.apply x y).toNat = r % UInt256.size) :
    Option (Range op a b) :=
  if small : last < UInt256.size then
    some ⟨lo,last+1,by
      intro env x y va vb
      obtain ⟨r,l,h,eq⟩ := raw va vb
      rw [eq,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h small)]
      exact ⟨l,Nat.lt_succ_of_le h⟩⟩
  else if once : UInt256.size ≤ lo ∧ last < 2*UInt256.size then
    some ⟨lo-UInt256.size,last-UInt256.size+1,by
      intro env x y va vb
      obtain ⟨r,l,h,eq⟩ := raw va vb
      rw [eq,Nat.mod_eq_sub_mod (show UInt256.size ≤ r by omega),
        Nat.mod_eq_of_lt (show r-UInt256.size < UInt256.size by omega)]
      omega⟩
  else none

private def last (a : Arg) := (interval a).2 - 1

private theorem endpoints {env a x} (read : Arg.word env a = some x) :
    (interval a).1 ≤ x.toNat ∧ x.toNat ≤ last a :=
  ⟨(within read).1,Nat.le_sub_one_of_lt (within read).2⟩

private def sum (a b : Arg) : Option (Range .add a b) :=
  project .add ((interval a).1 + (interval b).1) (last a + last b) (by
    intro env x y va vb
    exact ⟨x.toNat+y.toNat,
      Nat.add_le_add (endpoints va).1 (endpoints vb).1,
      Nat.add_le_add (endpoints va).2 (endpoints vb).2,rfl⟩)

private def difference (a b : Arg) : Option (Range .sub a b) :=
  project .sub (UInt256.size - last b + (interval a).1) (UInt256.size - (interval b).1 + last a) (by
    intro env x y va vb
    exact ⟨UInt256.size-y.toNat+x.toNat,
      Nat.add_le_add (Nat.sub_le_sub_left (endpoints vb).2 _) (endpoints va).1,
      Nat.add_le_add (Nat.sub_le_sub_left (endpoints vb).1 _) (endpoints va).2,rfl⟩)

private def product (a b : Arg) : Option (Range .mul a b) :=
  project .mul ((interval a).1 * (interval b).1) (last a * last b) (by
    intro env x y va vb
    exact ⟨x.toNat*y.toNat,
      Nat.mul_le_mul (endpoints va).1 (endpoints vb).1,
      Nat.mul_le_mul (endpoints va).2 (endpoints vb).2,rfl⟩)

private def shifted (k : UInt256) (b : Arg) (small : k.toNat < 256) :
    Option (Range .shl (.literal k) b) :=
  project .shl ((interval b).1 * 2^k.toNat) (last b * 2^k.toNat) (by
    intro env x y va vb
    cases va
    refine ⟨y.toNat * 2^k.toNat, Nat.mul_le_mul_right _ (endpoints vb).1,
      Nat.mul_le_mul_right _ (endpoints vb).2,?_⟩
    change (y.shiftLeft k).toNat = _
    simp only [UInt256.shiftLeft,ite_eq_right (Nat.not_le.mpr small),Nat.shiftLeft_eq]
    exact Nat.mod_mod ..)

private def compact : Arg → Bool
  | .bounded .. | .literal .. => true
  | _ => false

private def install {src pc port a b} (op : IR.Binary) (range : Range op a b)
    (rest : List Arg) (site : Valid src pc (binaryRule op).op none)
    (arity : (binaryRule op).op.popArity = 2) (push : (binaryRule op).op.pushArity = 1)
    (room : rest.length+1 ≤ 1024) (fresh : Nat) (free : Fresh fresh rest) (safe : floor port ≤ fresh) :
    Step src pc (a::b::rest) port :=
  ⟨.bounded fresh range.lo range.hi::rest,true,fun tail =>
    calculationAs (binaryRule op).metered site [a,b] rest arity.symm
      (by simp only [Operator.metered,List.length_append,List.length_cons,List.length_nil,push,arity]; omega)
      fresh free safe (.bounded fresh range.lo range.hi) (by
        intro env xs read
        rw [arguments_cons,arguments_cons] at read
        cases av : a.word env <;> simp [av] at read
        cases bv : b.word env <;> simp [bv,arguments] at read
        subst xs
        exact Arg.bounded_word.mpr ⟨by simp [List.lookup],range.holds av bv⟩) tail⟩

/-- Restrict the extra arithmetic to operands with known bounds. A pair
    of literals still goes directly to exact evaluation. -/
def propagated? {src pc op port} (slots : List Arg) (site : Valid src pc op none)
    (fresh : Nat) (safe : floor port ≤ fresh) : Option (Step src pc slots port) := do
  guard (op == .ADD || op == .SUB || op == .MUL || op == .SHL)
  match h : slots with
  | a::b::rest =>
    guard (compact a && compact b && (a.binding.isSome || b.binding.isSome))
    if ok : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
      match ho : op with
      | .StopArith .ADD =>
        return h ▸ install .add (← sum a b) rest (by rw [ho] at site; exact site) rfl rfl ok.1 fresh ok.2 safe
      | .StopArith .SUB =>
        return h ▸ install .sub (← difference a b) rest (by rw [ho] at site; exact site) rfl rfl ok.1 fresh ok.2 safe
      | .StopArith .MUL =>
        return h ▸ install .mul (← product a b) rest (by rw [ho] at site; exact site) rfl rfl ok.1 fresh ok.2 safe
      | .CompBit .SHL =>
        match ha : a with
        | .literal k =>
          if fits : k.toNat < 256 then
            let result ← shifted k b fits
            return h ▸ (ha ▸ install .shl result rest (by rw [ho] at site; exact site) rfl rfl ok.1 fresh ok.2 safe)
          else none
        | _ => none
      | _ => none
    else none
  | _ => none

end Decompiler.High.Flow.Bounds
