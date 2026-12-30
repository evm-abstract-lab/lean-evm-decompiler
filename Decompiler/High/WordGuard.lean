import EvmLang.Check

/-!
A bound on a raw ABI word is evidence about one comparison. An upper
bound of five can describe a small enumeration, a length, or a numeric
limit. It cannot by itself determine the source type.
-/
namespace Decompiler.High.Layouts
open EvmLang EvmLang.High EvmSemantics

structure WordGuard where
  exclusive : Nat
  below : Bool
  deriving BEq, Inhabited

namespace WordGuard

/-- `below` is the result of the comparison on the arm where the word
    is strictly less than `exclusive`. Keep the endpoint in Nat to avoid
    wrapping at 2^256. -/
def normalize : String → Bool → UInt256 → Option WordGuard
  | "<",true,k | ">",false,k => some ⟨k.toNat,true⟩
  | "<=",true,k | ">=",false,k => some ⟨k.toNat+1,true⟩
  | ">",true,k | "<",false,k => some ⟨k.toNat+1,false⟩
  | ">=",true,k | "<=",false,k => some ⟨k.toNat,false⟩
  | _,_,_ => none

theorem normalize_iff {op : String} {first : Bool} {k : UInt256} {test : WordGuard}
    (h : normalize op first k = some test) (v : UInt256) :
    pureValues op [] (if first then [.uint v,.uint k] else [.uint k,.uint v]) =
      some [.boolean test.below] ↔ v.toNat < test.exclusive := by
  unfold normalize at h
  split at h <;> cases h
  all_goals
    first
    | change some [Scalar.boolean (decide (v.toNat < k.toNat))] = some [.boolean true] ↔ v.toNat < k.toNat
    | change some [Scalar.boolean (decide (v.toNat ≤ k.toNat))] = some [.boolean true] ↔ v.toNat < k.toNat+1
    | change some [Scalar.boolean (decide (k.toNat < v.toNat))] = some [.boolean false] ↔ v.toNat < k.toNat+1
    | change some [Scalar.boolean (decide (k.toNat ≤ v.toNat))] = some [.boolean false] ↔ v.toNat < k.toNat
  all_goals simp <;> omega

/-- Both equality with zero and its complement can be expressed as
    unsigned order comparisons. The original orientation determines
    which Boolean result identifies zero. -/
def isolatesZero (test : WordGuard) := test.exclusive == 1

theorem isolatesZero_iff {op : String} {first : Bool} {k : UInt256} {test : WordGuard}
    (h : normalize op first k = some test) (ok : test.isolatesZero = true) (v : UInt256) :
    pureValues op [] (if first then [.uint v,.uint k] else [.uint k,.uint v]) =
      some [.boolean test.below] ↔ v = 0 := by
  rw [normalize_iff h v,show test.exclusive = 1 from beq_iff_eq.mp ok]
  constructor
  · intro small
    apply congrArg UInt256.mk
    apply Fin.ext
    change v.toNat = 0
    omega
  · intro zero
    subst v
    decide

end WordGuard
end Decompiler.High.Layouts
