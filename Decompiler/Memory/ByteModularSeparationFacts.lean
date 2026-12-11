import Decompiler.Memory.ByteModularSeparation
import Decompiler.Memory.ByteContext

namespace Decompiler.MemoryBytes.ByteModularSeparation

open EvmSemantics

/-- The two cases use ordinary natural intervals; bytes past the word limit
    do not wrap with their start address. Consequently an overlong window is
    explicitly excluded, rather than silently treated as a circular buffer. -/
theorem natural_windows {modulus p d n m : Nat}
    (baseBound : p < modulus) (offsetBound : d < modulus)
    (firstFits : n ≤ d) (secondFits : d+m ≤ modulus) :
    p+n ≤ (p+d)%modulus ∨ (p+d)%modulus+m ≤ p := by
  by_cases wrapped : modulus ≤ p+d
  · have remainder : p+d-modulus < modulus := by omega
    rw [Nat.mod_eq_sub_mod wrapped,Nat.mod_eq_of_lt remainder]
    exact Or.inr (by omega)
  · rw [Nat.mod_eq_of_lt (by omega : p+d < modulus)]
    exact Or.inl (by omega)

theorem separated_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {p n q m : Expr} {pv nv qv mv : UInt256}
    (accepted : separated facts p n q m = true)
    (hp : p.eval env = some pv) (hn : n.eval env = some nv)
    (hq : q.eval env = some qv) (hm : m.eval env = some mv) :
    pv.toNat+nv.toNat ≤ qv.toNat ∨ qv.toNat+mv.toNat ≤ pv.toNat := by
  let displacement := UInt256.sub qv pv
  have sampled : (ByteWordOffset.relative p q).eval env = some displacement := by
    rw [ByteWordOffset.relative_eval]
    simp [Expr.eval,Word.binary,hp,hq,displacement]
  have gap := boundsWith_sound env facts (ByteWordOffset.relative p q) valid sampled
  have left := boundsWith_sound env facts n valid hn
  have right := boundsWith_sound env facts m valid hm
  change _ ≤ displacement.toNat ∧ displacement.toNat ≤ _ at gap
  change _ ≤ nv.toNat ∧ nv.toNat ≤ _ at left
  change _ ≤ mv.toNat ∧ mv.toNat ≤ _ at right
  simp only [separated,Bool.and_eq_true,decide_eq_true_eq] at accepted
  have baseBound : pv.toNat < UInt256.size := pv.val.isLt
  have gapBound : displacement.toNat < UInt256.size := displacement.val.isLt
  have restore : UInt256.add pv displacement = qv := by
    dsimp only [displacement]
    rw [Reading.WordLayout.add_comm,Reading.WordLayout.sub_add_cancel]
  have position : qv.toNat = (pv.toNat+displacement.toNat)%UInt256.size := by
    exact (congrArg UInt256.toNat restore).symm
  rw [position]
  exact natural_windows baseBound gapBound (by omega) (by omega)

theorem disjoint_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {p n q m : Expr} {pv nv qv mv : UInt256}
    (accepted : disjoint facts p n q m = true)
    (hp : p.eval env = some pv) (hn : n.eval env = some nv)
    (hq : q.eval env = some qv) (hm : m.eval env = some mv) :
    pv.toNat+nv.toNat ≤ qv.toNat ∨ qv.toNat+mv.toNat ≤ pv.toNat := by
  simp only [disjoint,Bool.or_eq_true] at accepted
  rcases accepted with forward | reverse
  · exact separated_sound valid forward hp hn hq hm
  · exact (separated_sound valid reverse hq hm hp hn).symm

end Decompiler.MemoryBytes.ByteModularSeparation
