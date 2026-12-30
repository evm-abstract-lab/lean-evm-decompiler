import Decompiler.High.Track.ChoiceValues

/-!
Two independent result bindings become one triple. A later occurrence
of each old result is resolved to its original name. The additional
Boolean occupies the first removed result's slot and cannot escape
through an unsubstituted reference.
-/
namespace Decompiler.High.Track.Choice
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Decompiler.High.Track.Repeat.valuesRetains from Decompiler.High.Track.RepeatValues

structure Slots where
  first : Nat
  second : Nat
  bit : Nat
  last : Nat
  distinct : first < second
  later : second < bit
  upper : bit < last

namespace Slots
variable (r : Slots) {x y : Locals} (w z : Scalar) (flag : Bool)

def prior : Locals := [(r.first,w),(r.second,z)]
def current : Locals := [(r.first,w),(r.second,z),(r.bit,.boolean flag)]
def orig : Locals := [(r.bit,w),(r.last,z)] ++ r.prior w z
def next : Scope :=
  (({} : Scope).define r.bit (.var r.first)).define r.last (.var r.second)

theorem readBit :
    (r.current w z flag ++ y).lookup r.bit = some (.boolean flag) := by
  have ne := Nat.ne_of_lt (Nat.lt_trans r.distinct r.later)
  have other := Nat.ne_of_lt r.later
  simp [current,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm ne),beq_eq_false_iff_ne.mpr (Ne.symm other)]

theorem earlier (i : Nat) (small : i < r.first) :
    x.lookup i = (r.prior w z ++ x).lookup i := by
  have one := Nat.ne_of_lt small
  have two := Nat.ne_of_lt (Nat.lt_trans small r.distinct)
  simp [prior,List.lookup,beq_eq_false_iff_ne.mpr one,beq_eq_false_iff_ne.mpr two]

theorem apart (eq : Scope.agree {} x y) :
    Apart r.bit (r.prior w z ++ x) (r.current w z flag ++ y) := by
  have base : Apart r.bit x ((r.bit,.boolean flag)::y) := by
    intro i ne
    simp [List.lookup,beq_eq_false_iff_ne.mpr ne,eq.present (Decompiler.High.Track.Repeat.valuesRetains i)]
  exact (base.push r.second z).push r.first w

theorem extend : Extension {} r.next (r.orig w z) (r.current w z flag) where
  table := rfl
  grows := Nat.zero_le _
  left := by
    intro i h
    have := r.distinct
    have := r.later
    have := r.upper
    simp [orig,prior] at h
    change i < r.last+1
    omega
  right := by
    intro i h
    have := r.distinct
    have := r.later
    have := r.upper
    simp [current] at h
    change i < r.last+1
    omega
  nonempty := by simp [orig,prior]
  agrees := by
    intro old new eq i
    have kept := r.apart w z flag eq
    have xy := r.distinct
    have later := r.later
    have upper := r.upper
    simp only [next,Scope.define,Scope.defineAt,LocalTable.get?_insert,LocalTable.get?_empty]
    by_cases last : r.last = i
    · subst i
      simp [compute,readTerm,admissible,orig,current,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm (Nat.ne_of_lt xy)),
        beq_eq_false_iff_ne.mpr (Ne.symm (Nat.ne_of_lt upper))]
      exact ⟨r.last,Nat.le_succ _,Nat.lt_trans later upper⟩
    by_cases bit : r.bit = i
    · subst i
      simp [compute,readTerm,admissible,orig,current,Ne.symm (Nat.ne_of_lt upper)]
      exact ⟨by omega,r.bit,by omega,Nat.lt_trans xy later⟩
    simp only [ite_eq_right last, ite_eq_right bit]
    intro _
    refine ⟨?_, by intro h; contradiction⟩
    rw [← kept i (Ne.symm bit)]
    simp [orig,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm bit),beq_eq_false_iff_ne.mpr (Ne.symm last)]

end Slots
end Decompiler.High.Track.Choice
