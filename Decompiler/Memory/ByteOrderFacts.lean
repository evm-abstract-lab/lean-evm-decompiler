import Decompiler.Memory.ByteOrder
import Decompiler.Memory.ByteContext
import Decompiler.Memory.ByteQueryFacts

namespace Decompiler.MemoryBytes.ByteOrder

open EvmSemantics

theorem core_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {left right : Expr} {a b : UInt256}
    (checked : core facts left right = true)
    (ha : left.eval env = some a) (hb : right.eval env = some b) :
    a.toNat ≤ b.toNat := by
  simp only [core,BoundsQuery.core,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
  rcases checked with (same | interval) | offset
  · have equal : a = b := Option.some.inj (ha.symm.trans (same ▸ hb))
    simp [equal]
  · have first := boundsWith_sound env facts left valid ha
    have last := boundsWith_sound env facts right valid hb
    change _ ≤ a.toNat ∧ a.toNat ≤ _ at first
    change _ ≤ b.toNat ∧ b.toNat ≤ _ at last
    omega
  · let displacement := UInt256.sub b a
    have actual : (gap left right).eval env = some displacement := by
      rw [gap_eval]
      simp [Expr.eval,Word.binary,ha,hb,displacement]
    have gap := boundsWith_sound env facts (gap left right) valid actual
    have first := boundsWith_sound env facts left valid ha
    change _ ≤ displacement.toNat ∧ displacement.toNat ≤ _ at gap
    change _ ≤ a.toNat ∧ a.toNat ≤ _ at first
    have nowrap : a.toNat+displacement.toNat < UInt256.size := by omega
    have restore : UInt256.add a displacement = b := by
      dsimp only [displacement]
      rw [Reading.WordLayout.add_comm,Reading.WordLayout.sub_add_cancel]
    have position : b.toNat = a.toNat+displacement.toNat := by
      have same := (congrArg UInt256.toNat restore).symm
      change b.toNat = (a.toNat+displacement.toNat)%UInt256.size at same
      simpa only [Nat.mod_eq_of_lt nowrap] using same
    omega

theorem through_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {first last : Expr} {a b : UInt256} {fact : Fact}
    (member : fact ∈ facts) (checked : through facts first last fact = true)
    (ha : first.eval env = some a) (hb : last.eval env = some b) :
    a.toNat ≤ b.toNat := by
  rcases fact with ⟨expression,range⟩
  cases expression with
  | binary opcode left right =>
      by_cases less : opcode = 0x10
      · subst opcode
        simp only [through,BoundsQuery.through,Bool.and_eq_true,beq_iff_eq] at checked
        obtain ⟨⟨⟨⟨zero,totalLeft⟩,totalRight⟩,beginning⟩,ending⟩ := checked
        obtain ⟨x,hx⟩ := ByteQuery.scalarTotal_sound env left totalLeft
        obtain ⟨y,hy⟩ := ByteQuery.scalarTotal_sound env right totalRight
        have evaluated : (Expr.binary 0x10 left right).eval env = some (UInt256.lt x y) := by
          simp [Expr.eval,Word.binary,hx,hy]
        have inside := valid _ _ member _ evaluated
        change range.lo ≤ (UInt256.lt x y).toNat ∧ (UInt256.lt x y).toNat ≤ range.hi at inside
        have order : y.toNat ≤ x.toNat := by
          by_cases lt : x.toNat < y.toNat
          · simp [UInt256.lt,lt,zero,show (UInt256.ofNat 1).toNat = 1 from rfl] at inside
          · omega
        have before := core_sound valid beginning ha hy
        have after := core_sound valid ending hx hb
        omega
      · simp [through,BoundsQuery.through,less] at checked
  | _ => simp [through,BoundsQuery.through] at checked

theorem atMost_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {left right : Expr} {a b : UInt256}
    (checked : atMost facts left right = true)
    (ha : left.eval env = some a) (hb : right.eval env = some b) :
    a.toNat ≤ b.toNat := by
  simp only [atMost,BoundsQuery.atMost,Bool.or_eq_true,List.any_eq_true] at checked
  rcases checked with direct | ⟨fact,member,through⟩
  · exact core_sound valid direct ha hb
  · exact through_sound valid member through ha hb

theorem before_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {start size next : Expr} {p n q : UInt256}
    (checked : before facts start size next = true)
    (hp : start.eval env = some p) (hn : size.eval env = some n)
    (hq : next.eval env = some q) : p.toNat+n.toNat ≤ q.toNat := by
  simp only [before,BoundsQuery.before,Bool.and_eq_true,decide_eq_true_eq] at checked
  have point := boundsWith_sound env facts start valid hp
  have width := boundsWith_sound env facts size valid hn
  change _ ≤ p.toNat ∧ p.toNat ≤ _ at point
  change _ ≤ n.toNat ∧ n.toNat ≤ _ at width
  have nowrap : p.toNat+n.toNat < UInt256.size := by omega
  have evaluated : (Expr.binary 1 start size).eval env = some (UInt256.add p n) := by
    simp [Expr.eval,Word.binary,hp,hn]
  have order := atMost_sound valid checked.2 evaluated hq
  change (p.toNat+n.toNat)%UInt256.size ≤ q.toNat at order
  simpa only [Nat.mod_eq_of_lt nowrap] using order

theorem disjoint_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {p n q m : Expr} {pv nv qv mv : UInt256}
    (checked : disjoint facts p n q m = true)
    (hp : p.eval env = some pv) (hn : n.eval env = some nv)
    (hq : q.eval env = some qv) (hm : m.eval env = some mv) :
    pv.toNat+nv.toNat ≤ qv.toNat ∨ qv.toNat+mv.toNat ≤ pv.toNat := by
  simp only [disjoint_eq_reference,Bool.or_eq_true] at checked
  rcases checked with forward | backward
  · exact Or.inl (before_sound valid forward hp hn hq)
  · exact Or.inr (before_sound valid backward hq hm hp)

end Decompiler.MemoryBytes.ByteOrder
