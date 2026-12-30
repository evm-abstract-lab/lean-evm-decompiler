import Decompiler.High.Track.SegmentSteps
import Decompiler.High.Track.Values

/-!
A checked, post-tested loop can fill a sequence of words without touching
the bytes before its initial destination. The source index may wrap and
the load can fail. A further iteration requires a successful comparison
against a limit with room for the next increment.
-/
namespace Decompiler.High.Track.WordFill
open EvmLang EvmLang.High EvmSemantics EVM Flow
open Simplify (admissible admissibleList readTerm readTerms oneValue)
open private Fact.two from Decompiler.High.Track.Values

structure Row where
  read : String
  stride : UInt256
  sample : List Fee
  store : List Fee
  index : List Fee
  cursor : List Fee
  check : List Fee

def outputs (p : Nat) : EvmLang.High.Expr := .tuple [.var (p+6),.var (p+5)]

def Row.data (r : Row) (p last : Nat) : EvmLang.High.Expr :=
  .bind false [some (p+4)] (.meter r.sample (.apply r.read [] [.var (p+1)])) <|
  .seq (.meter r.store (.setBuffer (.apply "overlay" []
    [.buffer,.var p,.apply "pack_bytes" [.uint 256] [.var (p+4)]]))) <|
  .bind false [some (p+5)] (.meter r.index (.apply "+" [] [.literal (.uint r.stride),.var (p+1)])) <|
  .bind false [some (p+6)] (.meter r.cursor (.apply "+" [] [.literal (.uint 32),.var p])) <|
  .meter r.check (.branch (.apply ">" [] [.var last,.var (p+6)])
    (outputs p) (.exitLoop (outputs p)))

def Space (x : Locals) (last : Nat) :=
  ∀ v, x.lookup last = some v → ∃ w : UInt256, v = .uint w ∧ w.toNat+32 ≤ UInt256.size

theorem skip {k j : Nat} {x : Locals} {v : Scalar} (ok : k < j) :
    ((j,v)::x).lookup k = x.lookup k := by
  simp [List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt ok)]

private theorem add {m : ByteArray} {x : Locals} {p : Nat} {a : UInt256}
    (hit : x.lookup p = some (.uint a)) :
    fetch m x (.apply "+" [] [.literal (.uint 32),.var p]) = some (.uint (UInt256.add 32 a)) := by
  simp only [fetch,readTerm,readTerms,hit]
  rfl

private theorem below {m : ByteArray} {y : Locals} {p last : Nat} {b : UInt256}
    (space : Space y last) (known : y.lookup p = some (.uint b))
    (yes : fetch m y (.apply ">" [] [.var last,.var p]) = some (.boolean true)) :
    b.toNat+32 < UInt256.size := by
  obtain ⟨u,v,first,second,cmp⟩ := Fact.two yes
  obtain ⟨end_,rfl,ok⟩ := space u first
  cases Option.some.inj (second.symm.trans known)
  change some (Scalar.boolean (decide (b.toNat < end_.toNat))) = some (.boolean true) at cmp
  have lt := of_decide_eq_true (Scalar.boolean.inj (Option.some.inj cmp))
  omega

private theorem deliver {m : ByteArray} {x : Locals} {p : Nat} {a b : Scalar}
    {Q : Post} {K : OnTransfer}
    (h : Q m ((p+6,a)::(p+5,b)::x) [a,b]) :
    Segment m ((p+6,a)::(p+5,b)::x) (outputs p) Q K := by
  apply Segment.tuple (limit := p+7)
  · simp [admissibleList,admissible]
  intro vs read
  have val : readTerms (some (.bytes m.data.toList)) ((p+6,a)::(p+5,b)::x)
      [.var (p+6),.var (p+5)] = some [a,b] := by
    simp [readTerms,readTerm,List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self p))]
  cases Option.some.inj (read.symm.trans val)
  exact h

theorem data {m : ByteArray} {x : Locals} {p last : Nat} {r : Row} {Q : Post} {K : OnTransfer}
    {a : UInt256} (safe : independent r.read = true) (early : last < p) (space : Space x last)
    (hit : x.lookup p = some (.uint a))
    (more : ∀ (w : UInt256) (v : Scalar), (UInt256.add 32 a).toNat+32 < UInt256.size →
      Q (MachineState.writeBytes m (IR.be32 w) a.toNat) x [.uint (UInt256.add 32 a),v])
    (done : ∀ (w : UInt256) vs, K (MachineState.writeBytes m (IR.be32 w) a.toNat) x (some vs)) :
    Segment m x (r.data p last) Q K := by
  unfold Row.data
  apply Segment.bindRead (k := p+7)
  · simp [admissibleList,admissible]
  · exact safe
  intro v
  apply Segment.putWord (addr := a)
  · rw [skip (by omega : p < p+4)]
    exact hit
  intro w
  apply Segment.bindTerm (k := p+7)
  · simp only [admissible,admissibleList]
    have ok : p+1 < p+7 := by omega
    simp only [ok,decide_true]; rfl
  intro u _
  apply Segment.bindTerm (k := p+7)
  · simp only [admissible,admissibleList]
    have ok : p < p+7 := by omega
    simp only [ok,decide_true]; rfl
  intro next result
  have cursor : ((p+5,u)::(p+4,v)::x).lookup p = some (.uint a) := by
    rw [skip (by omega : p < p+5),skip (by omega : p < p+4)]
    exact hit
  cases Option.some.inj (result.symm.trans (add cursor))
  apply Segment.choose (k := p+7)
  · have h : last < p+7 := by omega
    simp only [admissible,admissibleList,h,decide_true,Nat.lt_succ_self]
    rfl
  · intro yes
    have fits := below (b := UInt256.add 32 a) (by
      intro val key
      rw [skip (by omega : last < p+6),skip (by omega : last < p+5),skip (by omega : last < p+4)] at key
      exact space val key) (by simp [List.lookup]) yes
    apply deliver
    exact more w u fits
  · intro _
    apply Segment.exitLoop (R := fun t y vs =>
      Segment.unwind 1 (Segment.unwind 1 (Segment.unwind 1 K)) t y (some vs))
    · apply deliver
      exact done w _
    · exact fun h => h

end Decompiler.High.Track.WordFill
