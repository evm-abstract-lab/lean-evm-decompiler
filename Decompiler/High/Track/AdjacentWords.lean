import Decompiler.High.Track.Adjacent

namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open EvmLang.Pure (ScalarKind)
open private Decompiler.High.Track.Fact.one Decompiler.High.Track.Fact.three
  Decompiler.High.Track.Fact.packedWord Decompiler.High.Track.Fact.overlayResult
  from Decompiler.High.Track.Values

-- A simple operand stays admissible with a buffer available and cannot observe it.
mutual
private theorem simple_operand {k : Nat} (e : Expr) (ok : simple k e = true) :
    admissible true k e = true ∧ ∀ l r x, readTerm l x e = readTerm r x e := by
  cases e <;> try contradiction
  case apply op fs es =>
    obtain ⟨unary,args⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨allowed,same⟩ := simple_operands es args
    refine ⟨(Bool.and_eq_true _ _).mpr ⟨unary,allowed⟩,?_⟩
    intro l r x
    rw [readTerm,readTerm,same l r x]
  all_goals exact ⟨ok,fun _ _ _ => rfl⟩
termination_by structural e

private theorem simple_operands {k : Nat} (es : List Expr) (ok : simpleList k es = true) :
    admissibleList true k es = true ∧ ∀ l r x, readTerms l x es = readTerms r x es := by
  cases es with
  | nil => exact ⟨rfl,fun _ _ _ => rfl⟩
  | cons e es =>
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨first,left⟩ := simple_operand e head
    obtain ⟨rest,right⟩ := simple_operands es tail
    refine ⟨(Bool.and_eq_true _ _).mpr ⟨first,rest⟩,?_⟩
    intro l r x
    rw [readTerms,readTerms,left l r x,right l r x]
termination_by structural es
end

/-- Both original overlays and the packed store use the same local bound. -/
theorem words_admissible {p v q w : EvmLang.High.Expr} {k : Nat}
    (simple : Simplify.simpleList k [p,v,q,w] = true) :
    Simplify.admissible true k (put p v) = true ∧
    Simplify.admissible true k (put q w) = true ∧
    Simplify.admissible true k (together p v q w) = true := by
  have ok := (simple_operands _ simple).1
  simp only [admissibleList,Bool.and_eq_true,and_true] at ok
  obtain ⟨hp,hv,hq,hw⟩ := ok
  simp only [put,together,admissible,admissibleList,hp,hv,hq,hw]
  exact ⟨rfl,rfl,rfl⟩

private theorem numeric_kind {v : Scalar} {n : UInt256} (h : v.numeric = some n) :
    ScalarKind v = .number := by
  cases v <;> first | rfl | contradiction

/-- Extend the reversed packed arguments by a single successful full-word write. -/
private theorem put_step {m x p v bs} (hit : fetch m x (put p v) = some (.bytes bs)) :
    ∃ i a, fetch m x p = some i ∧ fetch m x v = some a ∧
      ScalarKind i = .number ∧ ScalarKind a = .number ∧
      ∀ {base prev}, PackedWindow.stores base prev = some m →
        PackedWindow.stores base (a::i::prev) = some ⟨bs.toArray⟩ := by
  obtain ⟨_,i,_,buffer,pos,data,overlay⟩ := Decompiler.High.Track.Fact.three hit
  cases buffer
  obtain ⟨a,arg,pack⟩ := Decompiler.High.Track.Fact.one data
  obtain ⟨word,value,rfl⟩ := Decompiler.High.Track.Fact.packedWord false pack
  obtain ⟨dst,buf,addr,encoded,out⟩ := Decompiler.High.Track.Fact.overlayResult (image := m) overlay
  have eq : IR.be32 word = buf := ByteArray.ext (Array.toList_inj.mp (Scalar.bytes.inj encoded))
  subst buf
  refine ⟨i,a,pos,arg,numeric_kind addr,numeric_kind value,?_⟩
  intro base prev before
  rw [PackedWindow.stores,before,addr,value,Scalar.bytes.inj out,Array.toArray_toList]
  rfl

/-- Both writes commit in source order, including when their byte ranges overlap. -/
theorem accumulates_words {p v q w : EvmLang.High.Expr} {k : Nat}
    (simple : Simplify.simpleList k [p,v,q,w] = true) :
    Accumulates (put p v) (put q w) (together p v q w) := by
  intro m x bs cs first second
  obtain ⟨i,a,hp,hv,ki,ka,write₁⟩ := put_step first
  obtain ⟨j,b,hq,hw,kj,kb,write₂⟩ := put_step second
  have stores : PackedWindow.stores m [i,a,j,b].reverse = some ⟨cs.toArray⟩ :=
    write₂ (write₁ (base := m) (prev := []) rfl)
  have typed : [i,a,j,b].map ScalarKind = List.replicate 4 .number := by
    simp only [List.map_cons,ki,ka,kj,kb]
    rfl
  have packed : pureValues "abi.packed_store" [.uint 256,.uint 256]
      [.bytes m.data.toList,i,a,j,b] = some [.bytes cs.toArray.toList] :=
    packed_store_value (fields := [.uint 256,.uint 256]) rfl typed stores
  rw [List.toList_toArray] at packed
  -- The grouped expression evaluates the second pair against the original buffer.
  simp only [simpleList,admissibleList,Bool.and_eq_true,and_true] at simple
  obtain ⟨_,_,sq,sw⟩ := simple
  unfold fetch at hp hv hq hw ⊢
  rw [← (simple_operand q sq).2 (some (.bytes m.data.toList)) _ x] at hq
  rw [← (simple_operand w sw).2 (some (.bytes m.data.toList)) _ x] at hw
  simp only [together,readTerm,readTerms,hp,hv,hq,hw,bind,Option.pure_def,Option.bind_some,
    oneValue,packed]

end Decompiler.High.Track.Erase
