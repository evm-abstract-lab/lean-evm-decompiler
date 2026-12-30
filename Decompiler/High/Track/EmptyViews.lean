import Decompiler.High.Track.Output

/-!
A padded window on an empty image consists entirely of zeros, even at
a dynamic offset. Only rewrite the terminal expression. The enclosing
price list still checks and charges the original memory range.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Fact.one Fact.three from Decompiler.High.Track.Values

namespace EmptyViews
variable {P : Pre} {pos len : Expr} {x : Locals} {v : Scalar}

/-- Keep the width symbolic. Even a literal width can be a full EVM word. -/
def payload (len : Expr) : Expr :=
  if len = .literal (.uint 0) ∨ len = .literal (.sint 0) then .literal (.bytes [])
  else .apply "bytes.zeros" [] [len]

private theorem payload_value (len : Expr) :
    fetch .empty x (payload len) = fetch .empty x (.apply "bytes.zeros" [] [len]) := by
  unfold payload
  split
  · rename_i zero
    rcases zero with rfl | rfl <;> rfl
  · rfl

private theorem padded (p n : Nat) :
    Octets.padded [] p n = List.replicate n 0 := by
  simp [Octets.padded,List.map_const']

private theorem zeros {p n : Scalar}
    (hit : oneValue "slice_zero_padded" [] [.bytes [],p,n] = some v) :
    ∃ bs, v = .bytes bs ∧ oneValue "bytes.zeros" [] [n] = some (.bytes bs) := by
  cases p <;> try contradiction
  all_goals cases n <;> try contradiction
  all_goals
    rename_i off count
    change some (Scalar.bytes (Octets.padded [] off.toNat count.toNat)) = some v at hit
    rw [padded] at hit
    exact ⟨_,(Option.some.inj hit).symm,rfl⟩

private theorem window
    (hit : fetch .empty x (.apply "slice_zero_padded" [] [.buffer,pos,len]) = some v) :
    ∃ bs, v = .bytes bs ∧ fetch .empty x (payload len) = some (.bytes bs) := by
  obtain ⟨_,p,n,base,_,width,cut⟩ := Fact.three hit
  cases base
  obtain ⟨bs,rfl,same⟩ := zeros (p := p) (n := n) cut
  refine ⟨bs,rfl,?_⟩
  rw [payload_value]
  unfold fetch at width ⊢
  rw [readTerm,readTerms,width]
  exact same

/-- A successful word load needs no information about the offset. -/
theorem load_zero {m : ByteArray} (empty : m = .empty)
    (hit : fetch m x (.apply "unpack_bytes" [.uint 256]
      [.apply "slice_zero_padded" [] [.buffer,pos,.literal (.uint 32)]]) = some v) :
    v = .uint 0 := by
  subst m
  obtain ⟨_,read,answer⟩ := Fact.one hit
  obtain ⟨bs,rfl,width⟩ := window read
  rw [payload_value] at width
  let data : ByteArray := ⟨(List.replicate 32 0).toArray⟩
  have eq : some (Bytes.snapshot data) = some (.bytes bs) := width
  rw [← Option.some.inj eq,oneValue,Bytes.unpackWord_value data (by simp [data,ByteArray.size]),
    Data.Bytes.bytesToBigEndianNat,Proof.Memory.list_eq] at answer
  exact (Option.some.inj answer).symm

private theorem terminal {dead name e f k}
    (endOp : name = "return" ∨ name = "revert")
    (old : admissible true k e = true) (new : admissible true k f = true)
    (same : ∀ {m x v}, P m x → fetch m x e = some v →
      ∃ bs, v = .bytes bs ∧ fetch m x f = some (.bytes bs)) :
    Tail dead P (Erase.output name e) (Erase.output name f) := by
  intro src d s x a b r pre _
  cases hit : fetch s.memory x e with
  | none =>
    refine Run.left (a := machine s x a (.args (.prim name []) [] [e])) r.live
      (.one (liveStep r rfl)) ?_
    have run := evaluateList (limit := k) (d := d) true x a r.live (.prim name []) [] [e]
      ((Bool.and_eq_true _ _).mpr ⟨old,rfl⟩)
    have miss : readTerm (image s true) x e = none := hit
    rw [readTerms,miss] at run
    obtain ⟨_,path,live,bad⟩ := run
    exact Run.stopped r.live path live bad
  | some v =>
    obtain ⟨_,rfl,right⟩ := same pre hit
    exact Erase.deliver (m := s.memory) r endOp old new hit right

structure Edit (P : Pre) (source : Expr) where
  output : Expr
  correct : ∀ {dead}, Tail dead P source output

/-- Both operands must evaluate silently. A successful source read fixes
    the exact bytes delivered to the original RETURN or REVERT. -/
def rewrite? (empty : ∀ {m x}, P m x → m = .empty) : (e : Expr) → Option (Edit P e)
  | .apply name [] [.apply "slice_zero_padded" [] [.buffer,pos,len]] =>
    if ok : (name = "return" ∨ name = "revert") ∧
        admissible true limit pos ∧ admissible true limit len then
      some ⟨.apply name [] [payload len],by
        intro dead
        refine terminal (k := limit) ok.1 ?_ ?_ ?_
        · simp [admissible,admissibleList,ok.2.1,ok.2.2,
            show unaryOutput "slice_zero_padded" [] = true from rfl]
        · unfold payload
          split
          · rfl
          · simp [admissible,admissibleList,ok.2.2,show unaryOutput "bytes.zeros" [] = true from rfl]
        · intro m x v pre hit
          rw [empty pre] at hit ⊢
          exact window hit⟩
    else none
  | _ => none

theorem rewrite?_output (empty : ∀ {m x}, P m x → m = .empty) {name : String}
    (endOp : name = "return" ∨ name = "revert")
    (start : admissible true limit pos = true) (size : admissible true limit len = true) :
    (rewrite? (P := P) empty (.apply name [] [.apply "slice_zero_padded" [] [.buffer,pos,len]])).map
      Edit.output = some (.apply name [] [payload len]) := by
  rw [rewrite?,dite_eq_left ⟨endOp,start,size⟩]
  rfl

end EmptyViews
end Decompiler.High.Track
