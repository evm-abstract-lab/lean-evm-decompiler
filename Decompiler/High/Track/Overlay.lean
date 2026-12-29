import Decompiler.High.Track.Writes
import Decompiler.High.Track.Need
import Decompiler.High.Track.Values
import Decompiler.High.Track.Reads

/-! Transfer demands across ordinary MSTORE and MSTORE8 images. -/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Track.Fact.one Decompiler.High.Track.Fact.three
  Decompiler.High.Track.Fact.packedWord Decompiler.High.Track.Fact.encoded
  Decompiler.High.Track.Fact.width Decompiler.High.Track.Fact.overlayResult
  Decompiler.High.Track.Fact.overlay Decompiler.High.Track.Fact.sliceSize from Decompiler.High.Track.Values

variable {d : Need} {a b arg : Expr} {k : Nat} {m n : ByteArray} {x : Locals}

mutual
theorem stable (left right : Option Scalar) (x : Locals) (e : Expr)
    (ok : simple k e = true) : readTerm left x e = readTerm right x e := by
  cases e <;> try rfl
  · contradiction
  case apply op fs es =>
    obtain ⟨_,more⟩ := (Bool.and_eq_true _ _).mp ok
    rw [readTerm,readTerm,stableList left right x es more]
termination_by structural e

theorem stableList (left right : Option Scalar) (x : Locals) (es : List Expr)
    (ok : simpleList k es = true) : readTerms left x es = readTerms right x es := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨first,more⟩ := (Bool.and_eq_true _ _).mp ok
    rw [readTerms,readTerms,stable left right x e first,stableList left right x es more]
termination_by structural es
end

theorem fetch_same (m n : ByteArray) (x : Locals) (ok : simple k a = true) :
    fetch m x a = fetch n x a :=
  stable _ _ x a ok

def write (a b : Expr) := Expr.apply "overlay" [] [.buffer,a,b]

def pack (narrow : Bool) (e : Expr) := Expr.apply "pack_bytes" [.uint (Decompiler.High.Track.Fact.width narrow)] [e]

def bytes (narrow : Bool) : Nat := if narrow then 1 else 32

theorem encoded_size (narrow : Bool) (w : UInt256) :
    (Decompiler.High.Track.Fact.encoded narrow w).size = bytes narrow := by
  cases narrow
  · exact Proof.Memory.be32_size w
  · rfl

theorem recoverBytes (b : ByteArray) : (⟨b.data.toList.toArray⟩ : ByteArray) = b := by simp

theorem write_hit {p : UInt256} {data : ByteArray} (pos : fetch m x a = some (.uint p))
    (val : fetch m x b = some (Bytes.snapshot data)) :
    fetch m x (write a b) = some (Bytes.snapshot (MachineState.writeBytes m data p.toNat)) := by
  unfold fetch write at *
  simp only [readTerm,readTerms,pos,val,Option.pure_def]
  exact Decompiler.High.Track.Fact.overlay m data p

private theorem writes {P : Rel} (pair : ∀ m n x, P m n →
    d.holds m n ∧ fetch m x a = fetch n x a ∧ fetch m x b = fetch n x b) :
    Writes P d.holds (write a b) := by
  intro m n x out h hit
  obtain ⟨same,pos,val⟩ := pair m n x h
  obtain ⟨input,i,v,base,offset,data,result⟩ := Decompiler.High.Track.Fact.three hit
  cases base
  obtain ⟨p,buf,word,value,eq⟩ := Decompiler.High.Track.Fact.overlayResult (image := m) result
  have other : oneValue "overlay" [] [Bytes.snapshot n,i,v] =
      some (Bytes.snapshot (MachineState.writeBytes n buf p.toNat)) := by
    rw [value]
    cases i <;> try contradiction
    all_goals cases word; exact Decompiler.High.Track.Fact.overlay _ _ _
  have answer : fetch n x (write a b) = some (Bytes.snapshot (MachineState.writeBytes n buf p.toNat)) := by
    rw [pos] at offset
    rw [val] at data
    unfold fetch write at *
    simp only [readTerm,readTerms,offset,data,Option.pure_def]
    exact other
  change Scalar.bytes out = Scalar.bytes _ at eq
  cases eq
  refine ⟨_,answer,?_⟩
  rw [recoverBytes,recoverBytes]
  exact d.write same _ _

theorem Writes.overlay (pos : simple k a = true) (val : simple k b = true) :
    Writes d.holds d.holds (write a b) :=
  writes (fun m n x h => ⟨h,fetch_same m n x pos,fetch_same m n x val⟩)

theorem Writes.nested (pos : Reads a) (val : Reads b) :
    Writes ((pos.input.union val.input).union d).holds d.holds (write a b) := by
  refine writes ?_
  intro m n x h
  obtain ⟨pre,post⟩ := Need.both (a := pos.input.union val.input) (b := d) h
  obtain ⟨left,right⟩ := Need.both (a := pos.input) (b := val.input) pre
  exact ⟨post,pos.valid _ _ x left,val.valid _ _ x right⟩

def skips (d : Need) (dst : Expr) (len : Nat) : Bool :=
  len == 0 || match dst with
    | .literal (.uint p) => d.misses p.toNat len
    | _ => false

private theorem ignored {i : Scalar} {p : UInt256} {data : ByteArray}
    (h : d.holds m n) (pos : fetch m x a = some i) (num : i.numeric = some p)
    (clear : skips d a data.size = true) : d.holds (MachineState.writeBytes m data p.toNat) n := by
  unfold skips at clear
  rcases Bool.or_eq_true _ _ |>.mp clear with zero | other
  · rw [MachineState.writeBytes,ite_eq_left (eq_of_beq zero)]; exact h
  split at other <;> try contradiction
  cases pos; cases num
  exact Need.skip h _ _ other

/-- A known copy length bounds the written bytes independently of
    the source. A zero-length copy can never change this buffer. -/
theorem Dead.copy {base off : Expr} (len : UInt256) (clear : skips d a len.toNat = true) :
    Dead d.holds (write a (.apply "slice_zero_padded" [] [base,off,.literal (.uint len)])) := by
  intro m n x out h hit
  obtain ⟨input,i,v,head,offset,cut,result⟩ := Decompiler.High.Track.Fact.three hit
  cases head
  obtain ⟨image,p,l,_,_,length,answer⟩ := Decompiler.High.Track.Fact.three cut
  cases length
  obtain ⟨data,rfl,size⟩ := Decompiler.High.Track.Fact.sliceSize answer
  obtain ⟨dest,buf,num,eq,final⟩ := Decompiler.High.Track.Fact.overlayResult (image := m) result
  have same : data = buf := by
    rw [← recoverBytes data,← recoverBytes buf]
    rw [Scalar.bytes.inj eq]
  cases final
  rw [recoverBytes]
  exact ignored h offset num (by rw [← same,size,clear])

theorem store_data (narrow : Bool) (p : UInt256) {out}
    (hit : fetch m x (write (.literal (.uint p)) (pack narrow arg)) = some out) :
    ∃ data, data.size = bytes narrow ∧ fetch m x (pack narrow arg) = some (Bytes.snapshot data) ∧
      out = Bytes.snapshot (MachineState.writeBytes m data p.toNat) := by
  obtain ⟨input,i,v,base,offset,val,result⟩ := Decompiler.High.Track.Fact.three hit
  cases base; cases offset
  obtain ⟨w,_,argHit⟩ := Decompiler.High.Track.Fact.one val
  obtain ⟨num,_,rfl⟩ := Decompiler.High.Track.Fact.packedWord narrow argHit
  exact ⟨_,encoded_size narrow num,val,
    Option.some.inj (result.symm.trans (Decompiler.High.Track.Fact.overlay m _ p))⟩

theorem Dead.word (narrow : Bool) (p : UInt256)
    (ok : d.misses p.toNat (bytes narrow) = true) :
    Dead d.holds (write (.literal (.uint p)) (pack narrow arg)) := by
  intro m n x out h hit
  obtain ⟨data,size,_,eq⟩ := store_data narrow p hit
  cases eq
  rw [recoverBytes]
  exact d.skip h data p.toNat (by rw [size,ok])

theorem Writes.word (narrow : Bool) (p : UInt256) (ok : simple k (pack narrow arg) = true) :
    Writes (d.before p.toNat (bytes narrow)).holds d.holds
      (write (.literal (.uint p)) (pack narrow arg)) := by
  intro m n x out h hit
  obtain ⟨data,size,val,eq⟩ := store_data narrow p hit
  rw [fetch_same m n x ok] at val
  refine ⟨_,write_hit (p := p) rfl val,?_⟩
  cases eq
  rw [recoverBytes,recoverBytes]
  exact Need.supply data p.toNat (by rw [size]; cases narrow <;> decide) (by rw [size]; exact h)

end Decompiler.High.Track.Erase
