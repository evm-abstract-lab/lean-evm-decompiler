import Decompiler.High.Track.Overlay
import Decompiler.High.Track.Packed

/-!
Eliminate batches of scratch stores, including the copies used to encode
mapping keys. A logical field of any width materializes an entire word.
The written words can overlap and their original order matters.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open EvmLang.Pure (ScalarKind)

variable {fs : List Field} {xs : List Expr} {vs : List Scalar}
    {m n : ByteArray} {x : Locals} {d : Need} {k : Nat}

def batch (fs : List Field) (xs : List Expr) := Expr.apply "abi.packed_store" fs (.buffer::xs)

private theorem batchResult (ok : PackedWindow.valid fs = true) {bytes}
    (hit : fetch m x (batch fs xs) = some (.bytes bytes)) :
    ∃ args, readArgs m x xs = some args ∧ args.map ScalarKind = List.replicate (2*fs.length) .number ∧
      PackedWindow.stores m args.reverse = some ⟨bytes.toArray⟩ := by
  unfold fetch batch at hit
  rw [readTerm,readTerms,readTerm] at hit
  cases tail : readTerms (some (.bytes m.data.toList)) x xs <;> simp [tail] at hit
  obtain ⟨typed,out,wrote,eq⟩ := Fact.packedResult (m := m) ok hit
  cases eq
  exact ⟨_,tail,typed,by rw [recoverBytes,wrote]⟩

private theorem batchWrite {vs : List Scalar} {out : ByteArray} (h : d.holds m n)
    (wrote : PackedWindow.stores m vs = some out) :
    ∃ new, PackedWindow.stores n vs = some new ∧ d.holds out new := by
  match vs with
  | [] => cases wrote; exact ⟨_,rfl,h⟩
  | [_] => contradiction
  | v::i::rest =>
    rw [PackedWindow.stores] at wrote
    cases before : PackedWindow.stores m rest <;>
      cases pos : i.numeric <;> cases val : v.numeric <;> simp [before,pos,val] at wrote
    subst out
    obtain ⟨other,hit,pair⟩ := batchWrite h before
    refine ⟨_,?_,Need.write pair _ _⟩
    rw [PackedWindow.stores,hit,pos,val]; rfl
termination_by structural vs

theorem Writes.batch (ok : PackedWindow.valid fs = true) (simple : simpleList k xs = true) :
    Writes d.holds d.holds (Erase.batch fs xs) := by
  intro m n x bytes h hit
  obtain ⟨vs,args,typed,old⟩ := batchResult ok hit
  obtain ⟨new,run,post⟩ := batchWrite h old
  refine ⟨new.data.toList,?_,by rw [recoverBytes]; exact post⟩
  have values : readTerms (some (.bytes n.data.toList)) x xs = some vs :=
    (stableList _ (some (.bytes m.data.toList)) x xs simple).trans args
  unfold fetch Erase.batch
  rw [readTerm,readTerms,readTerm,values]
  change (do
    let [v] ← valueEval "abi.packed_store" fs (Bytes.snapshot n::vs) | none
    return v) = _
  unfold Bytes.snapshot
  rw [packed_store_value ok typed run]
  rfl

def untouched (d : Need) : List Expr → Bool
  | [] => true
  | .literal (.uint pos)::_::rest => d.misses pos.toNat 32 && untouched d rest
  | _ => false

private theorem batchSkip {xs : List Expr} {base m out : ByteArray} {vs prev : List Scalar}
    (away : untouched d xs = true) (args : readArgs base x xs = some vs)
    (numbers : ∀ z ∈ vs, ScalarKind z = .number)
    (before : PackedWindow.stores base prev = some m) (h : d.holds m n)
    (after : PackedWindow.stores base (vs.reverse ++ prev) = some out) :
    d.holds out n := by
  match xs with
  | [] =>
    cases args; cases before.symm.trans after; exact h
  | [pos] => cases pos <;> try contradiction
             rename_i t; cases t <;> contradiction
  | pos::value::rest =>
    cases pos <;> try contradiction
    rename_i literal
    cases literal <;> try contradiction
    rename_i p
    obtain ⟨free,more⟩ := (Bool.and_eq_true _ _).mp away
    unfold readArgs at args
    cases hv : readTerm (some (.bytes base.data.toList)) x value <;>
      cases hs : readTerms (some (.bytes base.data.toList)) x rest <;>
      simp [readTerms,readTerm,hv,hs] at args
    rename_i v vals
    subst vs
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at after
    have next : ∃ w, v.numeric = some w := by
      have kind := numbers v (by simp)
      cases v <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨w,word⟩ := next
    have wrote : PackedWindow.stores base (v::.uint p::prev) =
        some (MachineState.writeBytes m (IR.be32 w) p.toNat) := by
      rw [PackedWindow.stores,before,word]; rfl
    exact batchSkip more hs (fun z hz => numbers z (by simp [hz])) wrote (Need.skip h _ _ (by rw [Proof.Memory.be32_size]; exact free)) after
termination_by structural xs

theorem Dead.batch (ok : PackedWindow.valid fs = true) (away : untouched d xs = true) :
    Dead d.holds (Erase.batch fs xs) := by
  intro m n x bytes h hit
  obtain ⟨vs,args,typed,old⟩ := batchResult ok hit
  refine batchSkip (prev := []) away args ?_ rfl h (by simpa using old)
  intro z mem
  have found := List.mem_map_of_mem (f := ScalarKind) mem
  rw [typed] at found
  exact (List.mem_replicate.mp found).2

end Decompiler.High.Track.Erase
