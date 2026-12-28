import Decompiler.High.Track.Control
import Decompiler.High.Track.Values

/-!
Treat the physical writes of a packed field list in evaluation order.
A four-byte selector still writes an entire 32-byte word. The width
annotation never shortens the interval used for invalidation.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

open EvmLang.Pure (Kind ScalarKind)

namespace Fact

private theorem numeric {v} (eq : ScalarKind v = .number) : ∃ n, v.numeric = some n := by
  cases v <;> first | contradiction | exact ⟨_,rfl⟩

private theorem execute (m : ByteArray) {n xs}
    (typed : List.map ScalarKind xs = List.replicate (2*n) .number) :
    ∃ out, PackedWindow.stores m xs.reverse = some out := by
  suffices run : ∀ (k : Nat) (vs : List Scalar),
      vs.map ScalarKind = List.replicate (2*k) .number → ∃ out, PackedWindow.stores m vs = some out by
    apply run n
    rw [List.map_reverse,typed,List.reverse_replicate]
  intro k
  induction k with
  | zero =>
    intro vs h
    simp at h
    subst vs; exact ⟨_,rfl⟩
  | succ n ih =>
    rintro (_|⟨v,_|⟨p,rest⟩⟩) ok
    · simp [Nat.mul_succ] at ok
    · simp [Nat.mul_succ,List.replicate_succ] at ok
    simp only [Nat.mul_succ,List.replicate_succ,List.map_cons] at ok
    obtain ⟨hv,more⟩ := List.cons.inj ok
    obtain ⟨hp,tail⟩ := List.cons.inj more
    obtain ⟨_,pos⟩ := numeric hp
    obtain ⟨_,word⟩ := numeric hv
    obtain ⟨_,old⟩ := ih rest tail
    rw [PackedWindow.stores,old,pos,word]
    exact ⟨_,rfl⟩

private theorem signature {fs} (valid : PackedWindow.valid fs = true) :
    valueSignature "abi.packed_store" fs =
      some (.bytes :: List.replicate (2*fs.length) .number,[.bytes]) := by
  let zeros := List.replicate (2*fs.length) (Scalar.uint 0)
  have typed : zeros.map ScalarKind = List.replicate (2*fs.length) .number := by
    simp [zeros,ScalarKind]
  obtain ⟨_,ok⟩ := execute .empty typed
  have h := valueEval_typed (packed_store_value valid typed ok)
  rw [List.map_cons,typed] at h
  exact h

theorem packedResult {fs xs m v} (valid : PackedWindow.valid fs = true)
    (hit : oneValue "abi.packed_store" fs (Bytes.snapshot m::xs) = some v) :
    xs.map ScalarKind = List.replicate (2 * fs.length) .number ∧
      ∃ out, PackedWindow.stores m xs.reverse = some out ∧ v = Bytes.snapshot out := by
  unfold oneValue at hit
  change (do
    let [r] ← valueEval "abi.packed_store" fs (Bytes.snapshot m::xs) | none
    return r) = _ at hit
  cases answer : valueEval "abi.packed_store" fs (Bytes.snapshot m::xs) with
  | none => rw [answer] at hit; contradiction
  | some values =>
    have typed := valueEval_typed answer
    rw [signature valid,List.map_cons] at typed
    have args := (List.cons.inj (Prod.mk.inj (Option.some.inj typed)).1).2.symm
    obtain ⟨out,ok⟩ := execute m args
    unfold Bytes.snapshot at hit
    rw [packed_store_value valid args ok] at hit
    exact ⟨args,out,ok,(Option.some.inj hit).symm⟩

private structure Writes (q : Context) (xs : List Expr) (cells : Cells) where
  result : Cells
  applied : ∀ {m env vs base prev current out}, q.holds m env → readArgs m env xs = some vs →
    (∀ x ∈ vs, ScalarKind x = .number) → PackedWindow.stores base prev = some current → represents current cells →
    PackedWindow.stores base (vs.reverse ++ prev) = some out → represents out result

private def writes? (q : Context) (cells : Cells) :
    (xs : List Expr) → Option (Writes q xs cells)
  | [] => some ⟨cells,by
    intro m env vs base prev current out _ hit _ before known after
    cases hit; cases before.symm.trans after; exact known⟩
  | pos::value::rest => do
    let addr := atom q pos
    let val := atom q value
    let ⟨p,found⟩ ← addr.info.word?.attach
    let next ← writes? q (record cells p.toNat val.info.word?) rest
    return ⟨next.result,by
      intro m env vs base prev current out h hit values before known after
      unfold readArgs at hit
      cases hp : readTerm (some (.bytes m.data.toList)) env pos <;>
        cases hv : readTerm (some (.bytes m.data.toList)) env value <;>
        cases hs : readTerms (some (.bytes m.data.toList)) env rest <;> simp [readTerms,hp,hv,hs] at hit
      rename_i pa v more
      subst vs
      obtain rfl : pa = .uint p := Info.known (addr.sound h hp) found
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at after
      obtain ⟨w,num⟩ := numeric (values v (by simp))
      have store : PackedWindow.stores base (v::.uint p::prev) =
          some (MachineState.writeBytes current (IR.be32 w) p.toNat) := by
        rw [PackedWindow.stores,before,num]; rfl
      refine next.applied h hs (fun z hz => values z (by simp [hz])) store
        (record_ok known p.toNat w _ ?_) after
      intro x fixed
      rw [Info.known (val.sound h hv) fixed] at num
      exact (Option.some.inj num).symm⟩
  | _ => none

def packed? {q a} (buffer : Fact q a) (fs : List Field) (xs : List Expr) :
    Option (Fact q (.apply "abi.packed_store" fs (a::xs))) := do
  let ⟨cells,bytes⟩ ← buffer.info.cells?.attach
  let writes ← writes? q cells xs
  if valid : PackedWindow.valid fs then
    return ⟨.snapshot writes.result,by
      intro m env v h hit
      unfold fetch at hit
      rw [readTerm,readTerms] at hit
      cases head : readTerm (some (.bytes m.data.toList)) env a <;>
        cases tail : readTerms (some (.bytes m.data.toList)) env xs <;>
        simp [head,tail] at hit
      obtain ⟨base,rfl,same⟩ := Info.content (buffer.sound h head) bytes
      obtain ⟨args,out,ok,eq⟩ := packedResult valid hit
      refine ⟨out,eq,writes.applied (base := base) (prev := []) h tail ?_ rfl same ?_⟩
      · intro x mem
        have found := List.mem_map_of_mem (f := ScalarKind) mem
        rw [args] at found
        exact (List.mem_replicate.mp found).2
      · simpa using ok⟩
  else none

end Fact
end Decompiler.High.Track
