import Decompiler.Reading.CallData
import Decompiler.Memory.ByteFacts

namespace Decompiler.Reading.CallData

open EvmSemantics MemoryBytes

/-- Concrete successful MSTOREs for the ordered fields. A capture denotes
    the actual word sampled at its store, in this invocation of the frame. -/
inductive FieldWrites (env : Environment) : List Field → Nat → ByteArray → ByteArray → Prop where
  | nil (p : Nat) (m : ByteArray) : FieldWrites env [] p m m
  | cons {f fs p before final value}
      (evaluated : f.bytes.eval env = some value) (width : value.size = 32)
      (rest : FieldWrites env fs (p+32) (MachineState.writeBytes before value.toBytes p) final) :
      FieldWrites env (f::fs) p before final

private theorem fields_resolve (env : Environment) (fields : List Field)
    {before final : ByteArray} {base n : Nat} {prefix_ : Value}
    (first : prefix_.Resolves env before base n)
    (written : FieldWrites env fields (base+n) before final) :
    (fields.foldl (fun prior field => .concat prior field.bytes) prefix_).Resolves
      env final base (n+32*fields.length) := by
  induction fields generalizing before n prefix_ with
  | nil => cases written; simpa using first
  | cons f fs ih =>
    cases written with
    | @cons _ _ _ _ _ word evaluated width rest =>
      obtain ⟨pre,computed,size,held⟩ := first
      let next := MachineState.writeBytes before word.toBytes (base+n)
      have old : pre.InMemory next base :=
        Sequence.inMemory_disjoint_write held (.inr (by omega))
      have newWord : word.InMemory next (base+n) := by
        intro i hi
        have h := Sequence.inMemory_write before word.toBytes (base+n) i (by simpa [Sequence.ofBytes] using hi)
        simpa [Sequence.ofBytes_at] using h
      have appended : (Value.concat prefix_ f.bytes).Resolves env next base (n+32) := by
        refine ⟨pre.concat word, ?_, ?_, Sequence.inMemory_concat old (by simpa [size] using newWord)⟩
        · simp [Value.eval,computed,evaluated]
        · change pre.size+word.size = n+32
          rw [size,width]
      have result := ih appended (by simpa [next,Nat.add_assoc] using rest)
      have same : (n+32)+32*fs.length = n+32*(f::fs).length := by simp; omega
      simpa only [List.foldl_cons,← same] using result

/-- The production packet consumes only four bytes of the selector store.
    Appending a field at base+4 may overwrite its other 28 bytes. Every
    byte handed to CALL is covered regardless of the older memory contents. -/
theorem Shape.packet_resolves (s : Shape) (env : Environment) (initial final : ByteArray) (base : Nat)
    (written : FieldWrites env s.fields (base+4)
      (MachineState.writeBytes initial (IR.be32 s.selectorWord) base) final) :
    s.packet.Resolves env final base s.width := by
  have first : s.prefixBytes.Resolves env (MachineState.writeBytes initial (IR.be32 s.selectorWord) base) base 4 := by
    refine ⟨(Sequence.ofBytes (IR.be32 s.selectorWord)).slice 0 4,rfl,rfl,?_⟩
    have covered := Sequence.inMemory_write initial (IR.be32 s.selectorWord) base
    simpa using (Sequence.inMemory_slice (p := 0) (n := 4) covered
      (by simp [Sequence.ofBytes,Decompiler.Proof.Memory.be32_size]))
  simpa [Shape.packet,Shape.width,Shape.argumentStores] using fields_resolve env s.fields first written

end Decompiler.Reading.CallData
