import Decompiler.High.Track.Facts

/-!
Derive exact scalars and byte images from successful evaluation.
Unknown operands stay unknown. A literal is installed only after a
proof for the actual high-language primitive and the current binding.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

namespace Fact
variable {m : ByteArray} {x : Locals} {q : Context} {a b c : Expr}
  {op : String} {fs : List Field} {v : Scalar}

private theorem one (h : fetch m x (.apply op fs [a]) = some v) :
    ∃ i, fetch m x a = some i ∧ oneValue op fs [i] = some v := by
  unfold fetch at *
  rw [readTerm] at h
  cases first : readTerm (some (.bytes m.data.toList)) x a <;>
    simp [readTerms,first] at h
  exact ⟨_,rfl,h⟩

private theorem two (h : fetch m x (.apply op fs [a,b]) = some v) :
    ∃ i j, fetch m x a = some i ∧ fetch m x b = some j ∧ oneValue op fs [i,j] = some v := by
  unfold fetch at *
  rw [readTerm] at h
  cases first : readTerm (some (.bytes m.data.toList)) x a <;>
    cases last : readTerm (some (.bytes m.data.toList)) x b <;>
      simp [readTerms,first,last] at h
  exact ⟨_,_,rfl,rfl,h⟩

private theorem three (h : fetch m x (.apply op fs [a,b,c]) = some v) :
    ∃ i j k, fetch m x a = some i ∧ fetch m x b = some j ∧ fetch m x c = some k ∧
      oneValue op fs [i,j,k] = some v := by
  unfold fetch at *
  rw [readTerm] at h
  cases first : readTerm (some (.bytes m.data.toList)) x a <;>
    cases next : readTerm (some (.bytes m.data.toList)) x b <;>
      cases last : readTerm (some (.bytes m.data.toList)) x c <;>
        simp [readTerms,first,next,last] at h
  exact ⟨_,_,_,rfl,rfl,rfl,h⟩

private theorem getWord {g : Fact q a} {n} (ok : q.holds m x) (hit : fetch m x a = some v)
    (known : g.info.word? = some n) : v = .uint n := Info.known (g.sound ok hit) known

private theorem getBuffer {g : Fact q a} {cells} (ok : q.holds m x) (hit : fetch m x a = some v)
    (known : g.info.cells? = some cells) :
    ∃ base, v = Bytes.snapshot base ∧ represents base cells :=
  Info.content (g.sound ok hit) known

def binary? (op : String) (l : Fact q a) (r : Fact q b) :
    Option (Fact q (.apply op [] [a,b])) := do
  let ⟨i,first⟩ ← l.info.word?.attach
  let ⟨j,last⟩ ← r.info.word?.attach
  let result := oneValue op [] [.uint i,.uint j]
  match value : result with
  | some (.uint n) =>
    return ⟨.word n,by
      intro m x v holds h
      obtain ⟨a',b',left,right,answer⟩ := two h
      rw [getWord holds left first,getWord holds right last] at answer
      exact Option.some.inj (answer.symm.trans value)⟩
  | _ => none

private theorem slice (mem : ByteArray) (address : UInt256) :
    oneValue "slice_zero_padded" [] [Bytes.snapshot mem,.uint address,.uint 32] =
      some (Bytes.snapshot (MachineState.readPadded mem address.toNat 32)) := by
  change some (Scalar.bytes (Octets.padded mem.data.toList address.toNat 32)) = _
  rw [Bytes.padded]; rfl

def load? (buffer : Fact q a) (offset : Fact q b) :
    Option (Fact q (.apply "unpack_bytes" [.uint 256]
      [.apply "slice_zero_padded" [] [a,b,.literal (.uint 32)]])) := do
  let ⟨p,place⟩ ← offset.info.word?.attach
  let ⟨cells,bytes⟩ ← buffer.info.cells?.attach
  let ⟨n,found⟩ ← (cells.lookup p.toNat).attach
  return ⟨.word n,by
    intro m x v holds h
    obtain ⟨data,read,answer⟩ := one h
    obtain ⟨source,atPos,size,left,right,width,sliced⟩ := three read
    obtain ⟨base,rfl,model⟩ := getBuffer holds left bytes
    have pos := getWord holds right place
    cases width
    rw [pos,slice] at sliced
    cases sliced
    rw [oneValue,Bytes.unpackWord_value _ (Proof.Memory.read_size _ _ 32)] at answer
    have actual : v = .uint (MachineState.readWord base p.toNat) := (Option.some.inj answer).symm
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
    rw [model p.toNat n (by rw [eq];simp)] at actual
    exact actual⟩

private theorem packed (v : UInt256) :
    oneValue "pack_bytes" [.uint 256] [.uint v] = some (Bytes.snapshot (IR.be32 v)) := by
  unfold oneValue
  have pack : pureValues "pack_bytes" [.uint 256] [.uint v] = some [Bytes.snapshot (IR.be32 v)] :=
    Bytes.packValue false v
  rw [pack]; rfl

private theorem packedWord {word data} (hit : oneValue "pack_bytes" [.uint 256] [word] = some data) :
    ∃ n, word.numeric = some n ∧ data = Bytes.snapshot (IR.be32 n) := by
  cases word <;> try contradiction
  case uint n => rw [packed] at hit; cases hit; exact ⟨_,rfl,rfl⟩
  case sint n =>
    change oneValue "pack_bytes" [.uint 256] [.uint n] = some data at hit
    rw [packed] at hit
    cases hit
    exact ⟨_,rfl,rfl⟩

private theorem overlay (base data : ByteArray) (offset : UInt256) :
    oneValue "overlay" [] [Bytes.snapshot base,.uint offset,Bytes.snapshot data] =
      some (Bytes.snapshot (MachineState.writeBytes base data offset.toNat)) := by
  change some (Bytes.snapshot (MachineState.writeBytes ⟨base.data.toList.toArray⟩
    ⟨data.data.toList.toArray⟩ offset.toNat)) = _
  simp

def store? (buffer : Fact q a) (offset : Fact q b) (source : Fact q c) :
    Option (Fact q (.apply "overlay" [] [a,b,.apply "pack_bytes" [.uint 256] [c]])) := do
  let ⟨p,place⟩ ← offset.info.word?.attach
  let ⟨cells,bytes⟩ ← buffer.info.cells?.attach
  let value := source.info.word?
  return ⟨.snapshot (record cells p.toNat value),by
    intro m x v holds h
    obtain ⟨image,pos,data,left,atPos,str,answer⟩ := three h
    obtain ⟨base,rfl,model⟩ := getBuffer holds left bytes
    obtain ⟨word,arg,pack⟩ := one str
    obtain ⟨n,observed,rfl⟩ := packedWord pack
    rw [getWord holds atPos place,overlay] at answer
    cases answer
    refine ⟨_,rfl,record_ok model p.toNat n value ?_⟩
    intro w known
    rw [getWord (g := source) holds arg known] at observed
    exact (Option.some.inj observed).symm⟩

end Fact
end Decompiler.High.Track
