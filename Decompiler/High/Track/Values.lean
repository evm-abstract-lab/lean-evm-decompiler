import Decompiler.High.Track.Copy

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

private theorem window (mem : ByteArray) (address count : UInt256) :
    oneValue "slice_zero_padded" [] [Bytes.snapshot mem,.uint address,.uint count] =
      some (Bytes.snapshot (MachineState.readPadded mem address.toNat count.toNat)) := by
  change some (Scalar.bytes (Octets.padded mem.data.toList address.toNat count.toNat)) = _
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
    rw [pos,window,show (32 : UInt256).toNat = 32 from rfl] at sliced
    cases sliced
    rw [oneValue,Bytes.unpackWord_value _ (Proof.Memory.read_size _ _ 32)] at answer
    have actual : v = .uint (MachineState.readWord base p.toNat) := (Option.some.inj answer).symm
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
    rw [model p.toNat n (by rw [eq];simp)] at actual
    exact actual⟩

private def encoded (narrow : Bool) (w : UInt256) : ByteArray :=
  if narrow then ⟨#[UInt8.ofNat (w.toNat % 256)]⟩ else IR.be32 w

private def width (narrow : Bool) : Nat := if narrow then 8 else 256

private theorem packed (narrow : Bool) (v : UInt256) :
    oneValue "pack_bytes" [.uint (width narrow)] [.uint v] =
      some (Bytes.snapshot (encoded narrow v)) := by
  unfold oneValue
  have pack : pureValues "pack_bytes" [.uint (width narrow)] [.uint v] =
      some [Bytes.snapshot (encoded narrow v)] := by
    cases narrow
    · exact Bytes.packValue false v
    · exact Bytes.packValue true v
  rw [pack]; rfl

private theorem packedWord (narrow : Bool) {word data}
    (hit : oneValue "pack_bytes" [.uint (width narrow)] [word] = some data) :
    ∃ n, word.numeric = some n ∧ data = Bytes.snapshot (encoded narrow n) := by
  cases word <;> try (cases narrow <;> contradiction)
  case uint n => rw [packed] at hit; cases hit; exact ⟨_,rfl,rfl⟩
  case sint n =>
    have same : oneValue "pack_bytes" [.uint (width narrow)] [.sint n] =
        oneValue "pack_bytes" [.uint (width narrow)] [.uint n] := by cases narrow <;> rfl
    rw [same,packed] at hit
    cases hit
    exact ⟨_,rfl,rfl⟩

/-- A byte store truncates before updating existing words. An unknown
    byte drops only the affected words. It never supplies a whole cell. -/
private def update (narrow : Bool) (cells : Cells) (p : Nat) (value : Option UInt256) : Cells :=
  if !narrow then record cells p value
  else match value with
    | none => preserved cells p 1
    | some w => splice cells p 1 (fun _ => encoded true w)

private theorem update_ok (narrow : Bool) {m cells} (h : represents m cells) (p : Nat) (w : UInt256)
    (v : Option UInt256) (known : ∀ x, v = some x → w = x) :
    represents (MachineState.writeBytes m (encoded narrow w) p) (update narrow cells p v) := by
  cases narrow
  · exact record_ok h p w v known
  cases v with
  | none => exact preserve h (encoded true w) p
  | some x =>
    have same := known x rfl
    subst x
    exact splice_ok h p 1 (fun _ => encoded true w) rfl

private theorem overlay (base data : ByteArray) (offset : UInt256) :
    oneValue "overlay" [] [Bytes.snapshot base,.uint offset,Bytes.snapshot data] =
      some (Bytes.snapshot (MachineState.writeBytes base data offset.toNat)) := by
  change some (Bytes.snapshot (MachineState.writeBytes ⟨base.data.toList.toArray⟩
    ⟨data.data.toList.toArray⟩ offset.toNat)) = _
  simp

def store? (narrow : Bool) (buffer : Fact q a) (offset : Fact q b) (source : Fact q c) :
    Option (Fact q (.apply "overlay" [] [a,b,.apply "pack_bytes" [.uint (width narrow)] [c]])) := do
  let ⟨p,place⟩ ← offset.info.word?.attach
  let ⟨cells,bytes⟩ ← buffer.info.cells?.attach
  let value := source.info.word?
  return ⟨.snapshot (update narrow cells p.toNat value),by
    intro m x v holds h
    obtain ⟨image,pos,data,left,atPos,str,answer⟩ := three h
    obtain ⟨base,rfl,model⟩ := getBuffer holds left bytes
    obtain ⟨word,arg,pack⟩ := one str
    obtain ⟨n,observed,rfl⟩ := packedWord narrow pack
    rw [getWord holds atPos place,overlay] at answer
    cases answer
    refine ⟨_,rfl,update_ok narrow model p.toNat n value ?_⟩
    intro w known
    rw [getWord (g := source) holds arg known] at observed
    exact (Option.some.inj observed).symm⟩

def copy? {d e : Expr} (buffer : Fact q a) (dest : Fact q b)
    (origin : Fact q c) (pos : Fact q d) (width : Fact q e) :
    Option (Fact q (.apply "overlay" [] [a,b,.apply "slice_zero_padded" [] [c,d,e]])) := do
  let ⟨cells,old⟩ ← buffer.info.cells?.attach
  let ⟨src,input⟩ ← origin.info.cells?.attach
  let ⟨p,place⟩ ← dest.info.word?.attach
  let ⟨i,start⟩ ← pos.info.word?.attach
  let ⟨n,count⟩ ← width.info.word?.attach
  return ⟨.snapshot (copyCells cells src p.toNat i.toNat n.toNat),by
    intro m x v holds h
    obtain ⟨image,target,data,left,atPos,str,answer⟩ := three h
    obtain ⟨base,rfl,model⟩ := getBuffer holds left old
    obtain ⟨bytes,first,size,source,offset,len,cut⟩ := three str
    obtain ⟨snapshot,rfl,recorded⟩ := getBuffer holds source input
    rw [getWord holds offset start,getWord holds len count,window] at cut
    cases cut
    rw [getWord holds atPos place,overlay] at answer
    cases answer
    exact ⟨_,rfl,copyCells_ok model recorded _ _ _⟩⟩

end Fact
end Decompiler.High.Track
