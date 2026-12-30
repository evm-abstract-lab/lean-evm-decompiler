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
  let ⟨n,found⟩ ← (readCells cells p.toNat).attach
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
    rw [readCells_ok model found] at actual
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

/-- The last possible start is inclusive. The first untouched byte on
    the right is therefore `hi + size`, in natural address arithmetic. -/
@[inline] private def missesWord (lo hi size addr : Nat) : Bool :=
  addr+32 ≤ lo || hi+size ≤ addr

private theorem readWord_outside {base data : ByteArray} {lo hi p addr : Nat}
    (lower : lo ≤ p) (upper : p ≤ hi) (apart : missesWord lo hi data.size addr = true) :
    MachineState.readWord (MachineState.writeBytes base data p) addr =
      MachineState.readWord base addr := by
  simp only [missesWord,Bool.or_eq_true,decide_eq_true_eq] at apart
  rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by omega)]
  rfl

/-- Only a fixed destination can install or patch a word. For a bounded
    destination keep every cell outside the possible physical writes. -/
@[inline] private def storeCells? (narrow : Bool) (cells : Cells) (offset source : Info) : Option Cells :=
  match offset with
  | .word p => some (update narrow cells p.toNat source.word?)
  | .bounded lo hi => some (cells.filter fun (a,_) => missesWord lo hi (if narrow then 1 else 32) a)
  | _ => none

private theorem storeCells_ok {narrow cells offset source result pos w}
    (model : represents m cells) (atPos : Info.matches offset pos)
    (known : ∀ n, Info.word? source = some n → w = n)
    (kept : storeCells? narrow cells offset source = some result) :
    ∃ p, pos = .uint p ∧ represents (MachineState.writeBytes m (encoded narrow w) p.toNat) result := by
  cases offset <;> cases kept
  · exact ⟨_,atPos,update_ok narrow model _ w _ known⟩
  · obtain ⟨p,rfl,lower,upper⟩ := atPos
    refine ⟨p,rfl,?_⟩
    intro a v mem
    obtain ⟨old,apart⟩ := List.mem_filter.mp mem
    have size : (encoded narrow w).size = if narrow then 1 else 32 := by
      cases narrow
      · exact Proof.Memory.be32_size w
      · rfl
    rw [readWord_outside lower upper (by rw [size]; exact apart)]
    exact model a v old

private theorem overlay (base data : ByteArray) (offset : UInt256) :
    oneValue "overlay" [] [Bytes.snapshot base,.uint offset,Bytes.snapshot data] =
      some (Bytes.snapshot (MachineState.writeBytes base data offset.toNat)) := by
  change some (Bytes.snapshot (MachineState.writeBytes ⟨base.data.toList.toArray⟩
    ⟨data.data.toList.toArray⟩ offset.toNat)) = _
  simp

def store? (narrow : Bool) (buffer : Fact q a) (offset : Fact q b) (source : Fact q c) :
    Option (Fact q (.apply "overlay" [] [a,b,.apply "pack_bytes" [.uint (width narrow)] [c]])) := do
  let ⟨cells,bytes⟩ ← buffer.info.cells?.attach
  let ⟨result,kept⟩ ← (storeCells? narrow cells offset.info source.info).attach
  return ⟨.snapshot result,by
    intro m x v holds h
    obtain ⟨image,pos,data,left,atPos,str,answer⟩ := three h
    obtain ⟨base,rfl,model⟩ := getBuffer holds left bytes
    obtain ⟨word,arg,pack⟩ := one str
    obtain ⟨n,observed,rfl⟩ := packedWord narrow pack
    have known : ∀ w, source.info.word? = some w → n = w := by
      intro w fixed
      rw [getWord (g := source) holds arg fixed] at observed
      exact (Option.some.inj observed).symm
    obtain ⟨p,rfl,valid⟩ := storeCells_ok model (offset.sound holds atPos) known kept
    rw [overlay] at answer
    cases answer
    exact ⟨_,rfl,valid⟩⟩

/-- The bounded case loses exactly the possibly overlapping cells, even
    when the stored bits are known or the snapshot is full. -/
private theorem store_bounded_retains (narrow : Bool) (buffer : Fact q a) (offset : Fact q b)
    (source : Fact q c) {cells lo hi} (bytes : buffer.info.cells? = some cells)
    (bounds : offset.info = .bounded lo hi) (addr : Nat) (w : UInt256) :
    (addr,w) ∈ ((store? narrow buffer offset source).bind fun g => g.info.cells?).getD [] ↔
      (addr,w) ∈ cells ∧ (addr+32 ≤ lo ∨ hi+(if narrow then 1 else 32) ≤ addr) := by
  have kept : storeCells? narrow cells offset.info source.info =
      some (cells.filter fun (a,_) => missesWord lo hi (if narrow then 1 else 32) a) := by
    rw [bounds]; rfl
  rw [store?,Option.attach_eq_some _ ⟨cells,bytes⟩]
  simp [Option.attach_eq_some _ ⟨_,kept⟩,Info.cells?,missesWord]

private def knownCopy? {d e : Expr} (buffer : Fact q a) (dest : Fact q b)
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

/-- Even when no source address is available, a successful padded
    slice has exactly the requested size. -/
private theorem sliceSize {image address data : Scalar} {n : UInt256}
    (cut : oneValue "slice_zero_padded" [] [image,address,.uint n] = some data) :
    ∃ bytes : ByteArray, data = Bytes.snapshot bytes ∧ bytes.size = n.toNat := by
  cases image <;> try contradiction
  case bytes xs =>
    cases address <;> try contradiction
    all_goals
      rename_i i
      change some (Scalar.bytes (Octets.padded xs i.toNat n.toNat)) = some data at cut
      cases cut
      exact ⟨⟨(Octets.padded xs i.toNat n.toNat).toArray⟩,by simp [Bytes.snapshot],
        by simp [ByteArray.size,Octets.padded]⟩

private theorem overlayResult {image : ByteArray} {p data v : Scalar}
    (hit : oneValue "overlay" [] [Bytes.snapshot image,p,data] = some v) :
    ∃ dst bytes, p.numeric = some dst ∧ data = Bytes.snapshot bytes ∧
      v = Bytes.snapshot (MachineState.writeBytes image bytes dst.toNat) := by
  cases p <;> cases data <;> try contradiction
  all_goals
    rename_i dst xs
    change oneValue "overlay" [] [Bytes.snapshot image,.uint dst,.bytes xs] = some v at hit
    let bytes : ByteArray := ⟨xs.toArray⟩
    have same : Scalar.bytes xs = Bytes.snapshot bytes := by simp [bytes,Bytes.snapshot]
    rw [same,overlay] at hit
    exact ⟨_,_,rfl,same,(Option.some.inj hit).symm⟩

/-- An unknown length can touch every byte from the destination on.
    A known length only kills overlapping cells. A known zero cannot
    change memory even at unknown source and destination addresses. -/
private def untouched (cells : Cells) (dest width : Option UInt256) : Cells :=
  match width with
  | some n =>
    if n.toNat == 0 then cells else
    dest.elim [] fun p => preserved cells p.toNat n.toNat
  | none => dest.elim [] fun p => cells.filter fun (a,_) => a+32 ≤ p.toNat

private theorem untouched_ok {m cells} (model : represents m cells) (bytes : ByteArray)
    (p : UInt256) (dst len : Option UInt256)
    (whereAt : ∀ a, dst = some a → p = a)
    (lenAt : ∀ n, len = some n → bytes.size = n.toNat) :
    represents (MachineState.writeBytes m bytes p.toNat) (untouched cells dst len) := by
  cases len with
  | some n =>
    have size := lenAt n rfl
    by_cases zero : n.toNat = 0
    · rw [MachineState.writeBytes,ite_eq_left (size.trans zero)]
      simpa [untouched,zero] using model
    cases dst with
    | none => simp [untouched,zero,represents]
    | some dest =>
      rw [whereAt dest rfl]
      simpa [untouched,size,zero] using preserve model bytes dest.toNat
  | none =>
    cases dst with
    | none => simp [untouched,represents]
    | some dest =>
      rw [whereAt dest rfl]
      intro a v mem
      obtain ⟨found,apart⟩ := List.mem_filter.mp mem
      simp only [decide_eq_true_eq] at apart
      rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (.inl apart)]
      exact model a v found

private def disjointCopy? {d e : Expr} (buffer : Fact q a) (dest : Fact q b)
    (_origin : Fact q c) (_pos : Fact q d) (width : Fact q e) :
    Option (Fact q (.apply "overlay" [] [a,b,.apply "slice_zero_padded" [] [c,d,e]])) := do
  let ⟨cells,old⟩ ← buffer.info.cells?.attach
  guard (!cells.isEmpty)
  return ⟨.snapshot (untouched cells dest.info.word? width.info.word?),by
    intro m x v holds h
    obtain ⟨image,target,data,left,atPos,str,answer⟩ := three h
    obtain ⟨base,rfl,model⟩ := getBuffer holds left old
    obtain ⟨bytes,first,size,source,offset,len,cut⟩ := three str
    obtain ⟨p,delta,num,rfl,rfl⟩ := overlayResult answer
    refine ⟨_,rfl,untouched_ok model delta p _ _ ?_ ?_⟩
    · intro a known
      rw [getWord (g := dest) holds atPos known] at num
      exact (Option.some.inj num).symm
    · intro n known
      rw [getWord (g := width) holds len known] at cut
      obtain ⟨xs,same,exactSize⟩ := sliceSize cut
      have equal : delta.data.toList = xs.data.toList := Scalar.bytes.inj same
      simpa using (congrArg List.length equal).trans (by simpa using exactSize :
        xs.data.toList.length = n.toNat)⟩

def copy? {d e : Expr} (buffer : Fact q a) (dest : Fact q b)
    (origin : Fact q c) (pos : Fact q d) (width : Fact q e) :
    Option (Fact q (.apply "overlay" [] [a,b,.apply "slice_zero_padded" [] [c,d,e]])) :=
  knownCopy? buffer dest origin pos width <|> disjointCopy? buffer dest origin pos width

end Fact
end Decompiler.High.Track
