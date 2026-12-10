import Decompiler.Memory.ErrorFrame
import Decompiler.Memory.ByteImageFacts
import Decompiler.Memory.ByteBuilderFacts

namespace Decompiler.MemoryPresentation.PackedHash

open EvmSemantics MemoryBytes SSA

/-- A field word is the actual value sampled at its MSTORE. A low unsigned
    integer is left aligned for packed encoding. Its optional high-byte mask
    records the original AND, including when it is the left operand. -/
inductive Operand where
  | literal (w : UInt256)
  | word (ref : Ref)
  | shifted (ref : Ref) (width : Nat) (maskFirst : Option Bool)
  deriving DecidableEq, Inhabited

def shiftCount (width : Nat) := 8*(32-width)
def fieldMask (width : Nat) := UInt256.ofNat ((2^(8*width)-1) <<< shiftCount width)

def Operand.eval (env : Ref → UInt256) : Operand → UInt256
  | .literal w => w
  | .word r => env r
  | .shifted r width maskFirst =>
    let w := UInt256.shiftLeft (env r) (UInt256.ofNat (shiftCount width))
    match maskFirst with
    | none => w
    | some true => UInt256.land (fieldMask width) w
    | some false => UInt256.land w (fieldMask width)

def Operand.refs : Operand → List Ref
  | .literal _ => []
  | .word r | .shifted r .. => [r]

structure Field where
  site : Nat
  offset : Nat
  width : Nat
  operand : Operand
  deriving DecidableEq, Inhabited

structure Packet where
  owner : Nat
  anchor : Nat
  beforeAnchor : Nat
  slot : Nat
  headOffset : Nat
  endOffset : Nat
  fields : List Field
  reload : Nat
  headerStore : Nat
  cursorStore : Nat
  lengthLoad : Nat
  hash : Nat
  deriving Inhabited

def Packet.width (f : Packet) := f.endOffset-(f.headOffset+32)
def Packet.refs (f : Packet) := Ref.word f.anchor :: f.fields.flatMap (·.operand.refs)
def offsetWord (p : UInt256) (off : Nat) := UInt256.add p (UInt256.ofNat off)

def fieldStart (p : UInt256) (field : Field) := (offsetWord p field.offset).toNat

private def store (m : Sequence) (addr : Nat) (word : UInt256) : Sequence :=
  m.imageWrite addr false (Sequence.ofBytes (IR.be32 word))

def wordAt (m : Sequence) (addr : Nat) : UInt256 :=
  UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (m.slice addr 32).toBytes)

def fieldImage (p : UInt256) (env : Ref → UInt256) (fields : List Field) (m : Sequence) : Sequence :=
  fields.foldl (fun image field => store image (fieldStart p field) (field.operand.eval env)) m

structure Result where
  after : Sequence
  data : Sequence
  header : UInt256
  writtenLength : UInt256
  length : UInt256
  next : UInt256

/-- Denotation of the stateful packed allocation. Even when the writes
    overlap the cursor slot, both reloads see the exact intervening stores.
    Word-address arithmetic wraps, and each MSTORE covers linear bytes. -/
private def Packet.finish (f : Packet) (p q : UInt256) (image : Sequence) : Result :=
  let written := UInt256.sub (offsetWord p (f.endOffset-32)) q
  let next := offsetWord p f.endOffset
  let after := store (store image q.toNat written) f.slot next
  let len := wordAt after q.toNat
  ⟨after,after.slice (offsetWord q 32).toNat len.toNat,q,written,len,next⟩

def Packet.apply (f : Packet) (p : UInt256) (env : Ref → UInt256) (before : Sequence) : Result :=
  let image := fieldImage p env f.fields before
  f.finish p (wordAt image f.slot) image

def Matches (v : Sequence) (b : ByteArray) : Prop :=
  v.size = b.size ∧ ∀ i, v.at i = b[i]?.getD 0

theorem ofBytes_matches (b : ByteArray) : Matches (.ofBytes b) b :=
  ⟨rfl,Sequence.ofBytes_at b⟩

private theorem store_matches {v : Sequence} {b : ByteArray} (ok : Matches v b) (addr : Nat) (w : UInt256) :
    Matches (store v addr w) (MachineState.writeBytes b (IR.be32 w) addr) := by
  constructor
  · simp [store,Sequence.imageWrite,Sequence.ofBytes,ok.1,MachineState.writeBytes_size,Proof.Memory.be32_size]
  · exact Sequence.imageWrite_writeBytes _ _ _ _ ok.2 rfl (Sequence.ofBytes_at _) addr

private theorem slice_matches {v : Sequence} {b : ByteArray} (ok : Matches v b) (addr n : Nat) :
    (v.slice addr n).toBytes = MachineState.readPadded b addr n := by
  apply Proof.Memory.bytes_ext (by simp [Sequence.slice])
  intro i inside
  have hi : i < n := by simpa [Sequence.slice] using inside
  rw [Sequence.toBytes_at,Sequence.slice_at hi,Proof.Memory.read_byte _ _ _ _ hi,ok.2]

private theorem read_matches {v : Sequence} {b : ByteArray} (ok : Matches v b) (addr : Nat) :
    wordAt v addr = MachineState.readWord b addr := by
  simp only [wordAt,MachineState.readWord,slice_matches ok]

def fieldStores (p : UInt256) (env : Ref → UInt256) (fields : List Field) (m : ByteArray) :=
  fields.foldl (fun b field => MachineState.writeBytes b (IR.be32 (field.operand.eval env)) (fieldStart p field)) m

private theorem fields_match (p : UInt256) (env : Ref → UInt256) (fields : List Field)
    {v : Sequence} {b : ByteArray} (ok : Matches v b) : Matches (fieldImage p env fields v) (fieldStores p env fields b) := by
  induction fields generalizing v b with
  | nil => exact ok
  | cons f fs ih => exact ih (store_matches ok _ _)

structure Concrete where
  after : ByteArray
  data : ByteArray
  header : UInt256
  writtenLength : UInt256
  length : UInt256
  next : UInt256

/-- Concrete operand and outgoing memory of the source field stores, header
    write, cursor update and final KECCAK window, for any base and memory. -/
def Packet.source (f : Packet) (p : UInt256) (env : Ref → UInt256) (b : ByteArray) : Concrete :=
  let fields := fieldStores p env f.fields b
  let q := MachineState.readWord fields f.slot
  let written := UInt256.sub (offsetWord p (f.endOffset-32)) q
  let after := MachineState.writeBytes (MachineState.writeBytes fields (IR.be32 written) q.toNat)
    (IR.be32 (offsetWord p f.endOffset)) f.slot
  let n := MachineState.readWord after q.toNat
  ⟨after,MachineState.readPadded after (offsetWord q 32).toNat n.toNat,q,written,n,offsetWord p f.endOffset⟩

def Result.Agrees (projected : Result) (actual : Concrete) : Prop :=
  Matches projected.after actual.after ∧ projected.data.toBytes = actual.data ∧
    projected.header = actual.header ∧ projected.writtenLength = actual.writtenLength ∧
    projected.length = actual.length ∧ projected.next = actual.next

theorem Packet.apply_source (f : Packet) (p : UInt256) (env : Ref → UInt256)
    {v : Sequence} {b : ByteArray} (ok : Matches v b) : (f.apply p env v).Agrees (f.source p env b) := by
  unfold Result.Agrees
  have fs := fields_match p env f.fields ok
  have q := read_matches fs f.slot
  simp only [apply,finish,source]
  rw [q]
  have last := store_matches (store_matches fs (MachineState.readWord (fieldStores p env f.fields b) f.slot).toNat (UInt256.sub (offsetWord p (f.endOffset-32))
    (MachineState.readWord (fieldStores p env f.fields b) f.slot))) f.slot (offsetWord p f.endOffset)
  rw [read_matches last]
  exact ⟨last,slice_matches last _ _,by simp⟩

/-- For a byte of the ordinary packed input, identify the source field and
    byte index prescribed by ABI order. -/
def packedOrigin : List Field → Nat → Option (Field × Nat)
  | [],_ => none
  | f::fs,i => if i < f.width then some (f,i) else packedOrigin fs (i-f.width)

/-- Identify the actual last writer of a byte, retaining word-start wrap. -/
def lastOrigin (p : UInt256) (address : Nat) : List Field → Option (Field × Nat)
  | [] => none
  | f::fs => (lastOrigin p address fs).orElse fun _ =>
      let start := fieldStart p f
      if start ≤ address ∧ address < start+32 then some (f,address-start) else none

def fieldByte (env : Ref → UInt256) (s : Field × Nat) := (IR.be32 (s.1.operand.eval env))[s.2]?.getD 0

/-- ABI concatenation consumes exactly the indicated prefix from each
    source word. It does not include the trailing bytes of an MSTORE. -/
def concatenate (env : Ref → UInt256) : List Field → Sequence
  | [] => Sequence.zero 0
  | f::fs => ((Sequence.ofBytes (IR.be32 (f.operand.eval env))).slice 0 f.width).concat (concatenate env fs)

private theorem concatenate_size (env : Ref → UInt256) (fs : List Field) :
    (concatenate env fs).size = (fs.map Field.width).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [concatenate,Sequence.concat,Sequence.slice,ih]

private theorem concatenate_at (env : Ref → UInt256) (fs : List Field) (i : Nat)
    (inside : i < (fs.map Field.width).sum) :
    (concatenate env fs).at i = ((packedOrigin fs i).map (fieldByte env)).getD 0 := by
  induction fs generalizing i with
  | nil => simp at inside
  | cons f fs ih =>
    have total : i < f.width+(fs.map Field.width).sum := by simpa using inside
    by_cases first : i < f.width
    · rw [concatenate,Sequence.concat_left (show i < f.width from first),Sequence.slice_at first,Sequence.ofBytes_at]
      simp [packedOrigin,first,fieldByte]
    · have later : i - f.width < (fs.map Field.width).sum := by omega
      rw [concatenate,Sequence.concat_right (show f.width ≤ i by omega)
        (show i < f.width+(concatenate env fs).size by simpa [concatenate_size] using total)]
      exact (ih _ later).trans (by simp [packedOrigin,first])

def Packet.encoded (f : Packet) (env : Ref → UInt256) := concatenate env f.fields

private theorem field_byte (p : UInt256) (env : Ref → UInt256) (fields : List Field) (v : Sequence) (a : Nat) :
    (fieldImage p env fields v).at a = ((lastOrigin p a fields).map (fieldByte env)).getD (v.at a) := by
  induction fields generalizing v with
  | nil => rfl
  | cons f fs ih =>
    change (fieldImage p env fs (store v (fieldStart p f) (f.operand.eval env))).at a = _
    rw [ih]
    cases found : lastOrigin p a fs with
    | some _ => simp [lastOrigin,found]
    | none =>
      rw [store,Sequence.imageWrite_contiguous]
      simp only [Sequence.ofBytes,Proof.Memory.be32_size] at *
      by_cases hit : fieldStart p f ≤ a ∧ a < fieldStart p f+32
      · have offset : a-fieldStart p f < 32 := by omega
        simp [lastOrigin,found,hit,offset,fieldByte,Proof.Memory.be32_size,Sequence.at]
      · simp [lastOrigin,found,hit]
        omega

private def hits (start address : Nat) : Prop := start ≤ address ∧ address < start+32
private instance (s a : Nat) : Decidable (hits s a) := inferInstanceAs (Decidable (_ ∧ _))

private theorem store_byte (v : Sequence) (p : Nat) (w : UInt256) (i : Nat) :
    (store v p w).at i = if hits p i then (IR.be32 w)[i-p]?.getD 0 else v.at i := by
  rw [store,Sequence.imageWrite_contiguous]
  simp only [Sequence.ofBytes,Proof.Memory.be32_size]
  by_cases h : hits p i
  · have below : i-p < 32 := by unfold hits at h; omega
    simp [hits,h.1,below,h.2,Sequence.at]
  · rw [if_neg h,if_neg (by unfold hits at h; omega)]

private theorem slice_bytes (a b : Sequence) (start : Nat)
    (agree : ∀ i < 32, a.at (start+i) = b.at (start+i)) :
    (a.slice start 32).toBytes = (b.slice start 32).toBytes := by
  apply Proof.Memory.bytes_ext (by simp [Sequence.slice])
  intro i bound
  have hi : i < 32 := by simpa [Sequence.slice] using bound
  rw [Sequence.toBytes_at,Sequence.toBytes_at,Sequence.slice_at hi,Sequence.slice_at hi,agree i hi]

private theorem read_store (m : Sequence) (p : Nat) (w : UInt256) : wordAt (store m p w) p = w := by
  have same : ((store m p w).slice p 32).toBytes = IR.be32 w := by
    apply Proof.Memory.bytes_ext (by simp [Sequence.slice,Proof.Memory.be32_size])
    intro i bound
    have hi : i < 32 := by simpa [Sequence.slice] using bound
    rw [Sequence.toBytes_at,Sequence.slice_at hi,store_byte,if_pos (by unfold hits; omega)]
    simp
  rw [wordAt,same,Proof.Memory.decode_be32]

theorem Packet.cursor_after (f : Packet) (p : UInt256) (env : Ref → UInt256) (m : Sequence) :
    wordAt (f.apply p env m).after f.slot = offsetWord p f.endOffset := read_store ..

def Packet.head (f : Packet) (p : UInt256) := offsetWord p f.headOffset
def Packet.start (f : Packet) (p : UInt256) := (offsetWord (f.head p) 32).toNat

/-- Geometric facts about the selected source base. The field-byte labels
    are independent of runtime arguments. No allocator invariant is assumed. -/
structure Normal (f : Packet) (p : UInt256) : Prop where
  total : f.width = (f.fields.map Field.width).sum
  widthOk : (UInt256.ofNat f.width).toNat = f.width
  lengthOk : UInt256.sub (offsetWord p (f.endOffset-32)) (f.head p) = UInt256.ofNat f.width
  cursor : ∀ i < 32, lastOrigin p (f.slot+i) f.fields = none
  header : ∀ i < 32, ¬ hits f.slot ((f.head p).toNat+i)
  data : ∀ i < f.width, ¬ hits f.slot (f.start p+i) ∧ ¬ hits (f.head p).toNat (f.start p+i) ∧
    lastOrigin p (f.start p+i) f.fields = packedOrigin f.fields i ∧ (packedOrigin f.fields i).isSome = true

private def checkEach (n : Nat) (P : Nat → Prop) [DecidablePred P] : Option (PLift (∀ i < n, P i)) :=
  if h : (List.range n).all (fun i => decide (P i)) then
    some ⟨fun i hi => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))⟩
  else none

def Packet.normal? (f : Packet) (p : UInt256) : Option (PLift (Normal f p)) := do
  if size : (UInt256.ofNat f.width).toNat = f.width ∧ f.width = (f.fields.map Field.width).sum then
    if length : UInt256.sub (offsetWord p (f.endOffset-32)) (f.head p) = UInt256.ofNat f.width then
      let c ← checkEach 32 (fun i => lastOrigin p (f.slot+i) f.fields = none)
      let h ← checkEach 32 (fun i => ¬hits f.slot ((f.head p).toNat+i))
      let d ← checkEach f.width (fun i => ¬hits f.slot (f.start p+i) ∧ ¬hits (f.head p).toNat (f.start p+i) ∧
        lastOrigin p (f.start p+i) f.fields = packedOrigin f.fields i ∧ (packedOrigin f.fields i).isSome = true)
      return ⟨⟨size.2,size.1,length,c.down,h.down,d.down⟩⟩
    else none
  else none

/-- The ordinary ABI operand is selected only with a checked base and the
    source cursor sample (or the previous allocation's proven cursor write).
    Complete payload equality holds for every field value and background. -/
theorem Packet.normal_data (f : Packet) (p : UInt256) (env : Ref → UInt256) (m : Sequence)
    (normal : Normal f p) (initial : wordAt m f.slot = f.head p) :
    (f.apply p env m).data.Equivalent (f.encoded env) := by
  let fields := fieldImage p env f.fields m
  have q : wordAt fields f.slot = f.head p := by
    have same := slice_bytes fields m f.slot (by intro i hi; simp [fields,field_byte,normal.cursor i hi])
    simpa only [wordAt,same] using initial
  let header := store fields (f.head p).toNat (UInt256.ofNat f.width)
  let after := store header f.slot (offsetWord p f.endOffset)
  have n : wordAt after (f.head p).toNat = UInt256.ofNat f.width := by
    have same := slice_bytes after header (f.head p).toNat (by intro i hi; dsimp only [after]; rw [store_byte,if_neg (normal.header i hi)])
    calc
      wordAt after (f.head p).toNat = wordAt header (f.head p).toNat := by simp only [wordAt,same]
      _ = _ := read_store ..
  change ((store (store fields (wordAt fields f.slot).toNat
    (UInt256.sub (offsetWord p (f.endOffset-32)) (wordAt fields f.slot))) f.slot
      (offsetWord p f.endOffset)).slice _ _).Equivalent _
  rw [q,normal.lengthOk]
  change (after.slice (f.start p) (wordAt after (f.head p).toNat).toNat).Equivalent _
  rw [n,normal.widthOk]
  refine ⟨normal.total.trans (concatenate_size env f.fields).symm,?_⟩
  intro i
  by_cases hi : i < f.width
  · obtain ⟨slotMiss,headerMiss,origin,present⟩ := normal.data i hi
    rw [Sequence.slice_at hi]; dsimp only [after,header,fields]
    rw [store_byte,if_neg slotMiss,store_byte,if_neg headerMiss,field_byte,origin]
    rw [encoded,concatenate_at env _ _ (normal.total ▸ hi)]
    cases found : packedOrigin f.fields i <;> simp_all
  · have beyond : ¬i < (f.fields.map Field.width).sum := normal.total ▸ hi
    simp [encoded,Sequence.at,Sequence.slice,hi,concatenate_size,beyond]
private def patches (env : Ref → UInt256) (fields : List Field) : List ErrorFrame.Patch :=
  fields.map fun f => ⟨f.offset,IR.be32 (f.operand.eval env)⟩

private theorem field_replay (p : UInt256) (env : Ref → UInt256) (fields : List Field) (b : ByteArray) :
    ErrorFrame.applyWrites p b (patches env fields) = fieldStores p env fields b := by
  induction fields generalizing b with
  | nil => rfl
  | cons f fs ih => exact ih _

/-- The input cursor word has already been sampled, or written by the
    preceding accepted allocation. Only intersections with the field writes
    can change it. Rebuild that word from the sample even when an earlier
    scalar forwarding pass no longer materializes its backing store. -/
def Packet.forward (f : Packet) (p : UInt256) (env : Ref → UInt256) (before : Sequence) : Result :=
  let old := IR.be32 (f.head p)
  let window := ErrorFrame.window p (patches env f.fields) f.slot 32 (fun i => old[i]?.getD 0)
  let q := UInt256.ofNat (Data.Bytes.bytesToBigEndianNat window.toBytes)
  f.finish p q (fieldImage p env f.fields before)

theorem Packet.forward_eq (f : Packet) (p : UInt256) (env : Ref → UInt256) {v : Sequence} {b : ByteArray}
    (ok : Matches v b) (sample : MachineState.readWord b f.slot = f.head p) :
    f.forward p env v = f.apply p env v := by
  have bytes := ErrorFrame.window_bytes p (patches env f.fields) f.slot 32 b
    (fun i => (IR.be32 (f.head p))[i]?.getD 0) (by
      intro i hi
      rw [← sample,ByteObservedWord.be32_readWord]
      exact Proof.Memory.read_byte _ _ _ _ hi)
  simp only [forward,apply]
  rw [bytes,field_replay,read_matches (fields_match p env f.fields ok)]
  rfl

theorem Packet.forward_source (f : Packet) (p : UInt256) (env : Ref → UInt256)
    {v : Sequence} {b : ByteArray} (ok : Matches v b) (sample : MachineState.readWord b f.slot = f.head p) :
    (f.forward p env v).Agrees (f.source p env b) := by
  rw [f.forward_eq p env ok sample]
  exact f.apply_source p env ok

end Decompiler.MemoryPresentation.PackedHash
