import Decompiler.Memory.PackedHash
import Decompiler.Reading.CallDataFacts

namespace Decompiler.MemoryObjects
open EvmSemantics SSA MemoryBytes MemoryPresentation
open MemoryPresentation.PackedHash (Matches)

/-- A zero-byte EVM copy keeps the byte image's old extent, even for a
    destination far beyond it. The value is immutable and may have symbolic size. -/
def put (image : Sequence) (at_ : Nat) (value : Sequence) : Sequence :=
  if value.size == 0 then image else image.imageWrite at_ false value

theorem put_matches {image : Sequence} {m : ByteArray} (ok : Matches image m)
    {v : Sequence} {data : ByteArray} (bytes : Matches v data) (at_ : Nat) :
    Matches (put image at_ v) (MachineState.writeBytes m data at_) := by
  by_cases empty : v.size = 0
  · have zero : data.size = 0 := bytes.1 ▸ empty
    simpa [put,empty,MachineState.writeBytes,zero] using ok
  · have nz : data.size ≠ 0 := bytes.1 ▸ empty
    refine ⟨?_,?_⟩
    · simp [put,Sequence.imageWrite,MachineState.writeBytes_size,nz,ok.1,bytes.1]
    · intro i
      simp only [put,beq_iff_eq,ite_eq_right empty]
      exact Sequence.imageWrite_writeBytes _ _ _ _ ok.2 bytes.1 bytes.2 at_ i

def putWord (image : Sequence) (at_ : UInt256) (w : UInt256) : Sequence :=
  put image at_.toNat (.ofBytes (IR.be32 w))

theorem putWord_matches {image : Sequence} {m : ByteArray} (ok : Matches image m)
    (at_ w : UInt256) : Matches (putWord image at_ w) (MachineState.writeBytes m (IR.be32 w) at_.toNat) :=
  put_matches ok (PackedHash.ofBytes_matches _) _

theorem slice_source (src : ByteArray) (offset width : Nat) :
    Matches ((Sequence.ofBytes src).slice offset width) (MachineState.readPadded src offset width) := by
  have same := Sequence.readPadded src offset width
  exact ⟨same.1.symm,fun i => (same.2 i).symm.trans (Sequence.ofBytes_at _ _)⟩

theorem zero_from_end (src : ByteArray) (n : Nat) :
    ((Sequence.ofBytes src).slice src.size n).Equivalent (Sequence.zero n) := by
  refine ⟨rfl,?_⟩
  intro i
  by_cases h : i < n
  · rw [Sequence.slice_at h,Sequence.ofBytes_at,Sequence.zero_at,getElem?_neg _ _ (by omega)]
    rfl
  · simp [Sequence.slice,Sequence.at,Sequence.zero,h]

/-- CALLDATASIZE is a word in the reference model. An unrealistically large
    host buffer can wrap its size into an earlier offset. -/
def fromCalldataEnd (src : ByteArray) (n : Nat) : Sequence :=
  if src.size < UInt256.size then Sequence.zero n else
    (Sequence.ofBytes src).slice (UInt256.ofNat src.size).toNat n

theorem fromCalldataEnd_source (src : ByteArray) (n : Nat) :
    (fromCalldataEnd src n).Equivalent ((Sequence.ofBytes src).slice (UInt256.ofNat src.size).toNat n) := by
  unfold fromCalldataEnd
  split
  · rename_i fits
    rw [show (UInt256.ofNat src.size).toNat = src.size from Nat.mod_eq_of_lt fits]
    exact ⟨rfl,fun i => ((zero_from_end src n).2 i).symm⟩
  · exact ⟨rfl,fun _ => rfl⟩

theorem returnCopy_inBounds (src : ByteArray) : (UInt256.ofNat src.size).toNat ≤ src.size :=
  Nat.mod_le ..

inductive CopyKind where
  | calldataWords | returnBytes
  deriving BEq, DecidableEq, Inhabited, Repr

structure Copy where
  owner : Nat
  base : Ref
  count : Ref
  offset : Ref
  slot : UInt256
  cursorStore : Nat
  headerStore : Nat
  copy : Nat
  tailStore : Option Nat
  kind : CopyKind
  deriving Inhabited

def Copy.byteLength (f : Copy) (n : UInt256) :=
  if f.kind == .calldataWords then UInt256.mul 32 n else n

def Copy.advance (f : Copy) (n : UInt256) : UInt256 :=
  if f.kind == .calldataWords then UInt256.add 32 (f.byteLength n)
  else UInt256.land (UInt256.add n 63) (UInt256.lnot 31)

structure Allocation where
  after : Sequence
  data : Sequence
  base : UInt256
  next : UInt256
  count : UInt256

/-- The cursor store precedes the header. Payload and optional trailing
    zero follow them in source order even if an address wraps into a header. -/
def Copy.apply (f : Copy) (env : Ref → UInt256) (src : ByteArray) (image : Sequence) : Allocation :=
  let p := env f.base
  let n := env f.count
  let w := f.byteLength n
  let dest := UInt256.add p 32
  let next := UInt256.add p (f.advance n)
  let data := (Sequence.ofBytes src).slice (env f.offset).toNat w.toNat
  let header := putWord (putWord image f.slot next) p n
  let copied := put header dest.toNat data
  let after := if f.tailStore.isSome then putWord copied (UInt256.add dest w) 0 else copied
  ⟨after,data,p,next,n⟩

def Copy.source (f : Copy) (env : Ref → UInt256) (src m : ByteArray) : ByteArray :=
  let p := env f.base
  let n := env f.count
  let w := f.byteLength n
  let dest := UInt256.add p 32
  let next := UInt256.add p (f.advance n)
  let m := MachineState.writeBytes (MachineState.writeBytes m (IR.be32 next) f.slot.toNat) (IR.be32 n) p.toNat
  let m := MachineState.writeBytes m (MachineState.readPadded src (env f.offset).toNat w.toNat) dest.toNat
  if f.tailStore.isSome then MachineState.writeBytes m (IR.be32 0) (UInt256.add dest w).toNat else m

theorem Copy.apply_source (f : Copy) (env : Ref → UInt256) (src : ByteArray)
    {v : Sequence} {b : ByteArray} (ok : Matches v b) :
    Matches (f.apply env src v).after (f.source env src b) ∧
      (f.apply env src v).data.toBytes = MachineState.readPadded src (env f.offset).toNat (f.byteLength (env f.count)).toNat := by
  let p := env f.base
  let n := env f.count
  let w := f.byteLength n
  let dest := UInt256.add p 32
  let next := UInt256.add p (f.advance n)
  have stored := putWord_matches (putWord_matches ok f.slot next) p n
  have copied := put_matches stored (slice_source src (env f.offset).toNat w.toNat) dest.toNat
  constructor
  · simp only [apply,source]; split
    · exact putWord_matches copied _ 0
    · exact copied
  · exact PackedHash.slice_matches (PackedHash.ofBytes_matches src) _ _

/-- An ABI field is captured once at its source store. The slot word is
    sampled before the selector or tuple fields overwrite any bytes. -/
structure WordFrame where
  owner : Nat
  base : Ref
  slot : UInt256
  selector : Option UInt256
  fields : List PackedHash.Field
  reload : Nat
  consumer : Nat
  terminal : Bool
  outputCapacity : Option UInt256
  deriving Inhabited

def WordFrame.width (f : WordFrame) := (f.fields.map PackedHash.Field.width).sum

structure FrameResult where
  after : Sequence
  data : Sequence
  start : UInt256
  width : UInt256

def WordFrame.apply (f : WordFrame) (env : Ref → UInt256) (before : Sequence) : FrameResult :=
  let p := env f.base
  let ws := f.fields.map fun w => (⟨w.offset,IR.be32 (w.operand.eval env)⟩ : ErrorFrame.Patch)
  let word := ErrorFrame.window p ws f.slot.toNat 32 (fun i => (IR.be32 p)[i]?.getD 0)
  let q := UInt256.ofNat (Data.Bytes.bytesToBigEndianNat word.toBytes)
  let after := PackedHash.fieldImage p env f.fields before
  let n := UInt256.sub (UInt256.add p (UInt256.ofNat f.width)) q
  ⟨after,after.slice q.toNat n.toNat,q,n⟩

private theorem patches_eq (env : Ref → UInt256) (p : UInt256) (fs : List PackedHash.Field) (b : ByteArray) :
    ErrorFrame.applyWrites p b (fs.map fun w => ⟨w.offset,IR.be32 (w.operand.eval env)⟩) =
      PackedHash.fieldStores p env fs b := by
  induction fs generalizing b with
  | nil => rfl
  | cons field fs ih => exact ih _

theorem WordFrame.apply_source (f : WordFrame) (env : Ref → UInt256) {v : Sequence} {b : ByteArray}
    (ok : Matches v b) (sampled : MachineState.readWord b f.slot.toNat = env f.base) :
    let out := f.apply env v
    let m := PackedHash.fieldStores (env f.base) env f.fields b
    let q := MachineState.readWord m f.slot.toNat
    let n := UInt256.sub (UInt256.add (env f.base) (UInt256.ofNat f.width)) q
    Matches out.after m ∧ out.start = q ∧ out.width = n ∧ out.data.toBytes = MachineState.readPadded m q.toNat n.toNat := by
  let ws := f.fields.map fun w => (⟨w.offset,IR.be32 (w.operand.eval env)⟩ : ErrorFrame.Patch)
  have prior := ErrorFrame.window_bytes (env f.base) ws f.slot.toNat 32 b
    (fun i => (IR.be32 (env f.base))[i]?.getD 0) (by intro i hi; rw [←sampled,ByteObservedWord.be32_readWord]; exact Proof.Memory.read_byte _ _ _ _ hi)
  have stored := PackedHash.fields_match (env f.base) env f.fields ok
  simp only [apply]
  rw [prior,show ErrorFrame.applyWrites (env f.base) b ws = _ from patches_eq env _ f.fields b]
  exact ⟨stored,rfl,rfl,PackedHash.slice_matches stored _ _⟩

def WordFrame.encoded (f : WordFrame) (env : Ref → UInt256) := PackedHash.concatenate env f.fields

structure Ordinary (f : WordFrame) (p : UInt256) : Prop where
  exactWidth : (UInt256.ofNat f.width).toNat = f.width
  cursor : ∀ i < 32, PackedHash.lastOrigin p (f.slot.toNat+i) f.fields = none
  bytes : ∀ i < f.width, PackedHash.lastOrigin p (p.toNat+i) f.fields = PackedHash.packedOrigin f.fields i ∧
    (PackedHash.packedOrigin f.fields i).isSome = true

private def every (n : Nat) (P : Nat → Prop) [DecidablePred P] : Option (PLift (∀ i < n, P i)) :=
  if h : (List.range n).all (fun i => decide (P i)) then
    some ⟨fun i hi => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))⟩
  else none

def WordFrame.ordinary? (f : WordFrame) (p : UInt256) : Option (PLift (Ordinary f p)) := do
  if w : (UInt256.ofNat f.width).toNat = f.width then
    let c ← every 32 (fun i => PackedHash.lastOrigin p (f.slot.toNat+i) f.fields = none)
    let d ← every f.width (fun i => PackedHash.lastOrigin p (p.toNat+i) f.fields = PackedHash.packedOrigin f.fields i ∧
      (PackedHash.packedOrigin f.fields i).isSome = true)
    return ⟨⟨w,c.down,d.down⟩⟩
  else none

theorem WordFrame.ordinary_data (f : WordFrame) (env : Ref → UInt256) {v : Sequence} {m : ByteArray}
    (ok : Matches v m) (sample : MachineState.readWord m f.slot.toNat = env f.base)
    (cert : Ordinary f (env f.base)) :
    (f.apply env v).data.Equivalent (f.encoded env) := by
  let p := env f.base
  let fields := PackedHash.fieldImage p env f.fields v
  have physical := PackedHash.fields_match p env f.fields ok
  have cur : PackedHash.wordAt fields f.slot.toNat = p := by
    have same := PackedHash.slice_bytes fields v f.slot.toNat (by
      intro i hi
      change (PackedHash.fieldImage (env f.base) env f.fields v).at _ = _
      rw [PackedHash.field_byte,cert.cursor i hi]; rfl)
    calc
      PackedHash.wordAt fields f.slot.toNat = PackedHash.wordAt v f.slot.toNat :=
        congrArg (fun b => UInt256.ofNat (Data.Bytes.bytesToBigEndianNat b)) same
      _ = p := (PackedHash.read_matches ok _).trans sample
  have src := f.apply_source env ok sample
  have start : (f.apply env v).start = p := src.2.1.trans ((PackedHash.read_matches physical _).symm.trans cur)
  have count : (f.apply env v).width = UInt256.ofNat f.width := by
    change UInt256.sub (UInt256.add p (UInt256.ofNat f.width)) (f.apply env v).start = _
    rw [start,Reading.WordLayout.add_sub_left_cancel]
  change (fields.slice (f.apply env v).start.toNat (f.apply env v).width.toNat).Equivalent _
  rw [start,count,cert.exactWidth]
  refine ⟨(PackedHash.concatenate_size env f.fields).symm,?_⟩
  intro i
  by_cases hi : i < f.width
  · obtain ⟨label,present⟩ := cert.bytes i hi
    rw [Sequence.slice_at hi,encoded,PackedHash.concatenate_at env _ _ hi]
    change (PackedHash.fieldImage p env f.fields v).at _ = _
    rw [PackedHash.field_byte,label]
    cases h : PackedHash.packedOrigin f.fields i with
    | none => simp [h] at present
    | some _ => rfl
  · have beyond : ¬i < (f.fields.map PackedHash.Field.width).sum := hi
    simp [encoded,Sequence.at,Sequence.slice,hi,PackedHash.concatenate_size,beyond]

end Decompiler.MemoryObjects
