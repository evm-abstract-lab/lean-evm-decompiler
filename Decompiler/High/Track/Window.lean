import Decompiler.Proof.Segments
import Decompiler.Proof.DecodedWord

/-!
Update a previously known 32-byte word at a possibly unaligned address.
Only the intersection with the written range is materialized. In
particular a large abstract offset never becomes an allocation size.
-/
namespace Decompiler.High.Track
open EvmSemantics Proof.Memory

/-- Copy at most 32 bytes, relative to the saved word's beginning.
    The high addresses are compared as natural byte offsets, after
    the EVM has evaluated each address as a modular word. -/
def patchWord (p dst : Nat) (v : UInt256) (data : ByteArray) : UInt256 :=
  let start := dst-p
  let skip := p-dst
  if 32 ≤ start || data.size ≤ skip then v else
    let part := MachineState.readPadded data skip (min (32-start) (data.size-skip))
    MachineState.readWord (MachineState.writeBytes (IR.be32 v) part start) 0

theorem patchWord_eq (m data : ByteArray) (p dst : Nat) :
    patchWord p dst (MachineState.readWord m p) data =
      MachineState.readWord (MachineState.writeBytes m data dst) p := by
  dsimp only [patchWord]
  split
  · rename_i away
    simp only [Bool.or_eq_true,decide_eq_true_eq] at away
    rw [MachineState.readWord,MachineState.readWord,outside_slice _ _ _ _ _ (by omega)]
  · rw [be32_readWord]
    apply congrArg UInt256.ofNat
    apply congrArg Data.Bytes.bytesToBigEndianNat
    apply bytes_ext (by simp)
    intro i bound
    rw [read_size] at bound
    rw [read_byte _ _ _ _ bound,read_byte _ _ _ _ bound,Nat.zero_add,
      MachineState.writeBytes_getElem?_getD,MachineState.writeBytes_getElem?_getD,read_size]
    split
    · rw [ite_eq_left (by omega),read_byte _ _ _ _ (by omega)]
      congr 2
      omega
    · rw [ite_eq_right (by omega),read_byte _ _ _ _ bound]

end Decompiler.High.Track
