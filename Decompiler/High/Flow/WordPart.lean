import Decompiler.High.Flow.StoreBytes

namespace Decompiler.High.Flow.Bytes
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

def pack (v : Arg) : Expr := .apply "pack_bytes" [.uint 256] [SmallConstants.compactArg v]

theorem wholeWord (v : UInt256) :
    MachineState.readPadded (IR.be32 v) 0 32 = IR.be32 v := by
  apply Proof.Memory.bytes_ext (by simp [Proof.Memory.be32_size])
  intro j bound
  rw [Proof.Memory.read_size] at bound
  rw [Proof.Memory.read_byte _ _ _ _ bound,Nat.zero_add]

/-- Show the bytes that survive a partial constant write, for example
    the four-byte prefix of a panic. A whole ABI word retains its type.
    The length guard bounds allocation independently of source values. -/
def wordPart (v : Arg) (offset n : Nat) : Expr :=
  if n = 32 then pack v
  else if let .literal word := v then
    .literal (Bytes.snapshot (MachineState.readPadded (IR.be32 word) offset (min n 32)))
  else Bytes.slice (pack v) (.literal (.ofNat offset)) (.literal (.ofNat n))

theorem wordPart_eval {src s env d v val} (r : Ready src s) (value : Arg.word env v = some val)
    (offset n : Nat) (ok : offset+n ≤ 32) :
    Bytes.Eval d s env (wordPart v offset n)
      (Bytes.snapshot (MachineState.readPadded (IR.be32 val) offset n)) := by
  have full : Bytes.Eval d s env (pack v) (Bytes.snapshot (IR.be32 val)) :=
    Bytes.unary r (SmallConstants.compactArg_eval r value) (Bytes.packValue false val)
  unfold wordPart
  split
  · subst n
    have first : offset = 0 := by omega
    rw [first,wholeWord]; exact full
  split
  · cases value
    rw [Nat.min_eq_left (by omega : n ≤ 32)]
    exact fun _ => Silent.one (liveStep r rfl)
  · have limit : 32 < UInt256.size := by decide
    have start : (UInt256.ofNat offset).toNat = offset := Nat.mod_eq_of_lt (by omega)
    have size : (UInt256.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
    have get := Bytes.slice_eval r full
      (show Arg.word env (.literal (.ofNat offset)) = some (.ofNat offset) from rfl)
      (show Arg.word env (.literal (.ofNat n)) = some (.ofNat n) from rfl)
    rw [start,size] at get
    exact get

end Decompiler.High.Flow.Bytes
