import Decompiler.High.Dispatcher

/-!
Keep the decoder equation while unpacking a successful read. The proof of
`Dispatcher.Valid` also needs the physical opcode and a complete immediate.
None of those checks require decoding a second time or comparing two copies
of a 256-bit immediate.
-/
namespace Decompiler.High.Flow
open EvmSemantics EVM
open Dispatcher (Valid)
open DecompilerBase.Formal (Imm)

@[inline] def checkedSite? (src : ByteArray) (pc : UInt256) {op : Operation} {imm : Imm}
    (read : DecompilerBase.Formal.decode src pc.toNat = some (op,imm)) :
    Option (PLift (Valid src pc op imm)) :=
  match atPC : src[pc.toNat]? with
  | none => none
  | some byte =>
    if complete : pushWidth byte ≤ src.size - (pc.toNat+1) then
      some ⟨by simp [Valid,atPC,complete,read]⟩
    else none

/-- For this decoded instruction, the check has the same acceptance
    condition as checking its complete site from scratch. -/
theorem checkedSite_iff (src : ByteArray) (pc : UInt256) {op : Operation} {imm : Imm}
    (read : DecompilerBase.Formal.decode src pc.toNat = some (op,imm)) :
    (checkedSite? src pc read).isSome = true ↔ Valid src pc op imm := by
  unfold checkedSite?
  split
  · rename_i absent
    simp [Valid,absent]
  · rename_i byte atPC
    split <;> simp_all [Valid]

end Decompiler.High.Flow
