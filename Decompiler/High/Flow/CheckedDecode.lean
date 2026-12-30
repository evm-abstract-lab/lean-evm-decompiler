import Decompiler.High.Dispatcher
import Decompiler.High.Flow.Fetch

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

/-- Keep the reference decoder equation alongside the table result. -/
@[inline] def fetch? (src : ByteArray) (pc : Nat) :
    Option {r : Operation × Imm // DecompilerBase.Formal.decode src pc = some r} := do
  let ⟨entry,eq⟩ ← (Fetch.decode src pc).attach
  return ⟨entry,(Fetch.decode_eq src pc).symm.trans eq⟩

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

/-- Lookahead has the same completeness and byte bounds as the main
    walk. The caller can use this exact witness without decoding again. -/
@[inline] def fetchSite? (src : ByteArray) (pc : UInt256) :
    Option {r : Operation × Imm // Valid src pc r.1 r.2} := do
  let ⟨(op,imm),rd⟩ ← fetch? src pc.toNat
  let ⟨site⟩ ← checkedSite? src pc (op := op) (imm := imm) rd
  return ⟨(op,imm),site⟩

theorem fetchSite_iff (src : ByteArray) (pc : UInt256) (op : Operation) (imm : Imm) :
    (fetchSite? src pc).map Subtype.val = some (op,imm) ↔ Valid src pc op imm := by
  constructor
  · intro found
    obtain ⟨⟨v,site⟩,_,same⟩ := Option.map_eq_some_iff.mp found
    change v = (op,imm) at same
    subst v
    exact site
  · intro site
    have eq := (Fetch.decode_eq src pc.toNat).trans site.2.2
    have read : fetch? src pc.toNat = some ⟨(op,imm),site.2.2⟩ := by
      unfold fetch?
      rw [Option.attach_eq_some _ ⟨(op,imm),eq⟩]
      rfl
    have known := (checkedSite_iff src pc site.2.2).mpr site
    obtain ⟨v,got⟩ := Option.isSome_iff_exists.mp known
    simp [fetchSite?,read,got]

end Decompiler.High.Flow
