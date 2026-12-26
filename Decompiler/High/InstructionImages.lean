import EvmIR.IR.Body
import Lean.Data.Json

/-!
The HIR proof object includes an instruction for every byte offset.
The same instruction often occurs thousands of times. Use the source
byte only as a table index, and reuse a JSON subtree only when the
entire actual stored instruction agrees, including its length and fee.
-/
namespace Decompiler.High.InstructionImages
open Lean EvmSemantics EVM

def render (i : IR.Instruction) := Json.mkObj [
  ("action",toJson (reprStr i.action)),("baseGas",toJson i.fee),("required",toJson i.required),
  ("produced",toJson i.produced),("span",toJson i.span)]

private structure Cached where
  instruction : IR.Instruction
  image : Json
  exactImage : image = render instruction

private def create (bytes : ByteArray) : Cached :=
  let i := IR.Instruction.lower .Osaka (Decode.decodeAt bytes 0)
  ⟨i,render i,rfl⟩

private def table : Thunk (Array Cached) := Thunk.mk fun _ =>
  Array.ofFn fun i : Fin 512 =>
    if i.val < 256 then create ⟨#[i.val.toUInt8]⟩
    else create ⟨#[0x60,(i.val-256).toUInt8]⟩

private def index (bytes : ByteArray) (pc : Nat) :=
  let b := bytes[pc]?.getD 0
  if b == 0x60 then 256 + (bytes[pc+1]?.getD 0).toNat else b.toNat

private def atByte (bytes : ByteArray) (pc : Nat) (actual : IR.Instruction) :
    {j : Json // j = render actual} :=
  match table.get[index bytes pc]? with
  | none => ⟨render actual,rfl⟩
  | some row =>
    if hit : row.instruction = actual then ⟨row.image,row.exactImage.trans (congrArg render hit)⟩
    else ⟨render actual,rfl⟩

def renderAll (bytes : ByteArray) (items : Array IR.Instruction) : Array Json :=
  if items.size < 256 then items.map render
  else items.mapIdx (fun pc i => (atByte bytes pc i).val)

/-- The table need not be complete and the source need not even match.
    In all cases the wire representation is the original HIR image. -/
theorem renderAll_eq (bytes : ByteArray) (items : Array IR.Instruction) :
    renderAll bytes items = items.map render := by
  unfold renderAll
  split
  · rfl
  apply Array.ext (by simp)
  intro i hi hj
  rw [Array.getElem_mapIdx,Array.getElem_map]
  have : i < items.size := by simpa using hi
  exact (atByte bytes i items[i]).property

end Decompiler.High.InstructionImages
