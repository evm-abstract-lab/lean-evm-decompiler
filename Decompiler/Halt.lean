import Decompiler.Bytecode

namespace Decompiler

open EvmSemantics

/-- The designated INVALID byte and bytes without an active Osaka instruction. -/
def invalidInOsaka (b : UInt8) : Bool :=
  match EVM.Decode.opcodeOf b with
  | none => true
  | some o => !o.availableInFork .Osaka || (o matches .System .INVALID)

abbrev InvalidOpcode := {b : UInt8 // invalidInOsaka b = true}

/-- Source instructions that end the current frame. The physical instruction
    still runs, including its gas, stack checks and any effects. -/
inductive HaltOp where
  | stop | return_ | revert_ | selfdestruct
  | invalid (opcode : InvalidOpcode)
  deriving DecidableEq, Repr, Inhabited

def HaltOp.opcode : HaltOp → UInt8
  | .stop => 0x00
  | .return_ => 0xf3
  | .revert_ => 0xfd
  | .selfdestruct => 0xff
  | .invalid b => b.val

def HaltOp.decode? (b : UInt8) : Option HaltOp :=
  if h : invalidInOsaka b = true then some (.invalid ⟨b,h⟩) else
    match b with
    | 0x00 => some .stop
    | 0xf3 => some .return_
    | 0xfd => some .revert_
    | 0xff => some .selfdestruct
    | _ => none

@[simp] theorem HaltOp.decode_opcode (h : HaltOp) : decode? h.opcode = some h := by
  cases h with
  | invalid b => simp [decode?,opcode,b.property]
  | _ => rfl

theorem HaltOp.opcode_of_decode {b : UInt8} {h : HaltOp} (hit : decode? b = some h) :
    h.opcode = b := by
  unfold decode? at hit
  split at hit
  · cases hit; rfl
  · split at hit <;> cases hit <;> rfl

end Decompiler
