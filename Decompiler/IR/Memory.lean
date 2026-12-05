import EvmSemantics.Machine.MachineState

namespace Decompiler.IR
open EvmSemantics

/-- Store-site operands offered at a use. Several origins denote an incoming
    memory phi. The runtime checks the active definition and byte interval. -/
structure MemoryUse where
  first : List Nat := []
  second : List Nat := []
  deriving BEq, DecidableEq, Inhabited, Repr

inductive MemoryMode where
  | concrete | words (uses : Array MemoryUse)
  deriving DecidableEq, BEq, Repr, Inhabited

def MemoryMode.useAt : MemoryMode → Nat → MemoryUse
  | .concrete, _ => {}
  | .words uses, pc => uses[pc]?.getD {}

/-- A word definition belongs to its dynamic activation, even if a loop executes
    the same store site twice. Offsets are byte offsets, with no alignment assumption. -/
structure WordWrite where
  offset : Nat
  value : UInt256
  site : Nat
  deriving Inhabited

def be32 (w : UInt256) := Data.Bytes.natToBytesPadded w.toNat 32

/-- The incoming byte image and the most recent word definitions constitute
    the memory argument of a block. Actual edges pass their own version. -/
structure Memory where
  base : ByteArray := .empty
  words : List WordWrite := []
  deriving Inhabited

def Memory.replay (base : ByteArray) : List WordWrite → ByteArray
  | [] => base
  | w :: ws => MachineState.writeBytes (replay base ws) (be32 w.value) w.offset

def Memory.bytes (m : Memory) := replay m.base m.words

def Memory.store (m : Memory) (offset : Nat) (value : UInt256) (site : Nat) : Memory :=
  if m.words.length < 32 then {m with words := ⟨offset,value,site⟩ :: m.words}
  else ⟨m.bytes,[⟨offset,value,site⟩]⟩

def Memory.findWord (offset : Nat) (sites : List Nat) : List WordWrite → Option UInt256
  | [] => none
  | w :: ws =>
    if offset = w.offset then (some w.value).filter (fun _ => sites.isEmpty || sites.contains w.site)
    else if offset + 32 ≤ w.offset ∨ w.offset + 32 ≤ offset then findWord offset sites ws
    else none

def Memory.load (m : Memory) (offset : Nat) (sites : List Nat) : UInt256 :=
  match findWord offset sites m.words with
  | some value => value
  | none => MachineState.readWord m.bytes offset

def Memory.slice (m : Memory) (offset size : Nat) (use : MemoryUse) : ByteArray := Id.run do
  if size = 32 then
    if let some a := findWord offset use.first m.words then return be32 a
  if size = 64 then
    if let some a := findWord offset use.first m.words then
      if let some b := findWord (offset+32) use.second m.words then return be32 a ++ be32 b
  return MachineState.readPadded m.bytes offset size

end Decompiler.IR
