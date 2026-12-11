import Std

namespace Decompiler.Reading.SampleBarriers

/-- The three original sampled-operation policies. This index only speeds
    up the final open-interval query; it does not authorize motion across a
    different block, a redefinition, an unknown jump or a GAS instruction. -/
inductive Kind where
  | memory
  | ordered
  | calls

def Kind.opcodes : Kind → List UInt8
  | .memory => [0x52,0x53,0x37,0x39,0x3c,0x3e,0x5e,0xf0,0xf1,0xf2,0xf4,0xf5,0xfa]
  | .ordered => [0x55,0x5d,0xf0,0xf1,0xf2,0xf4,0xf5,0xfa,0xff]
  | .calls => [0xf0,0xf1,0xf2,0xf4,0xf5,0xfa]

abbrev Input := List (Nat × UInt8)

def positions (input : Input) (kind : Kind) : List Nat :=
  input.filterMap fun (pc,opcode) => if kind.opcodes.contains opcode then some pc else none

def occurs (input : Input) (kind : Kind) (first last : Nat) : Bool :=
  input.any fun (pc,opcode) => first < pc && pc < last && kind.opcodes.contains opcode

/-- Tied to the complete source-PC/opcode list. The proof covers absent
    barriers, repeated PCs and every possible query interval. -/
structure Cache (input : Input) where
  sites : Kind → List Nat
  correct : ∀ kind, sites kind = positions input kind

def compute (input : Input) : Cache input :=
  let memory := positions input .memory
  let ordered := positions input .ordered
  let calls := positions input .calls
  ⟨(fun | .memory => memory | .ordered => ordered | .calls => calls),by
    intro kind
    cases kind <;> rfl⟩

def Cache.between {input : Input} (cache : Cache input) (kind : Kind) (first last : Nat) : Bool :=
  (cache.sites kind).any fun pc => first < pc && pc < last

theorem Cache.between_eq {input : Input} (cache : Cache input) (kind : Kind) (first last : Nat) :
    cache.between kind first last = occurs input kind first last := by
  unfold Cache.between
  rw [cache.correct]
  simp only [positions,List.any_filterMap,occurs]
  congr 1
  funext item
  cases kind.opcodes.contains item.2 <;> simp

end Decompiler.Reading.SampleBarriers
