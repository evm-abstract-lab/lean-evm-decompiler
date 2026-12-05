import Decompiler.IR.Branch
import Decompiler.Bytecode

namespace Decompiler.IR

open EvmSemantics EVM

/-- Decoded source semantics are selected during translation. A site outside
    the physical image is the implicit STOP required by Osaka. -/
abbrev Decoded := Option (Operation × Option (UInt256 × Nat))

def missingAt (source : ByteArray) (pc : Nat) : Nat :=
  match source[pc]? with
  | some byte => pushWidth byte - (source.size - (pc+1))
  | none => 0

structure Code where
  source : ByteArray
  targets : Targets
  padding : Array Nat
  padding_ok : ∀ pc, padding[pc]?.getD 0 = missingAt source pc
  targets_ok : targets = Targets.compile source

def Code.compile (source : ByteArray) : Code where
  source := source
  targets := Targets.compile source
  padding := Array.ofFn fun i : Fin source.size => missingAt source i.val
  padding_ok pc := by
    by_cases h : pc < source.size
    · simp [h]
    · simp [h,missingAt]
  targets_ok := rfl

def Code.sourceInstruction (c : Code) (pc : Nat) : Decoded := Decode.decodeAt c.source pc

def Code.operationAt (c : Code) (pc : UInt256) (fork : Fork := .Osaka) : Decoded := do
  let (op,imm) ← c.sourceInstruction pc.toNat
  guard (op.availableInFork fork)
  return (op,imm)

end Decompiler.IR
