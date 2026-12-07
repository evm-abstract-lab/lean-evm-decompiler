import Decompiler.IR.Body
import Decompiler.IR.Optimized.Values

namespace Decompiler.IR.Optimized

open EvmSemantics

/-- A specialized SSA instruction carries its named inputs and parallel
    edge arguments. Its certificate is erased by the Lean compiler. -/
structure Point where
  pc : UInt256
  instruction : Instruction
  registers : Nat
  incoming : List (ValueId registers)
  ports : Plan (ValueId registers)
  agrees : ports = instruction.specialize incoming

def Point.bind (pc : UInt256) (i : Instruction) (n : Nat) (names : List (ValueId n)) : Point :=
  ⟨pc,i,n,names,i.specialize names,rfl⟩

private def Point.use? (p : Point) (pc : UInt256) (i : Instruction) {n : Nat} (names : List (ValueId n)) :
    Option {ports : Plan (ValueId n) // ports = i.specialize names} := by
  obtain ⟨at_,op,k,input,ports,cert⟩ := p
  if size : k = n then
    subst k
    if same : at_ = pc ∧ op = i ∧ input = names then
      exact some ⟨ports, by rw [cert,same.2.1,same.2.2]⟩
    else exact none
  else exact none

private def Point.nextSignature (p : Point) (flow : DefUse) : Option (Σ n, List (ValueId n)) :=
  match p.instruction.action with
  | .branch _ | .system _ | .stop | .invalid | .unavailable => none
  | .checkpoint _ => p.ports.parallel.map (⟨p.registers,·⟩)
  | _ => if p.instruction.produced == 1 then
      if flow.single.contains p.pc.toNat || flow.masks.contains p.pc.toNat || flow.copies.contains p.pc.toNat then none else
        some ⟨p.registers+1, .reg (Fin.last p.registers) (some p.pc.toNat) :: p.ports.remaining.map (ValueId.map Fin.castSucc)⟩
    else some ⟨p.registers,p.ports.remaining⟩

/-- Compile a straight-line region in advance. Fuel bounds speculative
    compilation; the next region can begin at any checkpoint. -/
def continuation (b : Body) (flow : DefUse) (p : Point) : Nat → List Point
  | 0 => []
  | fuel+1 => Id.run do
    let some ⟨arity,names⟩ := p.nextSignature flow | return []
    let pc := p.pc + UInt256.ofNat p.instruction.span
    if b.image.targets.accepts pc.toNat || pc.toNat ≥ b.image.source.size then return []
    let next := Point.bind pc (b.atPC pc) arity names
    return next :: continuation b flow next fuel

structure Selection (i : Instruction) {n : Nat} (names : List (ValueId n)) where
  ports : Plan (ValueId n)
  rest : List Point
  agrees : ports = i.specialize names

def select (b : Body) (flow : DefUse) (pc : UInt256) (i : Instruction) {n : Nat} (names : List (ValueId n))
    (scheduled : List Point) : Selection i names := Id.run do
  if let p :: tail := scheduled then
    if let some checked := p.use? pc i names then
      return ⟨checked.val,tail,checked.property⟩
  let first := Point.bind pc i n names
  return ⟨first.ports,continuation b flow first 31,first.agrees⟩

end Decompiler.IR.Optimized
