import Decompiler.Proof.Native

namespace Decompiler.Proof

open EvmSemantics EVM IR

set_option linter.unusedSimpArgs false in
private theorem push_data (c : Code) (pc : UInt256) (fork : Fork) (p : Operation.PushOp) :
    c.operationAt pc fork ≠ some (.Push p,none) := by
  have raw : Decode.decodeAt c.source pc.toNat ≠ some (.Push p,none) := by
    unfold Decode.decodeAt
    split
    · rename_i bound
      cases h : Decode.opcodeOf c.source[pc.toNat] with
      | none => simp [h]
      | some op => cases op <;> simp [h]
    · simp
  unfold Code.operationAt Code.sourceInstruction
  cases h : Decode.decodeAt c.source pc.toNat with
  | none => simp
  | some pair =>
    obtain ⟨op,imm⟩ := pair
    by_cases enable : op.availableInFork fork <;> simp_all [guard, failure, Alternative.failure, Bind.bind, Option.bind]

theorem canonical_successors (b : Body) (ok : b.Canonical) (pc : UInt256) :
    b.successors pc = sourceSuccessors b.image pc b.fork := by
  unfold Body.successors sourceSuccessors
  rw [ok pc]
  cases site : b.image.operationAt pc b.fork with
  | none => rfl
  | some pair =>
    obtain ⟨op,imm⟩ := pair
    cases op <;> try rfl
    case StopArith a => cases a <;> rfl
    case StackMemFlow a => cases a <;> rfl
    case System a => cases a <;> rfl
    case Push p =>
      cases imm with
      | none => exact False.elim (push_data b.image pc b.fork p site)
      | some v => obtain ⟨v,n⟩ := v; by_cases hz : p.width.val == 0 <;>
          simp [Instruction.lower, successorsOf, hz] <;> rfl

end Decompiler.Proof
