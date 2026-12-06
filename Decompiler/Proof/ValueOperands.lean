import Decompiler.IR.ValueExecution
import Decompiler.Proof.ValueCoverage

namespace Decompiler.Proof.ValueOperands
open EvmSemantics EVM IR Flow

/-- The abstract type of an operand contains precisely the information which
    the block binder uses. A parameter never needs the concrete word to be known. -/
theorem bind_available (w : BoundWord) (p : Nat) (op : Operand) (ok : op.admits p (w.shape.operand p)) :
    op.bind p w = some ⟨w,rfl⟩ := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · have eq : op = w.shape.operand p := by simpa using h
    subst op
    cases w <;> simp [Word.shape,Word.operand,Operand.bind]
  · have eq : op = .argument p := by simpa using h
    subst op
    simp [Operand.bind]

private theorem same_operand (w : BoundWord) (p : Nat) : w.shape.operand p = w.operand p := by
  cases w <;> rfl

/-- After the incoming SSA slot is defined, every accepted word operand is
    bound directly, including different values passed from different predecessors. -/
theorem word_available {b : ByteArray} {cs : Cells UInt256 AccountAddress} (valid : ValueCells.Holds cs b)
    {p : UInt256} {w op} {rule : Rule} (cell : Cells.find cs p.toNat = some w)
    (published : rule.word = some op) (ok : op.admits p.toNat (w.operand p.toNat)) :
    ((directWord b cs valid (.lit p) rule).map (·.val)) = some w := by
  rw [← same_operand] at ok
  simp only [directWord,published,bind,Option.bind]
  split
  · rename_i h; simp_all
  · rename_i x h
    obtain rfl := Option.some.inj (h.symm.trans cell)
    simp [bind_available _ _ _ ok]

private theorem binds (p : Nat) (xs : List BoundWord) (ops : List Operand)
    (ok : admitsWords p ops (wordOperands p xs)) : bindWords p xs ops = some ⟨xs,rfl⟩ := by
  induction xs generalizing p ops with
  | nil => cases ops <;> first | rfl | contradiction
  | cons w ws ih =>
    cases ops with
    | nil => contradiction
    | cons op ops =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      rw [← same_operand] at head
      simp [bindWords,bind_available _ _ _ head,ih _ _ tail]

/-- Accepted payloads are assembled from the incoming words for the entire
    requested range. There is no byte comparison against a candidate buffer. -/
theorem bytes_available {b : ByteArray} {cs : Cells UInt256 AccountAddress} (valid : ValueCells.Holds cs b)
    {p n : UInt256} {xs ops} {rule : Rule} (cells : Cells.words cs (.lit p) (.lit n) = some xs)
    (published : rule.bytes = some ops) (ok : admitsWords p.toNat ops (wordOperands p.toNat xs)) :
    ((directBytes b cs valid (.lit p) (.lit n) rule).map (·.val)) = some xs := by
  simp only [directBytes,published,bind,Option.bind]
  split
  · rename_i h; simp_all
  · rename_i ys h
    obtain rfl := Option.some.inj (h.symm.trans cells)
    simp [Word.number,binds _ _ _ ok]

end Decompiler.Proof.ValueOperands
