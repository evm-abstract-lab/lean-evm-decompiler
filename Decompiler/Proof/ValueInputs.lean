import Decompiler.IR.ValueExecution

namespace Decompiler.Proof.ValueInputs
open EvmSemantics EVM IR Flow

theorem local_uses (op : LocalOp) (caller : AccountAddress) (args : List BoundWord) (cmd : MemoryCommand) :
    (localEvent op caller args cmd).uses args := by
  unfold localEvent
  split <;> simp [Event.uses]

theorem buffer_uses (op : BufferOp) (args : List BoundWord) (cmd : MemoryCommand) :
    (bufferEvent op args cmd).uses args := by
  unfold bufferEvent
  split <;> simp [Event.uses]

private theorem of_take {α} {xs : List α} {n i : Nat} {x : α} (h : (xs.take n)[i]? = some x) :
    xs[i]? = some x := by
  by_cases within : i < n
  · simpa [List.getElem?_take,within] using h
  · simp [List.getElem?_take,within] at h

theorem uses_stack {xs : List BoundWord} {n : Nat} {e : Event} (h : e.uses (xs.take n)) : e.uses xs := by
  cases e <;> first | trivial | exact of_take h | exact ⟨of_take h.1,of_take h.2⟩

end Decompiler.Proof.ValueInputs
