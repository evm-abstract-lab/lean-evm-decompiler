import Decompiler.IR.Targets
import Std.Data.HashSet.Lemmas

namespace Decompiler.IR.Targets

open EvmSemantics.EVM

private theorem before (code : ByteArray) (target pc fuel : Nat) (h : target < pc) :
    Decode.validJumpDestFrom code target pc fuel = false := by
  cases fuel with
  | zero => rfl
  | succ n => simp [Decode.validJumpDestFrom, Nat.ne_of_gt h, h]

private theorem scan_mem (code : ByteArray) (dest fuel pc : Nat) (acc : List Nat) :
    dest ∈ scan code pc acc fuel ↔ dest ∈ acc ∨ Decode.validJumpDestFrom code dest pc fuel = true := by
  induction fuel generalizing pc acc with
  | zero => simp [scan, Decode.validJumpDestFrom]
  | succ fuel ih =>
    by_cases bound : pc < code.size
    · rw [scan, dite_eq_left bound, ih, Decode.validJumpDestFrom]
      by_cases here : pc = dest
      · subst dest
        rw [ite_eq_left rfl, dite_eq_left bound, before code pc _ _ (by omega)]
        by_cases label : code[pc] = 0x5b <;> simp [label, or_comm]
      · rw [ite_eq_right here]
        by_cases past : pc > dest
        · rw [ite_eq_left (Or.inl past), before code dest _ _ (by omega)]
          split <;> simp_all [Ne.symm here]
        · rw [ite_eq_right (show ¬(pc > dest ∨ pc ≥ code.size) by omega)]
          split <;> simp_all [Ne.symm here]
    · rw [scan, dite_eq_right bound, Decode.validJumpDestFrom]
      by_cases here : pc = dest
      · subst dest
        simp [bound]
      · simp [here, Nat.le_of_not_lt bound]

theorem mem_compile (code : ByteArray) (dest : Nat) :
    dest ∈ (compile code).pcs ↔ Decode.isValidJumpDest code dest = true := by
  simpa [compile, Decode.isValidJumpDest] using scan_mem code dest (code.size+1) 0 []

theorem accepts_compile (code : ByteArray) (dest : Nat) :
    (compile code).accepts dest = Decode.isValidJumpDest code dest := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts, Std.HashSet.contains_iff_mem, ← mem_compile]
  simp [compile, Std.HashSet.mem_ofList]

end Decompiler.IR.Targets
