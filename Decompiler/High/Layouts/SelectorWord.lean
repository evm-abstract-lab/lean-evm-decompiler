import Decompiler.Proof.Bytes

/-!
Some dispatchers store the first calldata word starting at byte 28.
A word read at zero then sees 28 zeros and the four most significant
input bytes. Later stores at 32 and above can overwrite the rest of
the input word. They cannot change the selector.
-/
namespace Decompiler.High.Layouts.SelectorWord
open EvmSemantics Decompiler.Proof.Memory

inductive Header where
  | initial
  | inMemory
  | localsOnly
  deriving BEq, DecidableEq

/-- Track the initial zeros, then the input bytes. After an untracked
    write no load can supply fresh selector evidence. -/
def Holds (header : Header) (x : UInt256) (mem : ByteArray) : Prop :=
  header ≠ .localsOnly → ∀ i : Nat, i < 32 →
    if i < 28 then mem[i]?.getD 0 = 0
    else header = .inMemory → mem[i]?.getD 0 = (IR.be32 x)[i-28]?.getD 0

theorem initial (x : UInt256) : Holds .initial x ByteArray.empty := by
  intro _ i _
  simp

def forget : Header → Option Header
  | .initial => none
  | _ => some .localsOnly

theorem forget_holds {h next : Header} (x : UInt256) (mem : ByteArray)
    (ok : forget h = some next) : Holds next x mem := by
  cases h <;> simp [forget] at ok <;> subst next <;> simp [Holds]

/-- Stores above the word preserve it. A store at 28 establishes a
    selector only when its source is the first calldata word. -/
def store (header : Header) (p : Nat) (first : Bool) : Option Header :=
  if header = .localsOnly then some .localsOnly
  else if 32 ≤ p then some header
  else if p = 28 && first then some .inMemory
  else forget header

theorem store_holds {h next : Header} {x v : UInt256} {mem : ByteArray} {p : Nat} {first : Bool}
    (before : Holds h x mem) (source : first = true → v = x)
    (ok : store h p first = some next) :
    Holds next x (MachineState.writeBytes mem (IR.be32 v) p) := by
  unfold store at ok
  split at ok
  · cases ok
    simp [Holds]
  rename_i active
  split at ok
  · cases ok
    intro _ i hi
    rw [MachineState.writeBytes_getElem?_getD, be32_size]
    simp only [ite_eq_right (show ¬(p ≤ i ∧ i < p+32) by omega)]
    exact before active i hi
  split at ok
  · rename_i data
    simp only [Bool.and_eq_true, decide_eq_true_eq] at data
    intro _ i hi
    rw [MachineState.writeBytes_getElem?_getD, be32_size, data.1, source data.2]
    by_cases small : i < 28
    · rw [ite_eq_left small, ite_eq_right (by omega)]
      simpa only [ite_eq_left small] using before active i hi
    · rw [ite_eq_right small, ite_eq_left (by omega)]
      exact fun _ => rfl
  exact forget_holds x _ ok

private theorem shifted (x : UInt256) :
    (x.shiftRight 224).toNat = x.toNat / 256^28 := by
  rw [UInt256.shiftRight, ite_eq_right (by decide)]
  change (x.val >>> (224 : UInt256).val).val = _
  rw [Fin.shiftRight_val, Nat.shiftRight_eq_div_pow]
  rfl

theorem read {x : UInt256} {mem : ByteArray} (h : Holds .inMemory x mem) :
    MachineState.readWord mem 0 = x.shiftRight 224 := by
  suffices eq : MachineState.readPadded mem 0 32 = IR.be32 (x.shiftRight 224) by
    rw [MachineState.readWord, eq, decode_be32]
  apply bytes_ext (by simp)
  intro i hi
  rw [read_size] at hi
  rw [read_byte _ _ _ _ hi, Nat.zero_add, be32_byte _ _ hi, shifted, Nat.div_div_eq_div_mul,
    ← Nat.pow_add]
  specialize h (by decide) i hi
  by_cases early : i < 28
  · rw [ite_eq_left early] at h
    have small : x.toNat < 256 ^ (28 + (31-i)) := by
      have lt : x.toNat < 256^32 := x.val.isLt
      exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [h, Nat.div_eq_of_lt small]
    rfl
  · rw [ite_eq_right early] at h
    rw [h rfl, be32_byte _ _ (by omega), show 31 - (i - 28) = 28 + (31 - i) by omega]

end Decompiler.High.Layouts.SelectorWord
