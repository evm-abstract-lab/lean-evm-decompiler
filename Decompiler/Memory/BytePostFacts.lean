import Decompiler.Memory.ByteLoops

namespace Decompiler.MemoryByteLoops

/-- The number of iterations of a non-wrapping post-test word cursor.
    Natural subtraction deliberately saturates when the initial cursor is
    already beyond the stop point; the loop nevertheless executes once. -/
def postWordCount (start stop : Nat) : Nat := max 1 ((stop-start+31)/32)

theorem postWordCount_positive (start stop : Nat) : 0 < postWordCount start stop := by
  unfold postWordCount
  omega

theorem postWordCount_zero (start : Nat) : postWordCount start start = 1 := by
  simp [postWordCount]

theorem postWordCount_before (start stop : Nat) (h : stop ≤ start) :
    postWordCount start stop = 1 := by
  have delta : stop-start = 0 := Nat.sub_eq_zero_of_le h
  simp [postWordCount,delta]

/-- This is the scalar expression emitted by the shape summary, once its
    client has established that modular subtraction denotes the natural
    distance and that adding 31 does not wrap. -/
theorem postWordCount_scalar (start stop : Nat) :
    postWordCount start stop =
      (stop-start+31)/32 + (if (stop-start+31)/32 = 0 then 1 else 0) := by
  unfold postWordCount
  split <;> omega

theorem postWordCount_exit (start stop : Nat) :
    stop ≤ start+32*postWordCount start stop := by
  unfold postWordCount
  omega

/-- Every earlier *post*-iteration check continues. The positive lower bound
    matters: unlike a pre-test loop, there is no check at iteration zero. -/
theorem postWordCount_continue (start stop k : Nat)
    (positive : 0 < k) (earlier : k < postWordCount start stop) :
    start+32*k < stop := by
  unfold postWordCount at earlier
  omega

/-- A strict bound on the final cursor also bounds every earlier cursor.
    Replacing `< modulus` by `≤ modulus` is incorrect for a post-test loop:
    equality wraps its final comparison operand back to zero. -/
theorem postWordCount_modular_test (start stop modulus k : Nat)
    (positive : 0 < k) (inside : k ≤ postWordCount start stop)
    (noWrap : start+32*postWordCount start stop < modulus) :
    (start+32*k)%modulus < stop ↔ k < postWordCount start stop := by
  have bounded : start+32*k < modulus := by omega
  rw [Nat.mod_eq_of_lt bounded]
  constructor
  · intro continues
    have exits := postWordCount_exit start stop
    omega
  · exact postWordCount_continue start stop k positive

theorem postWordCount_modular_exit (start stop modulus : Nat)
    (noWrap : start+32*postWordCount start stop < modulus) :
    (start+32*postWordCount start stop)%modulus =
      start+32*postWordCount start stop := Nat.mod_eq_of_lt noWrap

/-- The storage cursor advances in lockstep, but modulo the word space.
    There is no corresponding no-wrap requirement on storage keys. -/
theorem postWordCount_key_advance (key count modulus : Nat) :
    ((key+count)%modulus+1)%modulus = (key+(count+1))%modulus := by
  simp only [Nat.mod_add_mod, Nat.add_assoc]

/-- A concrete parametric counterexample explains why the final cursor bound
    in the admission check must be strict. The rounded byte count fits exactly
    to the modulus, yet the actual post-test condition is still true. -/
theorem postWordCount_equal_modulus_counterexample (modulus : Nat) (large : 32 < modulus) :
    postWordCount (modulus-32) (modulus-1) = 1 ∧
      ((modulus-32)+32)%modulus < modulus-1 := by
  have distance : (modulus-1)-(modulus-32) = 31 := by omega
  have final : modulus-32+32 = modulus := by omega
  simp [postWordCount,distance,final]
  omega

end Decompiler.MemoryByteLoops
