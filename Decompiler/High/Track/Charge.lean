import Batteries.Tactic.OpenPrivate
import Decompiler.High.Track.Run

namespace Decompiler.High.Track
open EvmLang.High EvmSemantics EVM Flow
open private EvmLang.High.contextual from EvmLang.Resources

private theorem payFrame {src : ByteArray} {s : State} (r : Ready src s) (cost words : Nat) :
    (∀ m : ByteArray, pay {s with memory := m} cost words = {pay s cost words with memory := m}) ∧
    ((pay s cost words).isDone = false →
      Ready src (pay s cost words) ∧ (pay s cost words).memory = s.memory ∧
      (pay s cost words).executionEnv = s.executionEnv) := by
  by_cases ok : cost ≤ s.gasAvailable
  · simp [pay,ok]
    exact fun _ => ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
  · simp [pay,ok,State.isDone,State.isHalted,State.isRunning,r.top]

/-- Replacing the buffer preserves the exact charge, including exceptional exits.
    Both charges use the same initial high-water mark, return data and account warmth. -/
theorem priceFrameWithEnv {src : ByteArray} {s t : State} {x : Locals} {fee : Fee}
    (r : Ready src s) (hit : charge x s fee = some t) :
    (∀ m : ByteArray, charge x {s with memory := m} fee = some {t with memory := m}) ∧
    (t.isDone = false → Ready src t ∧ t.memory = s.memory ∧ t.executionEnv = s.executionEnv) := by
  cases q : fee.quote x s.activeWords.toNat with
  | some bill =>
    obtain ⟨cost,words⟩ := bill
    simp [charge,q] at hit ⊢
    subst t
    exact payFrame r cost words
  | none =>
    simp only [charge,q] at hit ⊢
    cases fee <;> try contradiction
    case returnRange base dst source n rate =>
      cases off : source.resolve x <;> simp [EvmLang.High.contextual,off] at hit ⊢
      cases size : n.resolve x <;> simp [size] at hit ⊢
      cases quoted : (Fee.memory base dst n rate).quote x s.activeWords.toNat <;>
        simp [quoted] at hit ⊢
      -- The bounds exception requires enough gas for the base cost.
      split at hit <;> rename_i bounds <;> simp at hit <;> subst t
      · constructor
        · intro m
          rw [ite_eq_left bounds]
        · simp [State.isDone,State.isHalted,State.isRunning,r.top]
      · simp [bounds]
        exact payFrame r _ _
    case accountRange base owner dst n rate =>
      cases addr : owner.resolve x <;> simp [EvmLang.High.contextual,addr] at hit ⊢
      cases quoted : (Fee.memory base dst n rate).quote x s.activeWords.toNat <;>
        simp [quoted] at hit ⊢
      subst t
      have cold (m : ByteArray) (a : AccountAddress) :
          Gas.accountColdSurcharge {s with memory := m} a = Gas.accountColdSurcharge s a := rfl
      simp only [cold]
      exact payFrame r _ _

theorem priceFrame {src : ByteArray} {s t : State} {x : Locals} {fee : Fee}
    (r : Ready src s) (hit : charge x s fee = some t) :
    (∀ m : ByteArray, charge x {s with memory := m} fee = some {t with memory := m}) ∧
    (t.isDone = false → Ready src t ∧ t.memory = s.memory) := by
  obtain ⟨kept,step⟩ := priceFrameWithEnv r hit
  exact ⟨kept,fun live => ⟨(step live).1,(step live).2.1⟩⟩

end Decompiler.High.Track
