import Decompiler.High.Track.LogWindowCharge
import Decompiler.High.Track.Log
import Decompiler.Proof.Segments

/-!
Compare the actual borrowed and by-value LOG operations. The private
value window starts at zero, but chargeMem has zero delta on both sides.
All remaining deductions and failures are made by the pinned evaluator.
-/
namespace Decompiler.High.Track.Erase.LogWindow
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open EvmLang.Pure (Kind ScalarKind)
open private EvmLang.High.invoke EvmLang.High.operation EvmLang.High.nativeInputs
  EvmLang.High.stage EvmLang.High.unstage from EvmLang.Native

private theorem noExpansion (s : State) (p n : Nat)
    (funded : Covered s.activeWords.toNat p n) : chargeMem s p n = .ok s := by
  unfold Covered at funded
  have ok : s.canExpandMemory p n := by
    simp [State.canExpandMemory,MachineState.memExpansionDelta,funded]
  have cast : UInt256.ofNat s.activeWords.toNat = s.activeWords := by
    unfold UInt256.ofNat UInt256.toNat
    simp
  rw [chargeMem,dite_eq_left ok]
  simp [State.consumeMemExp,State.consumeGas,funded,cast]

def temporary (data : ByteArray) := UInt256.ofNat (MachineState.activeWordsAfter 0 0 data.size)

private theorem scratchPaid (data : ByteArray) (n : UInt256) (size : data.size = n.toNat) :
    Covered (temporary data).toNat 0 n.toNat := by
  have small : MachineState.activeWordsAfter 0 0 data.size < UInt256.size := by
    have bound : n.toNat < UInt256.size := n.val.isLt
    rw [size]
    unfold MachineState.activeWordsAfter
    split
    · exact Nat.lt_of_lt_of_le (by decide : 0 < UInt256.size) (Nat.le_refl _)
    · rename_i positive
      apply Nat.lt_of_le_of_lt _ bound
      apply Nat.max_le.mpr
      exact ⟨Nat.zero_le _,by omega⟩
  have exactSize : (temporary data).toNat = MachineState.activeWordsAfter 0 0 data.size :=
    Nat.mod_eq_of_lt small
  rw [exactSize,size]
  exact coveredAfter ..

private theorem readWhole (data : ByteArray) (n : UInt256) (size : data.size = n.toNat) :
    MachineState.readPadded data 0 n.toNat = data := by
  rw [← size]
  apply Proof.Memory.bytes_ext (by simp)
  intro i h
  rw [Proof.Memory.read_size] at h
  rw [Proof.Memory.read_byte _ _ _ _ h,Nat.zero_add]

def borrowed (s : State) (p n : UInt256) (topics : List UInt256) :=
  {s with stack := p::n::topics}

def staged (s : State) (data : ByteArray) (n : UInt256) (topics : List UInt256) :=
  {s with memory := data, activeWords := temporary data, stack := 0::n::topics}

set_option maxRecDepth 2048 in
theorem operationFrame (op : Operation.LogOp) (s : State) (data : ByteArray)
    (p n : UInt256) (topics : List UInt256) (top : s.callStack = [])
    (funded : Covered s.activeWords.toNat p.toNat n.toNat) (size : data.size = n.toNat)
    (window : MachineState.readPadded s.memory p.toNat n.toNat = data) :
    let t := applyOperation (.Log op) (borrowed s p n topics)
    let u := applyOperation (.Log op) (staged s data n topics)
    t.callStack = [] ∧ t.activeWords = s.activeWords ∧ t.executionEnv = s.executionEnv ∧
      u = {t with stack := u.stack, memory := data, activeWords := temporary data} := by
  simp only [applyOperation,State.fork,stepF.log,borrowed,staged]
  by_cases enough : Gas.baseCost s.executionEnv.fork (.Log op) ≤ s.gasAvailable
  · erw [dite_eq_left enough, dite_eq_left enough]
    by_cases denied : ¬ s.executionEnv.permitStateMutation = true
    · erw [ite_eq_left denied, ite_eq_left denied]
      exact ⟨top,rfl,rfl,rfl⟩
    erw [ite_eq_right denied, ite_eq_right denied]
    let base := Gas.baseCost s.fork (.Log op)
    let a := (borrowed s p n topics).consumeGas base enough
    let b := (staged s data n topics).consumeGas base enough
    erw [noExpansion a _ _ funded,noExpansion b 0 _ (scratchPaid data n size)]
    dsimp only
    by_cases paid : Gas.logDataCost n ≤ a.gasAvailable
    · erw [dite_eq_left paid,dite_eq_left paid]
      simp only [window,show UInt256.toNat 0 = 0 from rfl,readWhole data n size]
      rcases stepF.popN topics op.topics.val with _|⟨ts,rest⟩ <;> exact ⟨top,rfl,rfl,rfl⟩
    · erw [dite_eq_right paid,dite_eq_right paid]
      exact ⟨top,rfl,rfl,rfl⟩
  · erw [dite_eq_right enough, dite_eq_right enough]
    exact ⟨top,rfl,rfl,rfl⟩

private abbrev Inputs := Array UInt256 × Option ByteArray

private theorem putTopics {k : Nat} {vs : List Scalar}
    (ok : (List.replicate k Kind.number == vs.map ScalarKind) = true)
    (a : Array UInt256) (data : ByteArray) (f : Scalar → Inputs → Option (ForInStep Inputs))
    (push : ∀ (v : Scalar) w (b : Array UInt256), v.numeric = some w →
      f v (b,some data) = some (.yield (b.push w,some data))) :
    forIn vs (a,some data) f =
      some ((a.toList ++ vs.filterMap Scalar.numeric).toArray,some data) := by
  induction k generalizing vs a with
  | zero =>
    cases vs with
    | nil => simp
    | cons => contradiction
  | succ k ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp [List.replicate_succ] at ok
      have word : ∃ w, v.numeric = some w := by
        have h := ok.1
        cases v <;> first | contradiction | exact ⟨_,rfl⟩
      obtain ⟨w,h⟩ := word
      rw [List.forIn_cons,push _ _ _ h]
      simpa [List.filterMap_cons,h] using ih ok.2 (a.push w)

theorem stageBytes (op : Operation.LogOp) (data : ByteArray) (n : UInt256) {vs : List Scalar}
    (size : data.size = n.toNat) (ok : (List.replicate op.topics.val Kind.number == vs.map ScalarKind) = true)
    (s : State) :
    EvmLang.High.stage s (.bytes data.data.toList :: vs) (.Log op) =
      some (staged s data n (vs.filterMap Scalar.numeric),true) := by
  have small : data.size < UInt256.size := by rw [size]; exact n.val.isLt
  have length : UInt256.ofNat data.size = n := by
    rw [size]
    unfold UInt256.ofNat UInt256.toNat
    simp
  unfold EvmLang.High.stage
  simp only [List.forIn_cons,bind,Option.bind,pure]
  simp [guard,small,length]
  rw [putTopics ok]
  · simp [staged,temporary]
  · intro v w b h
    cases v <;> cases h <;> rfl

end Decompiler.High.Track.Erase.LogWindow
