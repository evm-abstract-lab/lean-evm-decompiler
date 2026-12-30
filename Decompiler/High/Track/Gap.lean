import Decompiler.Proof.Bytes

/-!
Two concrete buffers can differ on a byte interval. The length equation
records exactly when growing past that interval makes their extents equal
again. The relation allows a later, unrelated write to land anywhere.
-/
namespace Decompiler.High.Track
open EvmSemantics

structure Gap where
  first : Nat
  past : Nat

namespace Gap
variable {g : Gap} {m n : ByteArray}

structure Agrees (g : Gap) (m n : ByteArray) : Prop where
  extent : max m.size g.past = max n.size g.past
  outside : ∀ i, i < g.first ∨ g.past ≤ i → m[i]?.getD 0 = n[i]?.getD 0

theorem refl (g : Gap) (m : ByteArray) : g.Agrees m m :=
  ⟨rfl,fun _ _ => rfl⟩

theorem opened (base data : ByteArray) (atByte : Nat)
    (beginAt : g.first ≤ atByte) (endAt : atByte + data.size ≤ g.past) :
    g.Agrees (MachineState.writeBytes base data atByte) base := by
  constructor
  · rw [MachineState.writeBytes_size]
    split <;> omega
  intro i outside
  rw [MachineState.writeBytes_getElem?_getD, ite_eq_right (by omega)]

theorem Agrees.write (h : g.Agrees m n) (data : ByteArray) (p : Nat) :
    g.Agrees (MachineState.writeBytes m data p) (MachineState.writeBytes n data p) := by
  have size := h.extent
  constructor
  · rw [MachineState.writeBytes_size,MachineState.writeBytes_size]
    split <;> omega
  intro i outside
  rw [MachineState.writeBytes_getElem?_getD,MachineState.writeBytes_getElem?_getD,h.outside _ outside]

theorem Agrees.covered (h : g.Agrees m n) (data : ByteArray) (p : Nat)
    (nonempty : 0 < data.size) (lo : p ≤ g.first) (hi : g.past ≤ p + data.size) :
    MachineState.writeBytes m data p = MachineState.writeBytes n data p := by
  have size := h.extent
  apply Proof.Memory.bytes_ext
  · rw [MachineState.writeBytes_size,MachineState.writeBytes_size,
      ite_eq_right (Nat.ne_of_gt nonempty),ite_eq_right (Nat.ne_of_gt nonempty)]
    omega
  intro i _
  rw [MachineState.writeBytes_getElem?_getD,MachineState.writeBytes_getElem?_getD]
  split
  · rfl
  exact h.outside i (by omega)

def Away (g : Gap) (p len : Nat) := len = 0 ∨ p + len ≤ g.first ∨ g.past ≤ p

instance {g p len} : Decidable (Away g p len) := by unfold Away; infer_instance

theorem Agrees.read (h : g.Agrees m n) {p len : Nat} (ok : g.Away p len) :
    MachineState.readPadded m p len = MachineState.readPadded n p len := by
  apply Proof.Memory.bytes_ext (by simp)
  intro i bounds
  rw [Proof.Memory.read_size] at bounds
  rw [Proof.Memory.read_byte _ _ _ _ bounds,Proof.Memory.read_byte _ _ _ _ bounds]
  unfold Away at ok
  exact h.outside _ (by omega)

end Gap
end Decompiler.High.Track
