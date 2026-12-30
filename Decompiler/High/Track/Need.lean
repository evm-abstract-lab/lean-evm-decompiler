import Decompiler.High.Track.Gap

/-!
A backward memory demand is either exact, all bytes except an overwritten
interval, or just a padded view. In the latter case no length is observed.
A pair of separate views can be widened to their hull. Widening costs
precision, never a read. No interval arithmetic materializes the memory.
-/
namespace Decompiler.High.Track.Erase
open EvmSemantics

inductive Need where
  | full
  | except (g : Gap)
  | view (g : Gap)

namespace Need
def free := view ⟨0,0⟩

def holds : Need → ByteArray → ByteArray → Prop
  | .full => Eq
  | .except g => g.Agrees
  | .view g => fun m n => ∀ i, g.first ≤ i → i < g.past → m[i]?.getD 0 = n[i]?.getD 0

variable {a b : Need} {m n : ByteArray} {g : Gap}

theorem refl (a : Need) (m : ByteArray) : a.holds m m := by
  cases a with
  | full => rfl
  | except g => exact g.refl _
  | view _ => exact fun _ _ _ => rfl

theorem unused (m n : ByteArray) : free.holds m n :=
  fun i _ hi => (Nat.not_lt_zero i hi).elim

theorem read {p len : Nat} (h : (view ⟨p,p+len⟩).holds m n) :
    MachineState.readPadded m p len = MachineState.readPadded n p len := by
  apply Proof.Memory.bytes_ext (by simp)
  intro i ok
  rw [Proof.Memory.read_size] at ok
  rw [Proof.Memory.read_byte _ _ _ _ ok,Proof.Memory.read_byte _ _ _ _ ok]
  exact h _ (by change p ≤ p + i; omega) (by change p + i < p + len; omega)

private def plus (d : Need) (g : Gap) : Need :=
  if g.past ≤ g.first then d
  else match d with
    | .full => .full
    | .except h =>
      if g.past ≤ h.first ∨ h.past ≤ g.first then .except h
      else if h.first < g.first then .except ⟨h.first,g.first⟩
      else if g.past < h.past then .except ⟨g.past,h.past⟩
      else .full
    | .view h =>
      if h.past ≤ h.first then .view g
      else .view ⟨min h.first g.first,max h.past g.past⟩

private theorem addView (d : Need) (h : (plus d g).holds m n) : d.holds m n ∧ (view g).holds m n := by
  unfold plus at h
  split at h
  · exact ⟨h,fun i l r => by omega⟩
  cases d with
  | full =>
    change m = n at h
    subst n
    exact ⟨rfl,refl _ _⟩
  | except k =>
    simp only at h
    split at h
    · exact ⟨h,fun i l r => Gap.Agrees.outside h i (by omega)⟩
    split at h
    · change Gap.Agrees _ _ _ at h
      have size := h.extent
      have outside := h.outside
      dsimp only at size outside
      exact ⟨⟨by omega,fun i gap => outside i (by omega)⟩,fun i l r => outside i (by omega)⟩
    split at h
    · change Gap.Agrees _ _ _ at h
      have outside := h.outside
      dsimp only at outside
      exact ⟨⟨h.extent,fun i gap => outside i (by omega)⟩,fun i l r => outside i (by omega)⟩
    change m = n at h
    subst n
    exact ⟨refl _ _,refl _ _⟩
  | view k =>
    simp only at h
    split at h
    · exact ⟨fun i l r => by omega,h⟩
    change ∀ i, min k.first g.first ≤ i → i < max k.past g.past → _ at h
    exact ⟨fun i l r => h i (by omega) (by omega),fun i l r => h i (by omega) (by omega)⟩

def union : Need → Need → Need
  | .view g, d | d, .view g => plus d g
  | .except g, .except h => .except ⟨max g.first h.first,min g.past h.past⟩
  | _,_ => .full

theorem both (h : (a.union b).holds m n) : a.holds m n ∧ b.holds m n := by
  cases a <;> cases b <;>
    first | exact (addView _ h).symm | exact addView _ h |
      (change m = n at h; subst n; exact ⟨refl _ _,refl _ _⟩) | skip
  rename_i l r
  change Gap.Agrees ⟨max l.first r.first,min l.past r.past⟩ m n at h
  have size := h.extent
  have outside := h.outside
  dsimp only at size outside
  exact ⟨⟨by omega,fun i o => outside i (by omega)⟩,⟨by omega,fun i o => outside i (by omega)⟩⟩

theorem write (h : a.holds m n) (data : ByteArray) (p : Nat) :
    a.holds (MachineState.writeBytes m data p) (MachineState.writeBytes n data p) := by
  cases a with
  | full => change m = n at h; rw [h]; exact refl _ _
  | except _ => exact Gap.Agrees.write h data p
  | view _ =>
    intro i lo hi
    rw [MachineState.writeBytes_getElem?_getD,MachineState.writeBytes_getElem?_getD,h i lo hi]

/-- Check whether the suffix is insensitive to this write.
    An empty view also permits dropping a dynamic address. -/
def misses (a : Need) (p len : Nat) : Bool :=
  match a with
  | .full => false
  | .except h => h.first ≤ p && p + len ≤ h.past
  | .view h => h.past ≤ h.first || p + len ≤ h.first || h.past ≤ p

theorem skip (h : a.holds m n) (data : ByteArray) (p : Nat)
    (away : a.misses p data.size = true) : a.holds (MachineState.writeBytes m data p) n := by
  cases a with
  | full => contradiction
  | except g =>
    simp [misses] at away
    have openGap := Gap.opened m data p (g := g) away.1 away.2
    exact ⟨openGap.extent.trans (Gap.Agrees.extent h),
      fun i outside => (openGap.outside i outside).trans (Gap.Agrees.outside h i outside)⟩
  | view g =>
    simp [misses] at away
    intro i lo hi
    rw [MachineState.writeBytes_getElem?_getD,ite_eq_right (by omega)]
    exact h i lo hi

/-- Clip the overwritten prefix or suffix of a view. An interior
    overwrite may leave two live ranges, so retain the enclosing view.
    Adjacent or overlapping writes form one contiguous overwritten gap. -/
def before (a : Need) (p len : Nat) : Need :=
  match a with
  | .view g => .view ⟨if p ≤ g.first then max g.first (p+len) else g.first,
      if g.past ≤ p+len then min g.past p else g.past⟩
  | .except g =>
    if p ≤ g.past ∧ g.first ≤ p+len then .except ⟨min g.first p,max g.past (p+len)⟩
    else .except ⟨p,p+len⟩
  | .full => .except ⟨p,p+len⟩

theorem supply (data : ByteArray) (p : Nat) (nonempty : 0 < data.size)
    (h : (a.before p data.size).holds m n) :
    a.holds (MachineState.writeBytes m data p) (MachineState.writeBytes n data p) := by
  have whole (ok : Gap.Agrees ⟨p,p+data.size⟩ m n) :
      MachineState.writeBytes m data p = MachineState.writeBytes n data p :=
    ok.covered data p nonempty (Nat.le_refl _) (Nat.le_refl _)
  cases a with
  | full => exact whole h
  | except g =>
    simp only [before] at h
    split at h
    · change Gap.Agrees _ _ _ at h
      have size := h.extent
      have outside := h.outside
      dsimp only at size outside
      constructor
      · rw [MachineState.writeBytes_size,MachineState.writeBytes_size,
          ite_eq_right (Nat.ne_of_gt nonempty),ite_eq_right (Nat.ne_of_gt nonempty)]
        omega
      intro i out
      rw [MachineState.writeBytes_getElem?_getD,MachineState.writeBytes_getElem?_getD]
      split
      · rfl
      exact outside i (by omega)
    rw [whole h]
    exact refl _ _
  | view g =>
    simp only [before,holds] at h
    intro i lo hi
    rw [MachineState.writeBytes_getElem?_getD,MachineState.writeBytes_getElem?_getD]
    split
    · rfl
    apply h i <;> split <;> omega

end Need
end Decompiler.High.Track.Erase
