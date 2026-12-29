import Decompiler.Proof.Bytes

namespace Decompiler.Proof.Memory
open EvmSemantics Decompiler.IR

@[simp] theorem fragment_size (f : Fragment) : f.bytes.size = f.size := by
  cases f <;> simp [Fragment.bytes,Fragment.size] <;> rfl

@[simp] theorem read_empty (b : ByteArray) (p : Nat) : MachineState.readPadded b p 0 = .empty := by
  apply bytes_ext (by simp)
  simp

theorem part_eq (f : Fragment) (p n : Nat) (within : p+n ≤ f.size) :
    f.part p n = MachineState.readPadded f.bytes p n := by
  cases f with
  | word | byte | buffer => rfl
  | view src off len =>
    change MachineState.readPadded src (off+p) n = MachineState.readPadded (MachineState.readPadded src off len) p n
    change p+n ≤ len at within
    apply bytes_ext (by simp)
    intro i h
    rw [read_size] at h
    rw [read_byte _ _ _ _ h,read_byte _ _ _ _ h,read_byte _ _ _ _ (by omega),Nat.add_assoc]

theorem outside_slice (b d : ByteArray) (dst p n : Nat)
    (disjoint : p+n ≤ dst ∨ dst+d.size ≤ p ∨ d.size = 0 ∨ n = 0) :
    MachineState.readPadded (MachineState.writeBytes b d dst) p n = MachineState.readPadded b p n := by
  apply bytes_ext (by simp)
  intro i h
  rw [read_size] at h
  rw [read_byte _ _ _ _ h,read_byte _ _ _ _ h,MachineState.writeBytes_getElem?_getD,ite_eq_right (by omega)]

theorem inside_slice (b d : ByteArray) (dst p n : Nat) (start : dst ≤ p) (stop : p+n ≤ dst+d.size) :
    MachineState.readPadded (MachineState.writeBytes b d dst) p n = MachineState.readPadded d (p-dst) n := by
  apply bytes_ext (by simp)
  intro i h
  rw [read_size] at h
  rw [read_byte _ _ _ _ h,read_byte _ _ _ _ h,MachineState.writeBytes_getElem?_getD,ite_eq_left (by omega)]
  congr 2
  omega

private theorem segments_eq (base : ByteArray) (ws : List MemoryWrite) (p n : Nat) :
    IR.Memory.segments base p n ws = MachineState.readPadded (IR.Memory.replay base ws) p n := by
  induction ws generalizing p n with
  | nil => rfl
  | cons w ws ih =>
    unfold IR.Memory.segments
    simp only [IR.Memory.replay]
    split
    · subst n; simp
    · let lo := max p w.offset
      let hi := min (p+n) (w.offset+w.fragment.size)
      split
      · rename_i overlap
        change lo < hi at overlap
        have loP : p ≤ lo := Nat.le_max_left ..
        have loW : w.offset ≤ lo := Nat.le_max_right ..
        have hiP : hi ≤ p+n := Nat.min_le_left ..
        have hiW : hi ≤ w.offset+w.fragment.size := Nat.min_le_right ..
        have first : p + (lo-p) = lo := by omega
        have mid : lo + (hi-lo) = hi := by omega
        have front (b : ByteArray) : MachineState.readPadded (MachineState.writeBytes b w.fragment.bytes w.offset) p (lo-p) =
            MachineState.readPadded b p (lo-p) := by
          apply outside_slice
          dsimp [lo]; simp only [Nat.max_def]; split <;> omega
        have back (b : ByteArray) : MachineState.readPadded (MachineState.writeBytes b w.fragment.bytes w.offset) hi (p+n-hi) =
            MachineState.readPadded b hi (p+n-hi) := by
          apply outside_slice
          rw [fragment_size]
          dsimp [hi]; simp only [Nat.min_def]; split <;> omega
        let b := IR.Memory.replay base ws
        have parts := split_slice (MachineState.writeBytes b w.fragment.bytes w.offset) p (lo-p) ((hi-lo)+(p+n-hi))
        rw [show (lo-p)+((hi-lo)+(p+n-hi)) = n by omega, first,split_slice _ lo (hi-lo),mid,
          front,back,inside_slice _ _ _ _ _ loW (by rw [fragment_size]; omega),← ByteArray.append_assoc] at parts
        rw [parts, ih, ih, part_eq _ _ _ (by omega : lo-w.offset+(hi-lo) ≤ w.fragment.size)]
      · rename_i empty
        rw [ih]
        symm
        apply outside_slice
        rw [fragment_size]
        simp only [Nat.max_def, Nat.min_def] at empty
        grind

theorem range_eq (m : IR.Memory) (p n : Nat) : m.range p n = MachineState.readPadded m.bytes p n :=
  segments_eq ..

theorem input_word (base : ByteArray) (ws : List MemoryWrite) (p : Nat) (v : UInt256)
    (found : IR.Memory.inputWord p ws = some v) : v = MachineState.readWord (IR.Memory.replay base ws) p := by
  induction ws with
  | nil => contradiction
  | cons w tail ih =>
    unfold IR.Memory.inputWord at found
    rw [IR.Memory.replay,MachineState.readWord]
    split at found
    · rw [outside_slice _ _ _ _ _ (by rw [fragment_size]; omega)]
      exact ih found
    · split at found
      · obtain ⟨left,right⟩ := ‹_ ∧ _›
        rw [inside_slice _ _ _ _ _ left (by simpa using right)]
        rw [← part_eq _ _ _ (by omega : p-w.offset+32 ≤ w.fragment.size)]
        cases h : w.fragment <;> simp [h] at found
        all_goals subst v; rfl
      · contradiction

private theorem lane_eq (base : ByteArray) (ws : List MemoryWrite) (p : Nat) :
    IR.Memory.lane base p ws = (IR.Memory.replay base ws)[p]?.getD 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [IR.Memory.lane,IR.Memory.replay,MachineState.writeBytes_getElem?_getD,fragment_size]
    split
    · rename_i inside
      have bound : p-w.offset < w.fragment.size := by omega
      cases h : w.fragment with
      | word val => simp [h,Fragment.size] at bound; exact (be32_byte _ _ bound).symm
      | byte val =>
        simp [h,Fragment.size] at bound
        rw [show p-w.offset=0 by omega]; rfl
      | buffer => rfl
      | view src off n =>
        simp [h,Fragment.size] at bound
        exact (read_byte src off n _ bound).symm
    · exact ih

theorem lane_word (m : IR.Memory) (p : Nat) : m.laneWord p = MachineState.readWord m.bytes p := by
  let xs := MachineState.readPadded m.bytes p 32
  have allBytes : (List.range 32).map (fun i => IR.Memory.lane m.base (p+i) m.writes) = xs.toList := by
    rw [list_eq]
    apply List.ext_getElem (by simp [xs])
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range,lane_eq]
    have valid : i < xs.size := by simpa using hj
    have same := read_byte m.bytes p 32 i (by simpa using hi)
    change xs[i]?.getD 0 = _ at same
    rw [getElem?_pos _ i valid,Option.getD_some] at same
    exact same.symm
  unfold IR.Memory.laneWord MachineState.readWord Data.Bytes.bytesToBigEndianNat
  change _ = UInt256.ofNat (xs.toList.foldl _ 0)
  rw [← allBytes,List.foldl_map]

private theorem filtered_outside (base : ByteArray) (ws : List MemoryWrite) (p n i : Nat)
    (outside : i < p ∨ p+n ≤ i) :
    (IR.Memory.replay base (ws.filter fun w => !IR.Memory.covered p n w))[i]?.getD 0 =
      (IR.Memory.replay base ws)[i]?.getD 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases dead : IR.Memory.covered p n w = true
    · simp only [List.filter_cons,dead,Bool.not_true,Bool.false_eq_true,↓reduceIte,IR.Memory.replay,
        MachineState.writeBytes_getElem?_getD,fragment_size]
      simp [IR.Memory.covered] at dead
      rw [ite_eq_right (by omega)]
      exact ih
    · simp only [List.filter_cons, Bool.not_eq_true', dead, ↓reduceIte,
        IR.Memory.replay,MachineState.writeBytes_getElem?_getD,ih]

private theorem filtered_size (base : ByteArray) (ws : List MemoryWrite) (p n : Nat) :
    max (IR.Memory.replay base (ws.filter fun w => !IR.Memory.covered p n w)).size (p+n) =
      max (IR.Memory.replay base ws).size (p+n) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases dead : IR.Memory.covered p n w = true
    · simp [dead,IR.Memory.replay,MachineState.writeBytes_size,fragment_size]
      simp [IR.Memory.covered] at dead
      split <;> omega
    · have live : IR.Memory.covered p n w = false := Bool.eq_false_iff.mpr dead
      simp [live,IR.Memory.replay,MachineState.writeBytes_size,fragment_size]
      split <;> omega

theorem define_eq (m : IR.Memory) (p : Nat) (f : Fragment) (site : Nat) :
    (m.define p f site).bytes = MachineState.writeBytes m.bytes f.bytes p := by
  unfold IR.Memory.define
  split
  · rename_i zero
    simp [MachineState.writeBytes,fragment_size,beq_iff_eq.mp zero]
  · rename_i ne
    dsimp only
    split
    · apply bytes_ext
      · simp only [IR.Memory.bytes,IR.Memory.replay,MachineState.writeBytes_size,fragment_size]
        rw [ite_eq_right (by simpa using ne),ite_eq_right (by simpa using ne)]
        exact filtered_size ..
      · intro i _
        simp only [IR.Memory.bytes,IR.Memory.replay,MachineState.writeBytes_getElem?_getD,fragment_size]
        split
        · rfl
        · apply filtered_outside; omega
    · rfl

theorem store_eq (m : IR.Memory) (p : Nat) (v : UInt256) (site : Nat) :
    (m.store p v site).bytes = MachineState.writeBytes m.bytes (be32 v) p := define_eq ..

end Decompiler.Proof.Memory
