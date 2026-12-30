import Decompiler.Proof.Segments

namespace Decompiler.Proof.Memory
open EvmSemantics Decompiler.IR

private theorem find_byte (base : ByteArray) (ws : List MemoryWrite) (p : Nat) (v : UInt256) (sites : List Nat)
    (found : IR.Memory.findWord p sites ws = some v) (i : Nat) (hi : i < 32) :
    (IR.Memory.replay base ws)[p+i]?.getD 0 = (be32 v)[i]?.getD 0 := by
  induction ws with
  | nil => simp [IR.Memory.findWord] at found
  | cons w rest ih =>
    simp only [IR.Memory.replay,MachineState.writeBytes_getElem?_getD,fragment_size]
    unfold IR.Memory.findWord at found
    split at found
    · rw [ite_eq_right (by omega)]; exact ih found
    · split at found
      · rename_i eq; subst p
        cases h : w.fragment <;> simp [h] at found
        obtain ⟨rfl,_⟩ := found
        simp [Fragment.size,Fragment.bytes,hi]
      · contradiction

theorem find_slice {m : IR.Memory} {p v sites} (h : IR.Memory.findWord p sites m.writes = some v) :
    MachineState.readPadded m.bytes p 32 = be32 v := by
  apply bytes_ext (by simp)
  intro i hi
  rw [read_size] at hi
  rw [read_byte _ _ _ _ hi]
  exact find_byte _ _ _ _ _ h _ hi

theorem load_eq (m : IR.Memory) (p : Nat) (sites : List Nat) : m.load p sites = MachineState.readWord m.bytes p := by
  unfold IR.Memory.load
  split
  · rename_i v h
    rw [MachineState.readWord,find_slice h,decode_be32]
  · rw [range_eq]; rfl

private theorem piece_eq (base : ByteArray) (ws : List MemoryWrite) (p : Nat) (part : BytePiece) (data : ByteArray)
    (h : IR.Memory.piece p part ws = some data) : data = MachineState.readPadded (IR.Memory.replay base ws) p part.size := by
  induction ws with
  | nil => contradiction
  | cons w rest ih =>
    unfold IR.Memory.piece at h
    simp only [IR.Memory.replay]
    split at h
    · rw [outside_slice _ _ _ _ _ (by rw [fragment_size]; omega)]
      exact ih h
    · split at h
      · obtain ⟨_,start,length⟩ := ‹_ ∧ _ ∧ _›
        obtain rfl := Option.some.inj h
        rw [part_eq _ _ _ length,inside_slice _ _ _ _ _ (by omega) (by rw [fragment_size]; omega),
          show p-w.offset = part.offset by omega]
      · contradiction

theorem assembled {m : IR.Memory} {p n data} {pieces : List BytePiece}
    (h : m.assembleParts p n pieces = some data) : data = MachineState.readPadded m.bytes p n := by
  induction pieces generalizing p n data with
  | nil =>
    unfold IR.Memory.assembleParts at h
    split at h
    · subst n; obtain rfl := Option.some.inj h; simp
    · contradiction
  | cons x xs ih =>
    unfold IR.Memory.assembleParts at h
    by_cases ok : 0 < x.size ∧ x.size ≤ n
    · cases head : IR.Memory.piece p x m.writes <;> cases tail : m.assembleParts (p+x.size) (n-x.size) xs <;>
        simp [head,tail,ok,guard] at h
      obtain rfl := h
      have good : _ = MachineState.readPadded m.bytes p x.size := piece_eq m.base m.writes p x _ head
      rw [good, ih tail, ← split_slice, Nat.add_sub_of_le ok.2]
    · simp [guard,ok] at h
      contradiction

theorem first_recipe {m : IR.Memory} {p n data} {rs : List (List BytePiece)}
    (h : m.firstRecipe p n rs = some data) : data = MachineState.readPadded m.bytes p n := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    unfold IR.Memory.firstRecipe at h
    split at h
    · obtain rfl := Option.some.inj h; exact assembled ‹_›
    · exact ih h

private theorem word_slice (m : IR.Memory) (p n : Nat) (use : MemoryUse) :
    m.wordSlice p n use = MachineState.readPadded m.bytes p n := by
  unfold IR.Memory.wordSlice
  dsimp only [Id.run,pure]
  split
  · subst n; split <;> first | exact (find_slice ‹_›).symm | exact range_eq ..
  · split
    · subst n; split
      · split
        · rw [show 64=32+32 by decide,split_slice,find_slice ‹_›,find_slice ‹_›]
        · exact range_eq ..
      · exact range_eq ..
    · exact range_eq ..

theorem slice_eq (m : IR.Memory) (p n : Nat) (use : MemoryUse) : m.slice p n use = MachineState.readPadded m.bytes p n := by
  unfold IR.Memory.slice
  dsimp only [Id.run,pure]
  split
  · split <;> first | exact first_recipe ‹_› | exact word_slice ..
  · exact word_slice ..

end Decompiler.Proof.Memory

namespace Decompiler.IR
open EvmSemantics

theorem Memory.extent_eq (m : Memory) : m.extent = m.bytes.size := by
  obtain ⟨base,ws⟩ := m
  unfold extent bytes
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [List.foldr_cons, replay,MachineState.writeBytes_size,Proof.Memory.fragment_size,ih]

theorem Memory.zero_past (m : Memory) (p : Nat) (past : m.extent ≤ p) :
    (0 : UInt256) = MachineState.readWord m.bytes p := by
  rw [Memory.extent_eq] at past
  have empty : MachineState.readPadded m.bytes p 32 = MachineState.readPadded .empty 0 32 := by
    apply Proof.Memory.bytes_ext (by simp)
    intro i h
    rw [Proof.Memory.read_size] at h
    rw [Proof.Memory.read_byte _ _ _ _ h,Proof.Memory.read_byte _ _ _ _ h,getElem?_neg _ (p+i) (by omega)]
    simp
  rw [MachineState.readWord,empty]
  decide +kernel

theorem Memory.zero_hole (m : Memory) (p : Nat) (gap : m.hole p = true) :
    (0 : UInt256) = MachineState.readWord m.bytes p := by
  obtain ⟨base,ws⟩ := m
  simp [Memory.hole] at gap
  have outside (xs : List MemoryWrite)
      (all : ∀ w ∈ xs, p+32 ≤ w.offset ∨ w.offset+w.fragment.size ≤ p) :
      MachineState.readPadded (Memory.replay base xs) p 32 = MachineState.readPadded base p 32 := by
    induction xs with
    | nil => rfl
    | cons w rest ih =>
      rw [Memory.replay,Proof.Memory.outside_slice _ _ _ _ _ (by
        have := all w (by simp); rw [Proof.Memory.fragment_size]; omega)]
      exact ih (fun v hv => all v (by simp [hv]))
  have h := Memory.zero_past (⟨base,[]⟩ : Memory) p gap.1
  unfold MachineState.readWord at h ⊢
  change 0 = UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (MachineState.readPadded (Memory.replay base ws) p 32))
  rw [outside ws gap.2]
  exact h

theorem Memory.readWord_disjoint (m : Memory) (p : Nat) (f : Fragment) (site q : Nat)
    (separate : q+32 ≤ p ∨ p+f.size ≤ q) :
    MachineState.readWord m.bytes q = MachineState.readWord (m.define p f site).bytes q := by
  rw [Proof.Memory.define_eq,MachineState.readWord,MachineState.readWord,
    Proof.Memory.outside_slice _ _ _ _ _ (by rw [Proof.Memory.fragment_size]; omega)]

end Decompiler.IR
