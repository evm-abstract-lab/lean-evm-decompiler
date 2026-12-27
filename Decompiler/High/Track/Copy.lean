import Decompiler.High.Track.Facts

/-!
Track memory-to-memory copies against the snapshot taken before the
write. The recovered cells and any small computed intersection are
bounded independently of both the byte addresses and the copy length.
-/
namespace Decompiler.High.Track
open EvmSemantics Proof.Memory

private theorem nested (m : ByteArray) (src width p n : Nat) (fits : p+n ≤ width) :
    MachineState.readPadded (MachineState.readPadded m src width) p n =
      MachineState.readPadded m (src+p) n := by
  apply bytes_ext (by simp)
  intro i h
  rw [read_size] at h
  rw [read_byte _ _ _ _ h,read_byte _ _ _ _ (by omega),read_byte _ _ _ _ h,Nat.add_assoc]

/-- Recover a short source slice only if one recorded word contains it. -/
private def part (cells : Cells) (src n : Nat) : Option ByteArray := do
  guard (n ≤ 32)
  let (p,w) ← cells.find? (fun (a,_) => a ≤ src && src+n ≤ a+32)
  return MachineState.readPadded (IR.be32 w) (src-p) n

private theorem part_ok {m cells src n data} (h : represents m cells)
    (hit : part cells src n = some data) : MachineState.readPadded m src n = data := by
  simp only [part,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,⟨p,w⟩,found,result⟩ := hit
  cases result
  have mem := List.mem_of_find?_eq_some found
  have fits := List.find?_some found
  simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
  rw [← h p w mem,be32_readWord,nested _ _ _ _ _ (by omega)]
  congr 1
  omega

private def move (cells : Cells) (dest src n : Nat) : Cells :=
  cells.filterMap fun (p,w) =>
    if src ≤ p && p+32 ≤ src+n then some (dest+(p-src),w) else none

private theorem move_ok {source cells} (h : represents source cells)
    (base : ByteArray) (dest src n : Nat) :
    represents (MachineState.writeBytes base (MachineState.readPadded source src n) dest)
      (move cells dest src n) := by
  intro a v found
  obtain ⟨⟨p,w⟩,old,same⟩ := List.mem_filterMap.mp found
  dsimp only at same
  split at same
  · rename_i fits
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    cases same
    rw [MachineState.readWord,inside_slice _ _ _ _ _ (by omega) (by rw [read_size]; omega),
      nested _ _ _ _ _ (by omega),show src + (dest + (p-src)-dest) = p by omega]
    exact h _ _ old
  · contradiction

/-- A large copy can still transfer complete tracked words at either
    end. Unknown source bytes invalidate every overlapping destination
    cell. Copies contained in one known word also update partial cells. -/
def copyCells (old source : Cells) (dest src n : Nat) : Cells :=
  let retained := match part source src n with
    | some data => splice old dest n (fun _ => data)
    | none => preserved old dest n
  (move source dest src n ++ retained).take 8

theorem copyCells_ok {m image old source} (h : represents m old) (data : represents image source)
    (dest src n : Nat) :
    represents (MachineState.writeBytes m (MachineState.readPadded image src n) dest)
      (copyCells old source dest src n) := by
  intro a v mem
  unfold copyCells at mem
  rcases List.mem_append.mp (List.mem_of_mem_take mem) with exactWord | kept
  · exact move_ok data _ _ _ _ a v exactWord
  · cases eq : part source src n with
    | none =>
      simp only [eq] at kept
      apply preserve h _ _ a v
      simpa only [read_size] using kept
    | some bytes =>
      simp only [eq] at kept
      have same := part_ok data eq
      rw [same]
      exact splice_ok h dest n (fun _ => bytes) (by rw [← same,read_size]) a v kept

end Decompiler.High.Track
