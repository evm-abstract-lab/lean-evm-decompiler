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

/-- Two known words can supply an unaligned load. Bound both reads by
    the requested window. A missing byte makes the whole query fail. -/
private def span? (cells : Cells) (p n : Nat) : Option ByteArray :=
  match part cells p n with
  | some data => some data
  | none => do
    guard (n ≤ 32)
    let (q,_) ← cells.find? (fun (q,_) => q ≤ p && p < q+32 && q+32 < p+n)
    let front := q+32-p
    let left ← part cells p front
    let right ← part cells (p+front) (n-front)
    return left ++ right

private theorem span_ok {m cells p n data} (model : represents m cells)
    (ok : span? cells p n = some data) : MachineState.readPadded m p n = data := by
  unfold span? at ok
  split at ok
  · rename_i yes
    exact part_ok model (yes.trans ok)
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,⟨q,v⟩,found,x,a,y,b,result⟩ := ok
    cases result
    have bound := List.find?_some found
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
    rw [← part_ok model a,← part_ok model b,← split_slice]
    congr 1
    omega

/-- Preserve the exact-address fast path for ordinary aligned loads. -/
def readCells (cells : Cells) (p : Nat) : Option UInt256 :=
  match cells.lookup p with
  | some v => some v
  | none =>
    match cells with
    | _::_::_ => (span? cells p 32).map (fun bs => UInt256.ofNat (Data.Bytes.bytesToBigEndianNat bs))
    | _ => none

theorem readCells_ok {m cells p w} (model : represents m cells)
    (hit : readCells cells p = some w) : MachineState.readWord m p = w := by
  unfold readCells at hit
  split at hit
  · rename_i found
    cases hit
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
    exact model _ _ (by rw [eq]; simp)
  · split at hit
    · obtain ⟨_,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [MachineState.readWord,span_ok model found]
    · contradiction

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

/-- Observing a single word after a write only requires the slice
    intersecting that word. The surrounding memory can be arbitrary. -/
private theorem clipped (m data : ByteArray) (p dst : Nat) :
    let first := max p dst
    let len := min (p+32) (dst+data.size) - first
    MachineState.readWord (MachineState.writeBytes m
      (MachineState.readPadded data (first-dst) len) first) p =
    MachineState.readWord (MachineState.writeBytes m data dst) p := by
  dsimp only [MachineState.readWord]
  apply congrArg UInt256.ofNat
  apply congrArg Data.Bytes.bytesToBigEndianNat
  apply bytes_ext (by simp)
  intro i h
  rw [read_size] at h
  rw [read_byte _ _ _ _ h,read_byte _ _ _ _ h,
    MachineState.writeBytes_getElem?_getD,MachineState.writeBytes_getElem?_getD,read_size]
  split
  · rw [ite_eq_left (by omega),read_byte _ _ _ _ (by omega)]
    congr 2
    omega
  · rw [ite_eq_right (by omega)]

/-- Patch at most 32 affected bytes of an old cell. A large copy may
    touch unknown data elsewhere. Whole cells already supplied by
    `move` do not need a second entry. -/
private def repair (source : Cells) (dst src n p : Nat) (w : UInt256) : Option UInt256 := do
  if p+32 ≤ dst || dst+n ≤ p then return w
  if dst ≤ p && p+32 ≤ dst+n && (source.lookup (src+(p-dst))).isSome then none
  let first := max p dst
  let len := min (p+32) (dst+n) - first
  let bytes ← span? source (src+(first-dst)) len
  return patchWord p first w bytes

private theorem repair_ok {m image source dst src n p v} (model : represents image source)
    (ok : repair source dst src n p (MachineState.readWord m p) = some v) :
    MachineState.readWord (MachineState.writeBytes m (MachineState.readPadded image src n) dst) p = v := by
  unfold repair at ok
  split at ok
  · rename_i apart
    simp only [Bool.or_eq_true,decide_eq_true_eq] at apart
    cases ok
    rw [MachineState.readWord,outside_slice _ _ _ _ _ (by rw [read_size]; omega)]
    rfl
  · rename_i overlap
    simp only [Bool.or_eq_true,decide_eq_true_eq] at overlap
    split at ok
    · contradiction
    · simp only [bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,found,result⟩ := ok
      cases result
      rw [patchWord_eq,← span_ok model found,← nested image src n _ _ (by omega)]
      simpa only [read_size] using (clipped m (MachineState.readPadded image src n) p dst).symm

/-- A zero-length copy preserves every old cell, including one whose
    address range contains the destination. All other reads use the
    pre-copy image, even when source and destination overlap. -/
def copyCells (old source : Cells) (dest src n : Nat) : Cells :=
  if n == 0 then old else
    let retained := old.filterMap fun (p,w) => (repair source dest src n p w).map (p,·)
    (move source dest src n ++ retained).take 8

theorem copyCells_ok {m image old source} (h : represents m old) (data : represents image source)
    (dest src n : Nat) :
    represents (MachineState.writeBytes m (MachineState.readPadded image src n) dest)
      (copyCells old source dest src n) := by
  unfold copyCells
  split
  · rename_i zero
    rw [MachineState.writeBytes,ite_eq_left (by simpa using zero)]
    exact h
  · intro a v mem
    rcases List.mem_append.mp (List.mem_of_mem_take mem) with exactWord | kept
    · exact move_ok data _ _ _ _ a v exactWord
    · obtain ⟨⟨p,w⟩,old,hit⟩ := List.mem_filterMap.mp kept
      obtain ⟨_,ok,eq⟩ := Option.map_eq_some_iff.mp hit
      rw [← h p w old] at ok
      cases eq
      exact repair_ok data ok

end Decompiler.High.Track
