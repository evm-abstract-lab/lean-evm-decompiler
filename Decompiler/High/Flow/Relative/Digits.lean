import Decompiler.Proof.DecodedWord

/-!
Conservative low-byte sets after an increment of a memory word and two
known word stores. Addresses can wrap or coincide. For a sub-word
increment below 256 each earlier byte changes only on a carry.
-/
namespace Decompiler.High.Flow.Relative.Digits
open EvmSemantics EVM Decompiler.Proof.Memory

def digit (x : UInt256) (i : Nat) := x.toNat / 256^i % 256

def atByte (m : ByteArray) (j : Nat) := (m[j]?.getD 0).toNat

private theorem encoded (x : UInt256) {j} (small : j < 32) :
    atByte (IR.be32 x) j = digit x (31-j) := by
  rw [atByte,be32_byte _ _ small,UInt8.toNat_ofNat']
  change _ % 256 % 256 = _
  rw [Nat.mod_mod]
  rfl

private theorem word (m : ByteArray) (p : Nat) {i} (small : i < 32) :
    digit (MachineState.readWord m p) i = atByte m (p+(31-i)) := by
  have bound : 31-i < 32 := by omega
  have h := encoded (MachineState.readWord m p) bound
  rw [be32_readWord,atByte,read_byte _ _ _ _ bound,show 31-(31-i) = i by omega] at h
  exact h.symm

private theorem octet_mod (x i : Nat) (small : i < 32) :
    (x % UInt256.size) / 256^i % 256 = x / 256^i % 256 := by
  have divides : 256^i * 256 ∣ UInt256.size := by
    rw [← Nat.pow_succ,show UInt256.size = 256^32 by rfl]
    exact Nat.pow_dvd_pow 256 small
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ divides,Nat.mod_mul_right_div_self]

private def changed (step x : Nat) : List Nat :=
  [x,(x+1)%256,(x+step)%256]

private theorem increment (x delta : UInt256) (tiny : delta.toNat < 256) {i} (small : i < 32) :
    digit (delta.add x) i ∈ changed delta.toNat (digit x i) := by
  change (delta.toNat+x.toNat)%UInt256.size / 256^i % 256 ∈ _
  rw [octet_mod _ _ small,Nat.add_comm]
  simp only [changed,digit,List.mem_cons,List.not_mem_nil,or_false]
  cases i with
  | zero =>
    simp only [Nat.pow_zero,Nat.div_one]
    exact .inr (.inr (Nat.mod_add_mod _ _ _).symm)
  | succ i =>
    have lower : 256 ≤ 256^(i+1) :=
      Nat.pow_le_pow_right (show (256 : Nat) > 0 by decide) (show 1 ≤ i+1 by omega)
    have down : x.toNat / 256^(i+1) ≤ (x.toNat+delta.toNat)/256^(i+1) :=
      Nat.div_le_div_right (by omega)
    have up : (x.toNat+delta.toNat)/256^(i+1) ≤ x.toNat / 256^(i+1) + 1 := by
      rw [← Nat.add_div_right _ (by omega : 0 < 256^(i+1))]
      exact Nat.div_le_div_right (by omega)
    by_cases same : (x.toNat+delta.toNat)/256^(i+1) = x.toNat / 256^(i+1)
    · exact .inl (congrArg (· % 256) same)
    have one : (x.toNat+delta.toNat)/256^(i+1) = x.toNat / 256^(i+1) + 1 := by omega
    exact .inr (.inl (by rw [one,Nat.mod_add_mod]))

def write (m : ByteArray) (p : Nat) (x : UInt256) :=
  MachineState.writeBytes m (IR.be32 x) p

def plus (m : ByteArray) (q : Nat) (delta : UInt256) :=
  write m q (delta.add (MachineState.readWord m q))

private theorem after_plus (m : ByteArray) (q p : Nat) (delta : UInt256) (tiny : delta.toNat < 256) :
    atByte (plus m q delta) p ∈ changed delta.toNat (atByte m p) := by
  unfold atByte plus write
  rw [MachineState.writeBytes_getElem?_getD,be32_size]
  split
  · rename_i hit
    have low : p-q < 32 := by omega
    change atByte (IR.be32 _) (p-q) ∈ _
    rw [encoded _ low]
    have h := increment (MachineState.readWord m q) delta tiny (show 31-(p-q) < 32 by omega)
    rw [word _ _ (by omega),show q+(31-(31-(p-q))) = p by omega] at h
    exact h
  · exact List.mem_cons_self ..

private def digits (v : UInt256) := (List.range 32).map (digit v)

private theorem after_write {m p vals} (h : atByte m p ∈ (vals : List Nat))
    (dst : Nat) (x : UInt256) : atByte (write m dst x) p ∈ vals ++ digits x := by
  apply List.mem_append.mpr
  rw [atByte,write,MachineState.writeBytes_getElem?_getD,be32_size]
  split
  · right
    change atByte (IR.be32 x) (p-dst) ∈ _
    rw [encoded _ (by omega)]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩
  · exact .inl h

def allowed (old delta a b : UInt256) (i : Nat) :=
  (changed delta.toNat (digit old i) ++ digits a ++ digits b).eraseDups

private theorem possible (m : ByteArray) (p q r s : Nat) (delta a b : UInt256)
    (tiny : delta.toNat < 256) {i} (small : i < 32) :
    digit (MachineState.readWord (write (write (plus m q delta) r a) s b) p) i ∈
      allowed (MachineState.readWord m p) delta a b i := by
  rw [word _ _ small,allowed,List.mem_eraseDups,word _ _ small]
  exact after_write (after_write (after_plus m q _ delta tiny) r a) s b

def casesOf (old delta a b : UInt256) : List Nat :=
  let values := allowed old delta a b
  (values 3).flatMap fun x =>
    (values 2).flatMap fun y =>
      (values 1).flatMap fun z =>
        (values 0).map fun w => ((x*256+y)*256+z)*256+w

private theorem collect (x : UInt256) :
    ((digit x 3*256+digit x 2)*256+digit x 1)*256+digit x 0 = x.toNat % 2^32 := by
  simp only [digit, Nat.pow_zero, Nat.div_one]
  change (((x.toNat / 16777216 % 256)*256+x.toNat / 65536 % 256)*256+
    x.toNat / 256 % 256)*256+x.toNat % 256 = x.toNat % 4294967296
  omega

/-- No alignment or separation assumption on any of the four locations. -/
theorem complete (m : ByteArray) (p q r s : Nat) (delta a b : UInt256)
    (tiny : delta.toNat < 256) :
    (MachineState.readWord (write (write (plus m q delta) r a) s b) p).toNat % 2^32 ∈
      casesOf (MachineState.readWord m p) delta a b := by
  have pick := @possible m p q r s delta a b tiny
  exact List.mem_flatMap.mpr ⟨_,pick (i:=3) (by decide),List.mem_flatMap.mpr ⟨_,pick (i:=2) (by decide),
    List.mem_flatMap.mpr ⟨_,pick (i:=1) (by decide),List.mem_map.mpr ⟨_,pick (i:=0) (by decide),collect _⟩⟩⟩⟩

end Decompiler.High.Flow.Relative.Digits
