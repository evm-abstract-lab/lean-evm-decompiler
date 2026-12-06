import Decompiler.IR.Memory

namespace Decompiler.Proof.Memory
open EvmSemantics Decompiler.IR

private def digits (n : Nat) : Nat → List UInt8
  | 0 => []
  | k+1 => UInt8.ofNat (n % 256) :: digits (n / 256) k

private theorem digits_length (n k : Nat) : (digits n k).length = k := by
  induction k generalizing n <;> simp [digits, *]

private theorem lowDigits (n start k : Nat) (acc : Array UInt8) :
    ((List.range' start k).foldl (fun (s : Nat × Array UInt8) _ =>
      (s.1 / 256,s.2.push (UInt8.ofNat (s.1 % 256)))) (n,acc)).2 = acc ++ (digits n k).toArray := by
  induction k generalizing n start acc with
  | zero => simp [digits]
  | succ k ih =>
    rw [List.range'_succ,List.foldl_cons,ih]
    apply Array.toList_inj.mp
    simp [digits]

private theorem encoding (n k : Nat) :
    (Data.Bytes.natToBytesPadded n k).data = (digits n k).reverse.toArray := by
  unfold Data.Bytes.natToBytesPadded
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl, Id.run_pure, Id.run_bind,
    lowDigits,List.foldl_push_eq_append]
  change #[] ++ _ = _
  simp only [Array.empty_append]
  apply Array.toList_inj.mp
  simp only [Array.mkEmpty_eq, Array.empty_append]
  apply List.ext_getElem (by simp [digits_length])
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,List.getElem_reverse,digits_length]
  rw [getElem!_pos (h := by simp [digits_length]; simp [digits_length] at hj; omega)]
  simp

private theorem digit_at (n k i : Nat) (bound : i < k) :
    (digits n k)[i]'(by simpa [digits_length] using bound) = UInt8.ofNat ((n / 256^i)%256) := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [digits]
    | succ i => simpa [digits,Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm] using ih (n/256) i (by omega)

theorem be32_byte (v : UInt256) (i : Nat) (hi : i < 32) :
    (be32 v)[i]?.getD 0 = UInt8.ofNat ((v.toNat/256^(31-i))%256) := by
  have eq : be32 v = ⟨(digits v.toNat 32).reverse.toArray⟩ := congrArg ByteArray.mk (encoding v.toNat 32)
  rw [eq]
  have bound : i < (ByteArray.mk (digits v.toNat 32).reverse.toArray).size := by
    change i < (digits v.toNat 32).reverse.toArray.size
    simpa [digits_length] using hi
  rw [getElem?_pos _ i bound,Option.getD_some]
  change (digits v.toNat 32).reverse.toArray[i] = _
  simp only [List.getElem_toArray,List.getElem_reverse,digits_length]
  exact digit_at _ _ _ (by omega)

private theorem decoded (n k : Nat) (bound : n < 256^k) :
    (digits n k).reverse.foldl (fun a (b : UInt8) => a*256+b.toNat) 0 = n := by
  induction k generalizing n with
  | zero => simp_all [digits]
  | succ k ih =>
    simp only [digits,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using bound))]
    simp only [UInt8.toNat_ofNat']
    change n / 256 * 256 + n % 256 % 256 = n
    omega

@[simp] theorem be32_size (v : UInt256) : (be32 v).size = 32 := by
  rw [← ByteArray.size_data,be32,encoding]
  simp [digits_length]

theorem list_eq (b : ByteArray) : b.toList = b.data.toList := by
  have loop (i : Nat) (acc : List UInt8) :
      ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
    fun_induction ByteArray.toList.loop b i acc with
    | case1 i r h ih =>
      rw [ih, List.drop_eq_getElem_cons (l := b.data.toList) (i := i) (by simpa using h)]
      rw [List.reverse_cons]
      simp [ByteArray.get!,getElem!_pos b.data i (by simpa using h : i < b.data.size)]
    | case2 i r h => simp [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt h : b.data.toList.length ≤ i)]
  simpa [ByteArray.toList] using loop 0 []

theorem decode_be32 (v : UInt256) :
    UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (be32 v)) = v := by
  unfold Data.Bytes.bytesToBigEndianNat
  rw [list_eq,be32,encoding,List.toList_toArray,decoded _ _ v.val.isLt]
  cases v with
  | mk w => exact congrArg UInt256.mk (Fin.ext (Nat.mod_eq_of_lt w.isLt))

@[simp] theorem read_size (bs : ByteArray) (p n : Nat) :
    (MachineState.readPadded bs p n).size = n := by
  unfold MachineState.readPadded
  rw [ByteArray.size_append,ByteArray.size_extract]
  change _ + (Array.replicate _ (0 : UInt8)).size = n
  rw [Array.size_replicate]
  have := Nat.min_le_right p bs.size
  have := Nat.min_le_left (bs.size - min p bs.size) n
  have := Nat.min_le_right (bs.size - min p bs.size) n
  simp only [Nat.min_def] at *
  grind

theorem read_byte (bs : ByteArray) (p n i : Nat) (hi : i < n) :
    (MachineState.readPadded bs p n)[i]?.getD 0 = bs[p+i]?.getD 0 := by
  have bound : i < (MachineState.readPadded bs p n).size := by simpa using hi
  rw [getElem?_pos (MachineState.readPadded bs p n) i bound, Option.getD_some]
  unfold MachineState.readPadded at bound ⊢
  dsimp only at bound ⊢
  by_cases inside : p+i < bs.size
  · rw [getElem?_pos bs (p+i) inside, Option.getD_some,ByteArray.getElem_append_left,ByteArray.getElem_extract]
    · simp [Nat.min_eq_left (by omega : p ≤ bs.size)]
    · rw [ByteArray.size_extract]; simp only [Nat.min_def]; grind
  · rw [getElem?_neg bs (p+i) inside, Option.getD_none, ByteArray.getElem_append_right]
    · simp [ByteArray.getElem_eq_getElem_data]
    · rw [ByteArray.size_extract]; simp only [Nat.min_def]; grind


theorem bytes_ext {a b : ByteArray} (size : a.size = b.size)
    (atByte : ∀ i, i < a.size → a[i]?.getD 0 = b[i]?.getD 0) : a = b := by
  apply ByteArray.ext_getElem size
  intro i ha hb
  simpa [ha,hb] using atByte i ha

theorem split_slice (b : ByteArray) (p n k : Nat) :
    MachineState.readPadded b p (n+k) =
      MachineState.readPadded b p n ++ MachineState.readPadded b (p+n) k := by
  apply bytes_ext (by simp)
  intro i h
  rw [read_size] at h
  rw [read_byte _ _ _ _ h]
  have bound : i < (MachineState.readPadded b p n ++ MachineState.readPadded b (p+n) k).size := by simpa using h
  rw [getElem?_pos _ i bound, Option.getD_some]
  by_cases first : i < n
  · have small : i < (MachineState.readPadded b p n).size := by simpa using first
    rw [ByteArray.getElem_append_left small]
    have eq := read_byte b p n i first
    rw [getElem?_pos _ i small, Option.getD_some] at eq
    exact eq.symm
  · have small : i-n < (MachineState.readPadded b (p+n) k).size := by rw [read_size]; omega
    rw [ByteArray.getElem_append_right (by simpa using Nat.le_of_not_gt first)]
    have eq := read_byte b (p+n) k (i-n) (by omega)
    rw [getElem?_pos _ (i-n) small, Option.getD_some, show p+n+(i-n) = p+i by omega] at eq
    simpa only [read_size] using eq.symm


end Decompiler.Proof.Memory
