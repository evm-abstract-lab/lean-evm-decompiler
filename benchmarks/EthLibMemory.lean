import Lean.Elab.Command
import Lean.Util.CollectAxioms
import EvmLang.Resources
import EthLib.Execution.Evm.Gas.Memory
import EthLib.Execution.Evm.Machine.Memory

/-!
Compare the memory fees and bytes that the decompiler actually uses with
the unmodified EthLib definitions. The language keeps its high-water mark
in words and EthLib uses bytes. The two representations may store different
amounts of trailing zero padding. Each observation uses the same index.
Run this optional module with benchmarks/check_ethlib.py.
-/
namespace MemoryAgreement

open EvmSemantics EvmSemantics.EVM EvmLang.High
open EthLib.Execution.Evm (wordCount ceil32 extendMemory memoryGasCost)
open EthLib.Base (U256)

private theorem count_words (w : Nat) : wordCount (32 * w) = w := by
  unfold wordCount Nat.ceilDiv EthLib.Execution.Evm.WORD_BYTES
  omega

theorem price (w : Nat) : memoryGasCost (32 * w) = MachineState.memCost w := by
  unfold memoryGasCost MachineState.memCost
  simp only [count_words, EthLib.Execution.Evm.GasCosts.MEMORY_PER_WORD,
    Nat.mul_comm w 3]

private theorem price_le {x y : Nat} (h : x ≤ y) :
    MachineState.memCost x ≤ MachineState.memCost y := by
  unfold MachineState.memCost
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.div_le_div_right (Nat.pow_le_pow_left h _))

private theorem high (w : Nat) (a b : U256) :
    MachineState.activeWordsAfter w a.toNat b.toNat =
      if b = 0 then w else max w (wordCount (a.toNat + b.toNat)) := by
  by_cases h : b = 0
  · subst b
    simp [MachineState.activeWordsAfter]
  · have nz : b.toNat ≠ 0 := by
      intro val
      exact h (BitVec.eq_of_toNat_eq val)
    simp only [MachineState.activeWordsAfter, ite_eq_right h, ite_eq_right nz,
      wordCount, Nat.ceilDiv, EthLib.Execution.Evm.WORD_BYTES]
    change max w _ = max w _
    omega

/-- Touch each range in order, as the pinned reference does. -/
def touched (w : Nat) : List (U256 × U256) → Nat
  | [] => w
  | (a,b)::xs => touched (MachineState.activeWordsAfter w a.toNat b.toNat) xs

private theorem grows (w : Nat) (xs : List (U256 × U256)) : w ≤ touched w xs := by
  induction xs generalizing w with
  | nil => exact Nat.le_refl _
  | cons r xs ih =>
    rcases r with ⟨a,b⟩
    rw [touched, high]
    apply Nat.le_trans _ (ih _)
    split <;> first | exact Nat.le_refl _ | exact Nat.le_max_left ..

/-- The sum of EthLib's successive expansion charges is the difference
    between the final and initial prices in the pinned Osaka semantics.
    Overlapping, empty and out-of-order windows are all allowed. -/
theorem expansion (w : Nat) (xs : List (U256 × U256)) :
    extendMemory (32 * w) xs =
      ⟨MachineState.memCost (touched w xs) - MachineState.memCost w, 32 * (touched w xs - w)⟩ := by
  induction xs generalizing w with
  | nil => simp [extendMemory, touched]
  | cons r xs ih =>
    rcases r with ⟨a,b⟩
    rw [touched, high, extendMemory]
    by_cases zero : b = 0
    · rw [ite_eq_left zero, ite_eq_left zero, ih]
    simp only [ite_eq_right zero, ceil32, EthLib.Execution.Evm.WORD_BYTES, count_words]
    let n := wordCount (a.toNat + b.toNat)
    by_cases fit : n ≤ w
    · have bound : 32 * n ≤ 32 * w := Nat.mul_le_mul_left _ fit
      rw [ite_eq_left bound, Nat.max_eq_left fit, ih]
    · have lt : w < n := Nat.lt_of_not_ge fit
      have bound : ¬ 32 * n ≤ 32 * w := by omega
      rw [ite_eq_right bound, Nat.max_eq_right (Nat.le_of_lt lt), ih, price, price]
      have old := price_le (Nat.le_of_lt lt)
      have more := grows n xs
      have cost := price_le more
      simp only [EthLib.Execution.Evm.ExtendMemory.mk.injEq]
      dsimp only [n] at old more cost ⊢
      constructor <;> omega

private theorem count_bytes (n : Nat) : wordCount n = (n + 31) / 32 := by
  unfold wordCount Nat.ceilDiv EthLib.Execution.Evm.WORD_BYTES
  omega

/-- Express the language's quotation using EthLib's byte count and gas.
    The language checks that its new high-water mark is representable. -/
def fromEthLib (w base rate : Nat) (n : U256) (xs : List (U256 × U256)) :
    Option (Nat × Nat) := do
  let delta := extendMemory (32 * w) xs
  let next := w + delta.expandBy / 32
  guard (next < UInt256.size)
  return (base + delta.cost + rate * wordCount n.toNat, next)

private theorem fromEthLib_eq (w base rate : Nat) (n : U256) (xs : List (U256 × U256)) :
    fromEthLib w base rate n xs = (do
      let next := touched w xs
      guard (next < UInt256.size)
      return (base + (MachineState.memCost next - MachineState.memCost w) +
        rate * ((n.toNat + 31) / 32), next)) := by
  have total : w + 32 * (touched w xs - w) / 32 = touched w xs := by
    have lo := grows w xs
    omega
  simp only [fromEthLib, expansion, count_bytes, total]

/-- The exact memory fee for a resolved range, including empty ranges.
    Both the returned quotation and failure of the size check agree. -/
theorem memory (env : Locals) (w base rate : Nat) (off size : Operand) (a n : U256)
    (offset : off.resolve env = some a.toNat) (length : size.resolve env = some n.toNat) :
    Fee.quote env w (.memory base off size rate) = fromEthLib w base rate n [(a,n)] := by
  rw [fromEthLib_eq, Fee.quote]
  simp only [touched, offset, length, bind, Option.bind, MachineState.memExpansionDelta]
  rfl

/-- The actual two-window fee, including overlaps and a destination below
    the source. The expansion charge pays for each new word once. -/
theorem ranges (env : Locals) (w base rate : Nat) (first second size : Operand) (a b n : U256)
    (source : first.resolve env = some a.toNat) (dest : second.resolve env = some b.toNat)
    (length : size.resolve env = some n.toNat) :
    Fee.quote env w (.ranges base first second size rate) =
      fromEthLib w base rate n [(a,n),(b,n)] := by
  rw [fromEthLib_eq, Fee.quote]
  simp only [touched, source, dest, length, bind, Option.bind]
  rfl

open EthLib.Execution.Evm (bufferBytes memoryWrite memoryExtend)

private theorem emptyPad : (ByteArray.mk (Array.replicate 0 0)) = .empty := rfl

/-- The two implementations clamp an unbounded starting offset at different
    points. They return identical bytes even for an entirely absent slice. -/
theorem readPadded (data : ByteArray) (start n : Nat) :
    MachineState.readPadded data start n = bufferBytes data start n := by
  unfold MachineState.readPadded bufferBytes
  by_cases inside : start < data.size
  · have trim : start + min (data.size - start) n = min (start + n) data.size := by omega
    simp only [ite_eq_left inside, Nat.min_eq_left (Nat.le_of_lt inside), trim]
    have len : (data.extract start (min (start + n) data.size)).size =
        min (data.size - start) n := by rw [ByteArray.size_extract]; omega
    rw [len]
    split
    · rename_i all
      change Nat.min (data.size - start) n = n at all
      rw [all, Nat.sub_self, emptyPad, ByteArray.append_empty]
    · rfl
  · have last : data.size ≤ start := by omega
    simp only [ite_eq_right inside, Nat.min_eq_right last, Nat.sub_self, Nat.zero_min, Nat.add_zero,
      Nat.sub_zero, ByteArray.extract_same, ByteArray.size_empty]
    split
    · rename_i h
      subst n
      rw [emptyPad, ByteArray.append_empty]
    · rfl

private theorem equalBytes {x y : ByteArray} (len : x.size = y.size)
    (elem : ∀ i, (hx : i < x.size) → (hy : i < y.size) → x[i] = y[i]) : x = y := by
  apply ByteArray.ext
  exact Array.ext len elem

/-- Compare the actual writes on the precondition of EthLib's primitive.
    The whole buffer agrees, including its prefix and untouched suffix. -/
theorem writeInside (m v : ByteArray) (p : Nat) (room : p + v.size ≤ m.size) :
    MachineState.writeBytes m v p = memoryWrite m p v := by
  by_cases empty : v.size = 0
  · simp only [MachineState.writeBytes, memoryWrite, ite_eq_left empty]
  rw [memoryWrite, ite_eq_right empty, ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_data, Nat.sub_zero, Nat.min_self, Nat.zero_add,
    ByteArray.extract_zero_size]
  have leftSize : (m.extract 0 p).size = p := by rw [ByteArray.size_extract]; omega
  have endPos : (m.extract 0 p ++ v).size = p + v.size := by
    rw [ByteArray.size_append, leftSize]
  apply equalBytes
  · rw [MachineState.writeBytes_size, ite_eq_right empty, ByteArray.size_append,
      endPos, ByteArray.size_extract]
    omega
  intro i lo hi
  have spec := MachineState.writeBytes_getElem?_getD m v p i
  rw [getElem?_pos (MachineState.writeBytes m v p) i lo, Option.getD_some] at spec
  have within : i < m.size := by
    rw [MachineState.writeBytes_size, ite_eq_right empty] at lo
    omega
  rw [spec, getElem?_pos m i within, Option.getD_some]
  by_cases left : i < p
  · rw [ite_eq_right (by omega), ByteArray.getElem_append_left (by omega),
      ByteArray.getElem_append_left (by omega), ByteArray.getElem_extract]
    simp only [Nat.zero_add]
  · by_cases right : p + v.size ≤ i
    · rw [ite_eq_right (by omega), ByteArray.getElem_append_right (by omega),
        ByteArray.getElem_extract]
      congr 1
      omega
    · rw [ite_eq_left (by omega), getElem?_pos v (i-p) (by omega), Option.getD_some,
        ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_right (by omega)]
      congr 1
      omega

/-- Growth alone preserves every zero-padded byte observation. -/
theorem zeroGrowth (m : ByteArray) (extra i : Nat) :
    (memoryExtend m extra)[i]?.getD 0 = m[i]?.getD 0 := by
  unfold memoryExtend
  split
  · rfl
  by_cases present : i < m.size
  · rw [getElem?_pos m i present,
        getElem?_pos (m ++ _) i (by rw [ByteArray.size_append]; omega),
        ByteArray.getElem_append_left present]
  rw [getElem?_neg m i present]
  by_cases later : i < (m ++ ByteArray.mk (Array.replicate extra 0)).size
  · rw [getElem?_pos _ i later, ByteArray.getElem_append_right (by omega)]
    simp only [ByteArray.getElem_eq_getElem_data, Array.getElem_replicate]
    rfl
  · rw [getElem?_neg _ i later]

/-- After a charge, the physical buffer holds the entire nonempty window.
    For an empty window neither read nor write inspects its start. -/
theorem windowCovered (m : ByteArray) (a n : U256) (w : Nat)
    (aligned : m.size = 32 * w) (nz : n.toNat ≠ 0) :
    let extra := (extendMemory m.size [(a,n)]).expandBy
    a.toNat + n.toNat ≤ (memoryExtend m extra).size := by
  intro extra
  have size : (memoryExtend m extra).size = m.size + extra := by
    unfold memoryExtend
    split
    · rename_i h
      rw [h, Nat.add_zero]
    · rw [ByteArray.size_append]
      change m.size + (Array.replicate extra (0 : UInt8)).size = _
      rw [Array.size_replicate]
  rw [size]
  dsimp only [extra]
  rw [aligned, expansion]
  simp only [touched, MachineState.activeWordsAfter, ite_eq_right nz]
  have hi := Nat.le_max_right w ((a.toNat + n.toNat - 1) / 32 + 1)
  change a.toNat + n.toNat ≤ 32 * w + 32 * (max w ((a.toNat + n.toNat - 1) / 32 + 1) - w)
  omega

/-- EthLib materializes entire paid words. The reference may store only
    the bytes up to the last write. They agree at every zero-padded index
    after charging and writing the same range. A zero-length write at a
    large offset needs neither capacity nor a special address bound. -/
theorem writeCharged (m v : ByteArray) (a n : U256) (w : Nat)
    (aligned : m.size = 32 * w) (width : v.size = n.toNat) (i : Nat) :
    let growth := extendMemory m.size [(a,n)]
    (MachineState.writeBytes m v a.toNat)[i]?.getD 0 =
      (memoryWrite (memoryExtend m growth.expandBy) a.toNat v)[i]?.getD 0 := by
  dsimp only
  by_cases empty : v.size = 0
  · simp only [MachineState.writeBytes, memoryWrite, ite_eq_left empty, zeroGrowth]
  let extra := (extendMemory m.size [(a,n)]).expandBy
  have room : a.toNat + v.size ≤ (memoryExtend m extra).size := by
    rw [width]
    exact windowCovered m a n w aligned (by omega)
  rw [← writeInside _ v _ room, MachineState.writeBytes_getElem?_getD,
    MachineState.writeBytes_getElem?_getD, zeroGrowth]

run_cmd do
  for name in [``writeCharged,
               ``windowCovered,
               ``zeroGrowth,
               ``readPadded,
               ``writeInside,
               ``memory,
               ``ranges,
               ``price,
               ``expansion] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        Lean.throwError m!"{name} uses unapproved axiom {ax}"
    Lean.logInfo m!"{name}  {deps.toList}"

end MemoryAgreement
