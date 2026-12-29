import Decompiler.Memory.ByteValue
import Decompiler.Memory.ByteState

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- Equality observes length and padded bytes, not an implementation function
    outside its length. It is the equality required by every byte consumer. -/
def Sequence.Equivalent (a b : Sequence) : Prop :=
  a.size = b.size ∧ ∀ i, a.at i = b.at i

@[simp] theorem Sequence.ofBytes_at (b : ByteArray) (i : Nat) :
    (Sequence.ofBytes b).at i = b[i]?.getD 0 := by
  by_cases h : i < b.size
  · simp [Sequence.ofBytes,Sequence.at,h]
  · simp [Sequence.ofBytes,Sequence.at,h]

@[simp] theorem Sequence.zero_at (n i : Nat) : (Sequence.zero n).at i = 0 := by
  by_cases h : i < n <;> simp [Sequence.zero,Sequence.at,h]

theorem Sequence.slice_at {a : Sequence} {p n i : Nat} (inside : i < n) :
    (a.slice p n).at i = a.at (p+i) := by simp [Sequence.slice,Sequence.at,inside]

theorem Sequence.concat_left {a b : Sequence} {i : Nat} (inside : i < a.size) :
    (a.concat b).at i = a.at i := by
  have h : i < a.size+b.size := by omega
  simp [Sequence.concat,Sequence.at,inside,h]

theorem Sequence.concat_right {a b : Sequence} {i : Nat} (after : a.size ≤ i)
    (inside : i < a.size+b.size) :
    (a.concat b).at i = b.at (i-a.size) := by
  have h : ¬ i < a.size := by omega
  simp [Sequence.concat,Sequence.at,inside,h]

theorem Sequence.Equivalent.refl (a : Sequence) : a.Equivalent a := ⟨rfl,fun _ => rfl⟩

theorem Sequence.Equivalent.trans {a b c : Sequence}
    (ab : a.Equivalent b) (bc : b.Equivalent c) : a.Equivalent c :=
  ⟨ab.1.trans bc.1,fun i => (ab.2 i).trans (bc.2 i)⟩

@[simp] theorem Sequence.toBytes_size (s : Sequence) : s.toBytes.size = s.size := by
  rw [← ByteArray.size_data]
  simp [Sequence.toBytes]

@[simp] theorem Sequence.toBytes_at (s : Sequence) (i : Nat) :
    s.toBytes[i]?.getD 0 = s.at i := by
  by_cases inside : i < s.size
  · have hi : i < s.toBytes.size := by simpa using inside
    rw [getElem?_pos s.toBytes i hi,Option.getD_some]
    simp [Sequence.toBytes,ByteArray.getElem_eq_getElem_data]
  · have hi : ¬ i < s.toBytes.size := by simpa using inside
    rw [getElem?_neg s.toBytes i hi,Option.getD_none]
    simp [Sequence.at,inside]

theorem Sequence.storageWords_at_word (storage : UInt256 → UInt256) (root : UInt256)
    {count k j : Nat} (wordInside : k < count) (byteInside : j < 32) :
    (Sequence.storageWords storage root count).at (32*k+j) =
      (IR.be32 (storage (UInt256.ofNat (root.toNat+k))))[j]?.getD 0 := by
  have inside : 32*k+j < 32*count := by omega
  have quotient : (32*k+j)/32 = k := by omega
  have remainder : (32*k+j)%32 = j := by omega
  simp [Sequence.storageWords,Sequence.at,inside,quotient,remainder]

/-- The symbolic padded slice agrees with the concrete EVM helper at every
    byte, including a source that is shorter than the requested input window. -/
theorem Sequence.readPadded (b : ByteArray) (p n : Nat) :
    (Sequence.ofBytes (MachineState.readPadded b p n)).Equivalent
      ((Sequence.ofBytes b).slice p n) := by
  refine ⟨by simp [Sequence.ofBytes,Sequence.slice],?_⟩
  intro i
  by_cases h : i < n
  · rw [Sequence.ofBytes_at,Sequence.slice_at h,Sequence.ofBytes_at]
    exact Decompiler.Proof.Memory.read_byte b p n i h
  · simp [Sequence.ofBytes,Sequence.slice,Sequence.at,h]

theorem Sequence.slice_whole (a : Sequence) : (a.slice 0 a.size).Equivalent a := by
  refine ⟨rfl,?_⟩
  intro i
  by_cases h : i < a.size
  · simp [Sequence.slice_at h]
  · simp [Sequence.slice,Sequence.at,h]

/-- Nested padded slices cannot generally be flattened: the inner slice may
    have introduced zeros. The explicit coverage condition prevents replacing
    those zeros by bytes that happen to follow the inner window. -/
theorem Sequence.slice_slice (a : Sequence) (p n q m : Nat) (covered : q+m ≤ n) :
    ((a.slice p n).slice q m).Equivalent (a.slice (p+q) m) := by
  refine ⟨rfl,?_⟩
  intro i
  by_cases h : i < m
  · rw [Sequence.slice_at h,Sequence.slice_at (by omega),Sequence.slice_at h]
    congr 1
    omega
  · simp [Sequence.slice,Sequence.at,h]

theorem Sequence.concat_slices (a : Sequence) (p n m : Nat) :
    ((a.slice p n).concat (a.slice (p+n) m)).Equivalent (a.slice p (n+m)) := by
  refine ⟨rfl,?_⟩
  intro i
  by_cases h : i < n+m
  · rw [Sequence.slice_at h]
    by_cases first : i < n
    · rw [Sequence.concat_left (by exact first),Sequence.slice_at first]
    · rw [Sequence.concat_right (by simpa [Sequence.slice] using Nat.le_of_not_gt first)
        (by simpa [Sequence.slice] using h)]
      change (a.slice (p+n) m).at (i-n) = a.at (p+i)
      rw [Sequence.slice_at (by omega)]
      congr 1
      omega
  · simp [Sequence.concat,Sequence.slice,Sequence.at,h]

/-- A symbolic byte value describes only the covered memory interval. It does
    not assert anything about adjacent memory, its extent, gas, or exceptions. -/
def Sequence.InMemory (value : Sequence) (memory : ByteArray) (offset : Nat) : Prop :=
  ∀ i, i < value.size → memory[offset+i]?.getD 0 = value.at i

theorem Sequence.inMemory_write (memory data : ByteArray) (offset : Nat) :
    (Sequence.ofBytes data).InMemory (MachineState.writeBytes memory data offset) offset := by
  intro i inside
  change i < data.size at inside
  rw [MachineState.writeBytes_getElem?_getD,ite_eq_left (by omega),Sequence.ofBytes_at]
  congr 2
  omega

/-- A source must be fully covered before its padded value can replace an
    arbitrary memory read. A value's zero extension is not a fact about the
    bytes following its physical memory region. -/
theorem Sequence.inMemory_slice {value : Sequence} {memory : ByteArray} {offset p n : Nat}
    (known : value.InMemory memory offset) (covered : p+n ≤ value.size) :
    (value.slice p n).InMemory memory (offset+p) := by
  intro i inside
  change i < n at inside
  rw [Sequence.slice_at inside]
  simpa [Nat.add_assoc] using known (p+i) (by omega)

theorem Sequence.inMemory_concat {a b : Sequence} {memory : ByteArray} {offset : Nat}
    (left : a.InMemory memory offset) (right : b.InMemory memory (offset+a.size)) :
    (a.concat b).InMemory memory offset := by
  intro i inside
  change i < a.size+b.size at inside
  by_cases first : i < a.size
  · rw [Sequence.concat_left first]
    exact left i first
  · rw [Sequence.concat_right (by omega) inside]
    have hi : i-a.size < b.size := by omega
    have address : offset+a.size+(i-a.size) = offset+i := by omega
    simpa [address] using right (i-a.size) hi

/-- Disjoint writes preserve a known byte window. This is stated against the
    reference machine helper, and does not assume aligned or word-sized writes. -/
theorem Sequence.inMemory_disjoint_write {value : Sequence} {memory data : ByteArray}
    {offset destination : Nat} (known : value.InMemory memory offset)
    (disjoint : destination+data.size ≤ offset ∨ offset+value.size ≤ destination) :
    value.InMemory (MachineState.writeBytes memory data destination) offset := by
  intro i inside
  rw [MachineState.writeBytes_getElem?_getD,ite_eq_right (by omega)]
  exact known i inside

/-- This is the shared obligation for a byte consumer: an exact-size value
    describing its memory window yields the same concrete padded byte array.
    RETURN, REVERT, hashes, logs and call inputs can all use this theorem. -/
theorem Sequence.consumer_exact {memory bytes : ByteArray} {offset : Nat}
    (known : (Sequence.ofBytes bytes).InMemory memory offset) :
    MachineState.readPadded memory offset bytes.size = bytes := by
  apply Decompiler.Proof.Memory.bytes_ext (by simp)
  intro i inside
  have hi : i < bytes.size := by simpa using inside
  rw [Decompiler.Proof.Memory.read_byte _ _ _ _ hi]
  exact (known i hi).trans (Sequence.ofBytes_at bytes i)

/-- An exact symbolic value can replace a byte window independently of its
    consumer. The expression is only materialized in this semantic statement. -/
theorem Sequence.consumer_value {value : Sequence} {memory : ByteArray} {offset : Nat}
    (known : value.InMemory memory offset) :
    MachineState.readPadded memory offset value.size = value.toBytes := by
  apply Decompiler.Proof.Memory.bytes_ext (by simp)
  intro i inside
  have hi : i < value.size := by simpa using inside
  rw [Decompiler.Proof.Memory.read_byte _ _ _ _ hi,Sequence.toBytes_at]
  exact known i hi

/-- This is the concrete proof obligation for a proposed content resolution.
    An abstract transfer checker must establish it; mere construction of a
    `Value` or success of a structural recognizer does not establish it. -/
def Value.Resolves (env : Environment) (memory : ByteArray) (offset size : Nat)
    (value : Value) : Prop :=
  ∃ sequence, value.eval env = some sequence ∧ sequence.size = size ∧
    sequence.InMemory memory offset

theorem Value.resolves_bytes {env : Environment} {memory : ByteArray} {offset size : Nat}
    {value : Value} (resolved : value.Resolves env memory offset size) :
    ∃ sequence, value.eval env = some sequence ∧
      MachineState.readPadded memory offset size = sequence.toBytes := by
  obtain ⟨sequence,eval,size_eq,known⟩ := resolved
  exact ⟨sequence,eval,size_eq ▸ Sequence.consumer_value known⟩

theorem Value.substitute_sound (env : Environment) (bind : SSA.Ref → Option Expr)
    (agree : ∀ r v, bind r = some v → v.eval env.words = some (env.words r)) (value : Value) :
    (value.substitute bind).eval env = value.eval env := by
  induction value with
  | empty => rfl
  | word e | byte e | zero e | saved pc e | region _ e | returnedPrefix pc e =>
    simp only [Value.substitute,Value.eval,Expr.substitute_sound _ _ agree]
  | source kind site p n | storageWords site p n =>
    simp only [Value.substitute,Value.eval,Expr.substitute_sound _ _ agree]
  | concat a b ih jh => simp only [Value.substitute,Value.eval,ih,jh]
  | slice a p n ih => simp only [Value.substitute,Value.eval,ih,Expr.substitute_sound _ _ agree]
  | select e a b ih jh => simp only [Value.substitute,Value.eval,ih,jh,Expr.substitute_sound _ _ agree]
  | imageWrite a p words b ih jh =>
    simp only [Value.substitute,Value.eval,ih,jh,Expr.substitute_sound _ _ agree]
  | imageSlice a p n ih =>
    simp only [Value.substitute,Value.eval,ih,Expr.substitute_sound _ _ agree]

/-- Return data is bounds-checked, unlike the zero-extending calldata/code
    sources. Natural addition also rejects an end offset that exceeds a word. -/
theorem Value.returndata_out_of_bounds (env : Environment) (site : Nat)
    (off size : Expr) (p n : UInt256)
    (offset_eval : off.eval env.words = some p)
    (size_eval : size.eval env.words = some n)
    (outside : (env.sources .returndata site).size < p.toNat+n.toNat) :
    (Value.source .returndata site off size).eval env = none := by
  simp [Value.eval,offset_eval,size_eval,outside]

/-- Zero length does not exempt RETURNDATACOPY from checking its offset. -/
theorem Value.returndata_empty_outside (env : Environment) (site : Nat) (p : UInt256)
    (outside : (env.sources .returndata site).size < p.toNat) :
    (Value.source .returndata site (.lit p) (.lit 0)).eval env = none := by
  apply Value.returndata_out_of_bounds env site (.lit p) (.lit 0) p 0 rfl rfl
  simpa only [show (0 : UInt256).toNat = 0 from rfl,Nat.add_zero] using outside

theorem Value.returndata_in_bounds (env : Environment) (site : Nat)
    (off size : Expr) (p n : UInt256)
    (offset_eval : off.eval env.words = some p)
    (size_eval : size.eval env.words = some n)
    (inside : p.toNat+n.toNat ≤ (env.sources .returndata site).size) :
    (Value.source .returndata site off size).eval env =
      some ((Sequence.ofBytes (env.sources .returndata site)).slice p.toNat n.toNat) := by
  simp [Value.eval,offset_eval,size_eval,Nat.not_lt_of_ge inside]

/-- The public RETURNDATACOPY capture samples the buffer at the copy's real
    checkpoint; internal propagation may name the latest completed call.
    The frontend must establish that these are the same dynamic buffer and
    that the raw SSA operands equal their refined expressions. Equality here
    includes failure, so even an empty copy beyond the buffer remains invalid.
    Neither equal source PCs nor a shared helper name supplies these premises. -/
theorem Value.returndata_copy_snapshot (env : Environment) (copy call : Nat)
    (actualOffset actualSize offset size : Expr)
    (snapshot : env.sources .returndata copy = env.sources .returndata call)
    (position : actualOffset.eval env.words = offset.eval env.words)
    (length : actualSize.eval env.words = size.eval env.words) :
    (Value.source .returndata copy actualOffset actualSize).eval env =
      (Value.source .returndata call offset size).eval env := by
  simp only [Value.eval,snapshot,position,length]

theorem eval_unary {env : SSA.Ref → UInt256} {op : UInt8} {e : Expr}
    {value : UInt256} {f : UInt256 → UInt256} (decode : Word.unary op = some f)
    (actual : (Expr.unary op e).eval env = some value) :
    ∃ x, e.eval env = some x ∧ value = f x := by
  cases hx : e.eval env with
  | none => simp [Expr.eval,decode,hx] at actual
  | some x => exact ⟨x,rfl,by simpa [Expr.eval,decode,hx] using actual.symm⟩

theorem eval_binary {env : SSA.Ref → UInt256} {op : UInt8} {a b : Expr}
    {value : UInt256} {f : UInt256 → UInt256 → UInt256} (decode : Word.binary op = some f)
    (actual : (Expr.binary op a b).eval env = some value) :
    ∃ x y, a.eval env = some x ∧ b.eval env = some y ∧ value = f x y := by
  cases hx : a.eval env with
  | none => simp [Expr.eval,decode,hx] at actual
  | some x =>
    cases hy : b.eval env with
    | none => simp [Expr.eval,decode,hx,hy] at actual
    | some y => exact ⟨x,y,rfl,rfl,by simpa [Expr.eval,decode,hx,hy] using actual.symm⟩

/-- The bounds consulted by region coverage and disjointness are proved for
    the exact expression evaluator, including the no-wrap unsigned arithmetic
    and large-shift cases. They are not assumptions supplied by a caller. -/
theorem bounds_sound (env : SSA.Ref → UInt256) (e : Expr) {value : UInt256}
    (actual : e.eval env = some value) : (bounds e).holds value := by
  fun_induction bounds e generalizing value with
  | case1 n =>
    have same : value = n := by simpa [Expr.eval] using actual.symm
    subst value
    exact MemoryRange.Range.exact_contains _
  | case2 e ih =>
    obtain ⟨x,hx,rfl⟩ := eval_unary (f := UInt256.isZero) rfl actual
    exact MemoryRange.Range.isZero_sound (ih hx)
  | case3 a b ih jh =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.add) rfl actual
    exact MemoryRange.Range.add_sound (ih hx) (jh hy)
  | case4 a b ih jh =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.mul) rfl actual
    exact MemoryRange.Range.mul_sound (ih hx) (jh hy)
  | case5 a b ih jh =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.sub) rfl actual
    exact MemoryRange.Range.sub_sound (ih hx) (jh hy)
  | case6 a b ih jh =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.div) rfl actual
    exact MemoryRange.Range.div_sound (ih hx) (jh hy)
  | case7 a b ih jh =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.lt) rfl actual
    exact MemoryRange.Range.lt_sound (ih hx) (jh hy)
  | case8 a b ih jh =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.eq) rfl actual
    exact MemoryRange.Range.eq_sound (ih hx) (jh hy)
  | case9 a b ih jh =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.land) rfl actual
    exact MemoryRange.Range.land_sound (ih hx) (jh hy)
  | case10 shift a large =>
    obtain ⟨x,y,hx,_,rfl⟩ := eval_binary (f := fun shift value => UInt256.shiftRight value shift) rfl actual
    have same : x = shift := by simpa [Expr.eval] using hx.symm
    subst x
    rw [UInt256.shiftRight,ite_eq_left large]
    exact MemoryRange.Range.exact_contains 0
  | case11 shift a small ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := fun shift value => UInt256.shiftRight value shift) rfl actual
    have same : x = shift := by simpa [Expr.eval] using hx.symm
    subst x
    have inside := ih hy
    change (bounds a).lo ≤ y.toNat ∧ y.toNat ≤ (bounds a).hi at inside
    simp only [UInt256.shiftRight,small,ite_false,MemoryRange.Range.holds,MemoryRange.Range.contains]
    change 0 ≤ (y.toNat >>> shift.toNat) % UInt256.size ∧
      (y.toNat >>> shift.toNat) % UInt256.size ≤ (bounds a).hi / 2^shift.toNat
    refine ⟨Nat.zero_le _,?_⟩
    exact Nat.le_trans (Nat.mod_le _ _) (by
      simpa [Nat.shiftRight_eq_div_pow] using Nat.div_le_div_right inside.2)
  | case12 => exact MemoryRange.Range.top_holds _

theorem bounds_bounded (e : Expr) : (bounds e).hi < UInt256.size := by
  have positive : 0 < UInt256.size := by decide
  have bit : 1 < UInt256.size := by decide
  have top : MemoryRange.Range.top.hi < UInt256.size := by
    change UInt256.size-1 < UInt256.size
    omega
  fun_induction bounds e with
  | case1 n => exact n.val.isLt
  | case2 a ih =>
    unfold MemoryRange.Range.isZero
    split <;> first | exact positive | skip
    split <;> exact bit
  | case3 a b ih jh => unfold MemoryRange.Range.add; split <;> assumption
  | case4 a b ih jh => unfold MemoryRange.Range.mul; split <;> assumption
  | case5 a b ih jh =>
    unfold MemoryRange.Range.sub
    split
    · exact Nat.lt_of_le_of_lt (Nat.sub_le ..) ih
    · exact top
  | case6 a b ih jh =>
    unfold MemoryRange.Range.div
    split
    · exact positive
    · split
      · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) ih
      · exact ih
  | case7 a b ih jh =>
    unfold MemoryRange.Range.lt
    split
    · exact bit
    · split
      · exact positive
      · exact bit
  | case8 a b ih jh =>
    unfold MemoryRange.Range.eq
    split
    · exact positive
    · split <;> exact bit
  | case9 a b ih jh =>
    unfold MemoryRange.Range.land
    split
    · exact ih
    · split
      · exact jh
      · exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) ih
  | case10 shift a large => exact positive
  | case11 shift a small ih => exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) ih
  | case12 => exact top

theorem constant_sound {env : SSA.Ref → UInt256} {e : Expr} {n : Nat}
    (constantValue : constant e = some n) :
    ∃ value, e.eval env = some value ∧ value.toNat = n := by
  cases e <;> simp [constant] at constantValue
  case lit value => exact ⟨value,rfl,constantValue⟩

theorem additive_sound (env : SSA.Ref → UInt256) (e : Expr) {value : UInt256}
    (actual : e.eval env = some value) :
    ∃ base, (additive e).1.eval env = some base ∧ value.toNat = base.toNat+(additive e).2 := by
  fun_induction additive e generalizing value with
  | case1 a n fits baseExpr k shape ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.add) rfl actual
    have same : y = n := by simpa [Expr.eval] using hy.symm
    subst y
    obtain ⟨base,hbase,offset⟩ := ih hx
    simp only [shape] at hbase offset
    refine ⟨base,hbase,?_⟩
    have inside := bounds_sound env a hx
    change (bounds a).lo ≤ x.toNat ∧ x.toNat ≤ (bounds a).hi at inside
    change (x.toNat+n.toNat)%UInt256.size = base.toNat+(k+n.toNat)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | case2 a n nowrap => exact ⟨value,actual,by simp⟩
  | case3 n a nonliteral fits baseExpr k shape ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.add) rfl actual
    have same : x = n := by simpa [Expr.eval] using hx.symm
    subst x
    obtain ⟨base,hbase,offset⟩ := ih hy
    simp only [shape] at hbase offset
    refine ⟨base,hbase,?_⟩
    have inside := bounds_sound env a hy
    change (bounds a).lo ≤ y.toNat ∧ y.toNat ≤ (bounds a).hi at inside
    change (n.toNat+y.toNat)%UInt256.size = base.toNat+(k+n.toNat)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | case4 n a nonliteral nowrap => exact ⟨value,actual,by simp⟩
  | case5 => exact ⟨value,actual,by simp⟩

/-- Accepted offsets are natural distances. This theorem rules out treating
    a modular subtraction that wrapped as an ordinary region offset. -/
theorem distance_sound {env : SSA.Ref → UInt256} {start point : Expr} {off : Nat}
    {a b : UInt256} (ok : distance start point = some off)
    (left : start.eval env = some a) (right : point.eval env = some b) :
    b.toNat = a.toNat+off := by
  by_cases same : start = point
  · subst point
    have ab : a = b := Option.some.inj (left.symm.trans right)
    have ho : off = 0 := by simpa [distance] using ok.symm
    simp [ab,ho]
  · generalize hleft : additive start = pairLeft
    rcases pairLeft with ⟨abase,x⟩
    generalize hright : additive point = pairRight
    rcases pairRight with ⟨bbase,y⟩
    have viaBases (checked : abase = bbase ∧ x ≤ y ∧ y-x = off) : b.toNat = a.toNat+off := by
      obtain ⟨leftBase,hl,dl⟩ := additive_sound env start left
      obtain ⟨rightBase,hr,dr⟩ := additive_sound env point right
      simp only [hleft] at hl dl
      simp only [hright] at hr dr
      rw [checked.1] at hl
      have values : leftBase = rightBase := Option.some.inj (hl.symm.trans hr)
      rw [values] at dl
      change a.toNat = rightBase.toNat+x at dl
      change b.toNat = rightBase.toNat+y at dr
      omega
    cases hs : constant start with
    | none =>
      apply viaBases
      simp [distance,same,hs,hleft,hright,guard] at ok
      split at ok <;> simp_all [failure]
    | some n =>
      cases hp : constant point with
      | none =>
        apply viaBases
        simp [distance,same,hs,hp,hleft,hright,guard] at ok
        split at ok <;> simp_all [failure]
      | some m =>
        have checked : n ≤ m ∧ m-n = off := by
          simp [distance,same,hs,hp,guard] at ok
          split at ok <;> simp_all [failure]
        obtain ⟨x,hx,hxn⟩ := constant_sound (env := env) hs
        obtain ⟨y,hy,hym⟩ := constant_sound (env := env) hp
        have ax : a = x := Option.some.inj (left.symm.trans hx)
        have by_ : b = y := Option.some.inj (right.symm.trans hy)
        simp_all
        omega

theorem roundsUp_sound {env : SSA.Ref → UInt256} {size total : Expr}
    {n m : UInt256} (ok : roundsUp size total = true)
    (sizeValue : size.eval env = some n) (totalValue : total.eval env = some m) :
    n.toNat ≤ m.toNat := by
  simp only [roundsUp,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨rfl,addFits⟩,mulFits⟩
  have computed :
      (Expr.binary 2 (.binary 4 (.binary 1 size (numeral 31)) (numeral 32)) (numeral 32)).eval env =
        some (UInt256.mul (UInt256.div (UInt256.add n 31) 32) 32) := by
    simp [Expr.eval,Word.binary,numeral,sizeValue]
    rfl
  have same : m = UInt256.mul (UInt256.div (UInt256.add n 31) 32) 32 :=
    Option.some.inj (totalValue.symm.trans computed)
  rw [same]
  have inside := bounds_sound env size sizeValue
  change (bounds size).lo ≤ n.toNat ∧ n.toNat ≤ (bounds size).hi at inside
  have addBound : n.toNat+31 < UInt256.size := by omega
  have mulBound : ((n.toNat+31)/32)*32 < UInt256.size := by omega
  change n.toNat ≤ (((n.toNat+31)%UInt256.size)/32*32)%UInt256.size
  rw [Nat.mod_eq_of_lt addBound,Nat.mod_eq_of_lt mulBound]
  omega

theorem within_sound {env : SSA.Ref → UInt256} {off : Nat} {size total : Expr}
    {n m : UInt256} (ok : within off size total = true)
    (sizeValue : size.eval env = some n) (totalValue : total.eval env = some m) :
    off+n.toNat ≤ m.toNat := by
  simp only [within,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with ⟨rfl,rfl | rounded⟩ | window
  · have same : n = m := Option.some.inj (sizeValue.symm.trans totalValue)
    simp [same]
  · simpa using roundsUp_sound rounded sizeValue totalValue
  · have hn := bounds_sound env size sizeValue
    have hm := bounds_sound env total totalValue
    simp only [MemoryRange.Range.holds,MemoryRange.Range.contains] at hn hm
    omega

theorem disjoint_sound {env : SSA.Ref → UInt256} {p n q m : Expr}
    {start width destination size : UInt256} (ok : disjoint p n q m = true)
    (hp : p.eval env = some start) (hn : n.eval env = some width)
    (hq : q.eval env = some destination) (hm : m.eval env = some size) :
    width.toNat = 0 ∨ size.toNat = 0 ∨ start.toNat+width.toNat ≤ destination.toNat ∨
      destination.toNat+size.toNat ≤ start.toNat := by
  have ap := bounds_sound env p hp
  have an := bounds_sound env n hn
  have aq := bounds_sound env q hq
  have am := bounds_sound env m hm
  simp only [MemoryRange.Range.holds,MemoryRange.Range.contains] at an am
  have ordered {a w b : Expr} {av wv bv : UInt256}
      (ha : a.eval env = some av) (hw : w.eval env = some wv)
      (hb : b.eval env = some bv) (checked : before a w b = true) :
      av.toNat+wv.toNat ≤ bv.toNat := by
    simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
    rcases checked with direct | ⟨fits,endpoint⟩
    · cases gap : distance a b with
      | none => simp [gap] at direct
      | some d =>
        have width : (bounds w).hi ≤ d := by simpa [gap] using direct
        have position := distance_sound gap ha hb
        have within := bounds_sound env w hw
        change (bounds w).lo ≤ wv.toNat ∧ wv.toNat ≤ (bounds w).hi at within
        omega
    · cases gap : distance (.binary 1 a w) b with
      | none => simp [gap] at endpoint
      | some d =>
        have endEval : (Expr.binary 1 a w).eval env = some (UInt256.add av wv) := by
          simp [Expr.eval,Word.binary,ha,hw]
        have position := distance_sound gap endEval hb
        have aBound := bounds_sound env a ha
        have wBound := bounds_sound env w hw
        change (bounds a).lo ≤ av.toNat ∧ av.toNat ≤ (bounds a).hi at aBound
        change (bounds w).lo ≤ wv.toNat ∧ wv.toNat ≤ (bounds w).hi at wBound
        have fit : av.toNat+wv.toNat < UInt256.size := by omega
        change bv.toNat = (av.toNat+wv.toNat)%UInt256.size+d at position
        rw [Nat.mod_eq_of_lt fit] at position
        omega
  simp only [disjoint,Bool.or_eq_true] at ok
  rcases ok with (interval | forward) | backward
  · have apart := MemoryRange.Range.disjoint_sound interval ap aq
    omega
  · have forward := ordered hp hn hq forward
    omega
  · have backward := ordered hq hm hp backward
    omega

theorem advance_sound {env : SSA.Ref → UInt256} {start next : Expr} {count : Nat}
    {p : UInt256} (hit : advance start count = some next)
    (actual : start.eval env = some p) :
    ∃ q, next.eval env = some q ∧ q.toNat = p.toNat+count := by
  by_cases fits : (bounds start).hi+count < UInt256.size
  · have inside := bounds_sound env start actual
    change (bounds start).lo ≤ p.toNat ∧ p.toNat ≤ (bounds start).hi at inside
    have countSmall : count < UInt256.size := by omega
    have sumSmall : p.toNat+count < UInt256.size := by omega
    by_cases zero : count = 0
    · have baseSmall : (bounds start).hi < UInt256.size := by omega
      have same : next = start := by simpa [advance,guard,baseSmall,zero] using hit.symm
      exact ⟨p,same ▸ actual,by simp [zero]⟩
    · cases hc : constant start with
      | some base =>
        have same : next = numeral (base+count) := by
          simpa [advance,guard,fits,zero,hc] using hit.symm
        obtain ⟨v,hv,vnat⟩ := constant_sound (env := env) hc
        have pv : p = v := Option.some.inj (actual.symm.trans hv)
        have loc : p.toNat = base := pv ▸ vnat
        refine ⟨UInt256.ofNat (base+count),same ▸ rfl,?_⟩
        change (base+count)%UInt256.size = p.toNat+count
        rw [← loc,Nat.mod_eq_of_lt sumSmall]
      | none =>
        have same : next = .binary 1 start (numeral count) := by
          simpa [advance,guard,fits,zero,hc] using hit.symm
        refine ⟨UInt256.add p (UInt256.ofNat count),?_,?_⟩
        · rw [same]
          simp [Expr.eval,Word.binary,numeral,actual]
        · change (p.toNat+count%UInt256.size)%UInt256.size = p.toNat+count
          rw [Nat.mod_eq_of_lt countSmall,Nat.mod_eq_of_lt sumSmall]
  · simp [advance,guard,fits,failure] at hit

theorem Sequence.storageWords_wrap (storage : UInt256 → UInt256) {count j : Nat}
    (enough : 2 ≤ count) (inside : j < 32) :
    (Sequence.storageWords storage (UInt256.ofNat (UInt256.size-1)) count).at (32+j) =
      (IR.be32 (storage 0))[j]?.getD 0 := by
  have word := Sequence.storageWords_at_word storage (UInt256.ofNat (UInt256.size-1))
    (count := count) (k := 1) (j := j) (by omega) inside
  have key : UInt256.ofNat ((UInt256.ofNat (UInt256.size-1)).toNat+1) = 0 := by decide
  simpa only [Nat.mul_one,key] using word

def Segment.Holds (env : Environment) (memory : ByteArray) (segment : Segment) : Prop :=
  ∃ start size, segment.start.eval env.words = some start ∧
    segment.size.eval env.words = some size ∧
    segment.value.Resolves env memory start.toNat size.toNat

/-- Missing regions make no claim. Every retained region has truthful scalar
    bindings, an exact length, and a byte-for-byte relation to concrete memory. -/
def Heap.Holds (env : Environment) (memory : ByteArray) (heap : Heap) : Prop :=
  ∀ segment ∈ heap.segments, segment.Holds env memory

theorem Value.empty_resolves (env : Environment) (memory : ByteArray) (offset : Nat) :
    Value.empty.Resolves env memory offset 0 := by
  refine ⟨Sequence.zero 0,rfl,rfl,?_⟩
  intro i inside
  change i < 0 at inside
  omega

theorem Value.concat_resolves {env : Environment} {memory : ByteArray} {offset n m : Nat}
    {a b : Value} (left : a.Resolves env memory offset n)
    (right : b.Resolves env memory (offset+n) m) :
    (Value.concat a b).Resolves env memory offset (n+m) := by
  obtain ⟨av,ha,na,knownA⟩ := left
  obtain ⟨bv,hb,nb,knownB⟩ := right
  refine ⟨av.concat bv,by simp [Value.eval,ha,hb],by simp [Sequence.concat,na,nb],?_⟩
  exact Sequence.inMemory_concat knownA (na ▸ knownB)

theorem sliced_resolves {env : Environment} {memory : ByteArray} {offset off : Nat}
    {value : Value} {size total : Expr} {n m : UInt256}
    (sizeValue : size.eval env.words = some n) (totalValue : total.eval env.words = some m)
    (checked : within off size total = true) (known : value.Resolves env memory offset m.toNat) :
    (sliced value off size total).Resolves env memory (offset+off) n.toNat := by
  have covered := within_sound checked sizeValue totalValue
  unfold sliced
  split
  · rename_i same
    have parts : off = 0 ∧ size = total := by simpa using same
    obtain ⟨rfl,rfl⟩ := parts
    have equal : n = m := Option.some.inj (sizeValue.symm.trans totalValue)
    simpa [equal] using known
  · obtain ⟨sequence,computed,length,contents⟩ := known
    have maxSize : m.toNat < UInt256.size := m.val.isLt
    have offSmall : off < UInt256.size := by omega
    have offNat : (UInt256.ofNat off).toNat = off := Nat.mod_eq_of_lt offSmall
    refine ⟨sequence.slice off n.toNat,?_,rfl,?_⟩
    · simp [Value.eval,numeral,Expr.eval,computed,sizeValue,offNat]
    · apply Sequence.inMemory_slice contents
      omega

theorem cover_valid {start size : Expr} {segments : List Segment} {s : Segment} {off : Nat}
    (hit : cover start size segments = some (s,off)) :
    s ∈ segments ∧ distance s.start start = some off ∧ within off size s.size = true := by
  induction segments with
  | nil => simp [cover] at hit
  | cons first rest ih =>
    cases hd : distance first.start start with
    | none =>
      simp only [cover,hd] at hit
      obtain ⟨member,dist,inside⟩ := ih hit
      exact ⟨List.mem_cons_of_mem _ member,dist,inside⟩
    | some k =>
      by_cases inside : within k size first.size = true
      · simp only [cover,hd,inside,ite_true,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨List.mem_cons_self,hd,inside⟩
      · simp only [cover,hd,ite_eq_right inside] at hit
        obtain ⟨member,dist,within⟩ := ih hit
        exact ⟨List.mem_cons_of_mem _ member,dist,within⟩

/-- Successful direct coverage is an actual resolve theorem: the checker
    guards above, not an assumed address oracle, establish exact memory bytes. -/
theorem Heap.cover_resolves {env : Environment} {memory : ByteArray} {heap : Heap}
    {start size : Expr} {p n : UInt256} {s : Segment} {off : Nat}
    (valid : heap.Holds env memory) (hp : start.eval env.words = some p)
    (hn : size.eval env.words = some n) (hit : cover start size heap.segments = some (s,off)) :
    (sliced s.value off size s.size).Resolves env memory p.toNat n.toNat := by
  obtain ⟨member,dist,within⟩ := cover_valid hit
  obtain ⟨base,width,hbase,hwidth,known⟩ := valid s member
  have location := distance_sound dist hbase hp
  have resolved := sliced_resolves hn hwidth within known
  simpa only [← location] using resolved


theorem constant_bounds {e : Expr} {n : Nat} (known : constant e = some n) :
    bounds e = MemoryRange.Range.exact n := by
  cases e <;> simp [constant] at known
  case lit value => simpa [bounds] using congrArg MemoryRange.Range.exact known

theorem numeral_bounds {n : Nat} (small : n < UInt256.size) :
    bounds (numeral n) = MemoryRange.Range.exact n := by
  change MemoryRange.Range.exact (n%UInt256.size) = MemoryRange.Range.exact n
  rw [Nat.mod_eq_of_lt small]

/-- The symbolic residual is ordinary subtraction of an existing prefix;
    the guards do not authorize a wrapped subtraction or a negative length. -/
theorem dropPrefix_sound {env : SSA.Ref → UInt256} {size remainder : Expr}
    {count : Nat} {n : UInt256} (hit : dropPrefix size count = some remainder)
    (actual : size.eval env = some n) :
    ∃ rest, remainder.eval env = some rest ∧ rest.toNat = n.toNat-count ∧ count ≤ n.toNat := by
  by_cases zero : count = 0
  · subst count
    have same : remainder = size := by simpa [dropPrefix] using hit.symm
    exact ⟨n,same ▸ actual,by simp,by omega⟩
  · cases hc : constant size with
    | some total =>
      have checked : count ≤ total ∧ numeral (total-count) = remainder := by
        simp [dropPrefix,zero,hc,guard] at hit
        split at hit <;> simp_all [failure]
      obtain ⟨value,hv,hNat⟩ := constant_sound (env := env) hc
      have same : n = value := Option.some.inj (actual.symm.trans hv)
      subst n
      have small : total-count < UInt256.size := by
        have bound : value.toNat < UInt256.size := value.val.isLt
        omega
      refine ⟨UInt256.ofNat (total-count),?_,?_,?_⟩
      · rw [← checked.2]
        rfl
      · change (total-count)%UInt256.size = value.toNat-count
        rw [Nat.mod_eq_of_lt small,hNat]
      · omega
    | none =>
      generalize hd : additive size = pair
      rcases pair with ⟨base,k⟩
      have checks : count ≤ k ∧ (bounds base).hi+k < UInt256.size := by
        simp [dropPrefix,zero,hc,hd,guard] at hit
        split at hit <;> simp_all [failure]
      obtain ⟨v,hv,parts⟩ := additive_sound env size actual
      simp only [hd] at hv parts
      have inside := bounds_sound env base hv
      change (bounds base).lo ≤ v.toNat ∧ v.toNat ≤ (bounds base).hi at inside
      by_cases same : count = k
      · have nonzero : k ≠ 0 := by omega
        have rest : remainder = base := by simpa [dropPrefix,hc,hd,guard,checks,same,nonzero] using hit.symm
        refine ⟨v,rest ▸ hv,?_,?_⟩ <;> omega
      · have rest : remainder = .binary 1 base (numeral (k-count)) := by
          simpa [dropPrefix,zero,hc,hd,guard,checks,same] using hit.symm
        have deltaSmall : k-count < UInt256.size := by omega
        have sumSmall : v.toNat+(k-count) < UInt256.size := by omega
        refine ⟨UInt256.add v (UInt256.ofNat (k-count)),?_,?_,?_⟩
        · rw [rest]
          simp [Expr.eval,Word.binary,numeral,hv]
        · change (v.toNat+(k-count)%UInt256.size)%UInt256.size = n.toNat-count
          rw [Nat.mod_eq_of_lt deltaSmall,Nat.mod_eq_of_lt sumSmall]
          omega
        · omega

theorem fixedPrefix_valid {start width : Nat} {segments : List Segment}
    {segment : Segment} {off count : Nat}
    (hit : fixedPrefix start width segments = some (segment,off,count)) :
    segment ∈ segments ∧ ∃ base len, constant segment.start = some base ∧
      constant segment.size = some len ∧ base+off = start ∧ off+count ≤ len ∧
      0 < count ∧ count ≤ width ∧ start+count < UInt256.size := by
  fun_induction fixedPrefix start width segments with
  | case1 => simp at hit
  | case2 first rest base len hs hp inside countValue fits =>
    simp only [Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    simp only [Bool.and_eq_true,decide_eq_true_eq] at inside fits
    refine ⟨List.mem_cons_self,base,len,hp,hs,?_,?_,?_,?_,?_⟩ <;> omega
  | case3 first rest base len hs hp inside countValue fits ih
  | case4 first rest base len hs hp inside ih
  | case5 first rest omitted ih =>
    obtain ⟨member,more⟩ := ih hit
    exact ⟨List.mem_cons_of_mem _ member,more⟩

theorem Heap.prefix_resolves {env : Environment} {memory : ByteArray} {heap : Heap}
    {start width : Nat} {segment : Segment} {off count : Nat}
    (valid : heap.Holds env memory)
    (hit : fixedPrefix start width heap.segments = some (segment,off,count)) :
    (sliced segment.value off (numeral count) segment.size).Resolves env memory start count := by
  obtain ⟨member,base,len,hbase,hlen,location,covered,positive,small,envelope⟩ := fixedPrefix_valid hit
  obtain ⟨p,n,hp,hn,known⟩ := valid segment member
  obtain ⟨pv,hpv,pnat⟩ := constant_sound (env := env.words) hbase
  have psame : p = pv := Option.some.inj (hp.symm.trans hpv)
  have countBound : count < UInt256.size := by omega
  have countNat : (UInt256.ofNat count).toNat = count := Nat.mod_eq_of_lt countBound
  have check : within off (numeral count) segment.size = true := by
    simp only [within,Bool.or_eq_true]
    right
    change decide (off+(bounds (numeral count)).hi ≤ (bounds segment.size).lo) = true
    rw [numeral_bounds countBound,constant_bounds hlen]
    rw [decide_eq_true_eq]
    exact covered
  have result := sliced_resolves (env := env) (n := UInt256.ofNat count) (by rfl) hn check known
  simpa only [countNat,psame,pnat,location] using result

theorem symbolicPrefix_valid {start : Expr} {width : Nat} {segments : List Segment}
    {segment : Segment} {off count : Nat}
    (hit : symbolicPrefix start width segments = some (segment,off,count)) :
    segment ∈ segments ∧ distance segment.start start = some off ∧
      off+count ≤ (bounds segment.size).lo ∧ 0 < count ∧ count ≤ width ∧
      (bounds start).hi+count < UInt256.size := by
  fun_induction symbolicPrefix start width segments with
  | case1 => simp at hit
  | case2 first rest delta hd countValue accepted =>
    simp only [Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    simp only [Bool.and_eq_true,decide_eq_true_eq] at accepted
    refine ⟨List.mem_cons_self,hd,?_,?_,?_,?_⟩ <;> omega
  | case3 first rest delta hd countValue rejected ih
  | case4 first rest hd ih =>
    obtain ⟨member,more⟩ := ih hit
    exact ⟨List.mem_cons_of_mem _ member,more⟩

theorem Heap.symbolicPrefix_resolves {env : Environment} {memory : ByteArray} {heap : Heap}
    {start : Expr} {width : Nat} {p : UInt256} {segment : Segment} {off count : Nat}
    (valid : heap.Holds env memory) (hp : start.eval env.words = some p)
    (hit : symbolicPrefix start width heap.segments = some (segment,off,count)) :
    (sliced segment.value off (numeral count) segment.size).Resolves env memory p.toNat count := by
  obtain ⟨member,dist,covered,positive,small,envelope⟩ := symbolicPrefix_valid hit
  obtain ⟨base,n,hbase,hn,known⟩ := valid segment member
  have location := distance_sound dist hbase hp
  have countBound : count < UInt256.size := by omega
  have countNat : (UInt256.ofNat count).toNat = count := Nat.mod_eq_of_lt countBound
  have check : within off (numeral count) segment.size = true := by
    simp only [within,Bool.or_eq_true]
    right
    change decide (off+(bounds (numeral count)).hi ≤ (bounds segment.size).lo) = true
    rw [numeral_bounds countBound,decide_eq_true_eq]
    exact covered
  have result := sliced_resolves (env := env) (n := UInt256.ofNat count) (by rfl) hn check known
  simpa only [countNat,← location] using result

/-- Every successful result of the actual recursive resolver denotes the
    requested concrete memory window. This covers direct dynamic regions,
    concatenation of symbolic-base prefixes with a symbolic residual, and a fully
    resolved upper-envelope fallback. Fuel exhaustion only rejects a query.

    `Heap.Holds` is the remaining frontend obligation: CFG transfers and
    snapshot/capture lifetime management must establish this invariant. The
    theorem does not assume that a proposed value or an unchecked Boolean
    guard is correct, and it does not claim a proof of the printed program. -/
theorem Heap.resolve_sound {env : Environment} {memory : ByteArray} {heap : Heap}
    (valid : heap.Holds env memory) (fuel : Nat) {start size : Expr} {p n : UInt256} {value : Value}
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    (hit : heap.resolve start size fuel = some value) :
    value.Resolves env memory p.toNat n.toNat := by
  induction fuel generalizing start size p n value with
  | zero =>
    by_cases empty : size = numeral 0
    · have nv : n = UInt256.ofNat 0 := by simpa [empty,numeral,Expr.eval] using hn.symm
      have vv : value = .empty := by simpa [Heap.resolve,empty] using hit.symm
      subst n
      subst value
      exact Value.empty_resolves env memory p.toNat
    · simp [Heap.resolve,empty] at hit
  | succ remaining ih =>
    by_cases empty : size = numeral 0
    · have nv : n = UInt256.ofNat 0 := by simpa [empty,numeral,Expr.eval] using hn.symm
      have vv : value = .empty := by simpa [Heap.resolve,empty] using hit.symm
      subst n
      subst value
      exact Value.empty_resolves env memory p.toNat
    · cases covered : cover start size heap.segments with
      | some pair =>
        rcases pair with ⟨segment,off⟩
        have vv : value = sliced segment.value off size segment.size := by
          simpa [Heap.resolve,empty,covered] using hit.symm
        rw [vv]
        exact Heap.cover_resolves valid hp hn covered
      | none =>
        let combined : Option Value := do
          let (s,off,count) ← symbolicPrefix start (bounds size).lo heap.segments
          let remainder ← dropPrefix size count
          let next ← advance start count
          let first := sliced s.value off (numeral count) s.size
          let rest ← heap.resolve next remainder remaining
          return Value.concat first rest
        have combineSound (result : Value) (got : combined = some result) :
            result.Resolves env memory p.toNat n.toNat := by
          cases hf : symbolicPrefix start (bounds size).lo heap.segments with
          | none => simp [combined,hf] at got
          | some triple =>
            rcases triple with ⟨segment,off,count⟩
            cases hd : dropPrefix size count with
            | none => simp [combined,hf,hd] at got
            | some remainder =>
              cases ha : advance start count with
              | none => simp [combined,hf,hd,ha] at got
              | some next =>
                cases hr : heap.resolve next remainder remaining with
                | none => simp [combined,hf,hd,ha,hr] at got
                | some tail =>
                  have shape : result = .concat (sliced segment.value off (numeral count) segment.size) tail := by
                    simpa [combined,hf,hd,ha,hr] using got.symm
                  rw [shape]
                  obtain ⟨rest,hrest,restNat,withinSize⟩ := dropPrefix_sound hd hn
                  obtain ⟨nextValue,nextEval,nextNat⟩ := advance_sound ha hp
                  have first := Heap.symbolicPrefix_resolves valid hp hf
                  have second := ih nextEval hrest hr
                  rw [nextNat,restNat] at second
                  have result := Value.concat_resolves first second
                  have total : count+(n.toNat-count) = n.toNat := by omega
                  simpa only [total] using result
        rw [Heap.resolve] at hit
        simp only [beq_iff_eq,ite_eq_right empty,covered] at hit
        change (do
          if let some result := combined then return result
          guard (constant size).isNone
          let full ← heap.resolve start (numeral (bounds size).hi) remaining
          return .slice full (numeral 0) size) = some value at hit
        cases hc : combined with
        | some result =>
          have shape : value = result := by simpa [hc] using hit.symm
          rw [shape]
          exact combineSound result hc
        | none =>
          cases hs : constant size with
          | some fixed => simp [hc,hs,guard,failure] at hit
          | none =>
            cases hf : heap.resolve start (numeral (bounds size).hi) remaining with
            | none => simp [hc,hs,hf,guard] at hit
            | some full =>
              have shape : value = .slice full (numeral 0) size := by
                simpa [hc,hs,hf,guard] using hit.symm
              rw [shape]
              have highSmall := bounds_bounded size
              have highNat : (UInt256.ofNat (bounds size).hi).toNat = (bounds size).hi :=
                Nat.mod_eq_of_lt highSmall
              have whole := ih hp (n := UInt256.ofNat (bounds size).hi) (by rfl) hf
              rw [highNat] at whole
              obtain ⟨sequence,computed,length,contents⟩ := whole
              refine ⟨sequence.slice 0 n.toNat,?_,rfl,?_⟩
              · simp [Value.eval,numeral,Expr.eval,computed,hn]
                rfl
              · have inside := bounds_sound env.words size hn
                apply Sequence.inMemory_slice (p := 0) contents
                change (bounds size).lo ≤ n.toNat ∧ n.toNat ≤ (bounds size).hi at inside
                omega

end Decompiler.MemoryBytes
