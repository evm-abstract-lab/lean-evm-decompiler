import EvmSemantics.Data.UInt256

namespace Decompiler.MemoryRange
open EvmSemantics

/-- Closed unsigned bounds. `lo > hi` represents an impossible state. Bounds
    describe word values, while byte-window ends below are ordinary naturals:
    memory does not wrap merely because its address was computed by EVM ADD. -/
structure Range where
  lo : Nat
  hi : Nat
  deriving BEq, DecidableEq, Hashable, Repr

namespace Range

def top : Range := ⟨0, UInt256.size - 1⟩
instance : Inhabited Range := ⟨top⟩
def exact (n : Nat) : Range := ⟨n,n⟩
def boolean : Range := ⟨0,1⟩
def contains (r : Range) (n : Nat) : Prop := r.lo ≤ n ∧ n ≤ r.hi
def holds (r : Range) (w : UInt256) : Prop := r.contains w.toNat
def accepts (r : Range) (n : Nat) : Bool := r.lo ≤ n && n ≤ r.hi
def isEmpty (r : Range) : Bool := r.hi < r.lo
def subset (a b : Range) : Bool := b.lo ≤ a.lo && a.hi ≤ b.hi
def join (a b : Range) : Range := ⟨min a.lo b.lo, max a.hi b.hi⟩
def meet (a b : Range) : Range := ⟨max a.lo b.lo, min a.hi b.hi⟩

/-- A non-wrapping ADD preserves both bounds. A possible wrap forgets the
    range rather than treating machine words as unbounded integers. -/
def add (a b : Range) : Range :=
  if a.hi + b.hi < UInt256.size then ⟨a.lo+b.lo,a.hi+b.hi⟩ else top

def sub (a b : Range) : Range :=
  if b.hi ≤ a.lo then ⟨a.lo-b.hi,a.hi-b.lo⟩ else top

def mul (a b : Range) : Range :=
  if a.hi * b.hi < UInt256.size then ⟨a.lo*b.lo,a.hi*b.hi⟩ else top

/-- Division uses the EVM zero-divisor result. A range containing both zero
    and positive divisors can still retain the numerator's upper bound. -/
def div (a b : Range) : Range :=
  if b.hi == 0 then exact 0
  else if 0 < b.lo then ⟨a.lo / b.hi, a.hi / b.lo⟩
  else ⟨0,a.hi⟩

/-- A low-bit mask preserves an already bounded value. In particular, a
    positive length below 32 stays positive after AND 31. Forgetting that
    lower bound invents a zero-remainder branch on short byte sequences. -/
def lowMask (n : Nat) : Bool := n+1 == 2^((n+1).log2)

def land (a b : Range) : Range :=
  if b.lo == b.hi && lowMask b.hi && a.hi ≤ b.hi then a
  else if a.lo == a.hi && lowMask a.hi && b.hi ≤ a.hi then b
  else ⟨0,min a.hi b.hi⟩

def lt (a b : Range) : Range :=
  if a.hi < b.lo then exact 1 else if b.hi ≤ a.lo then exact 0 else boolean

def le (a b : Range) : Range :=
  if a.hi ≤ b.lo then exact 1 else if b.hi < a.lo then exact 0 else boolean

def eq (a b : Range) : Range :=
  if a.hi < b.lo || b.hi < a.lo then exact 0
  else if a.lo == a.hi && b.lo == b.hi && a.lo == b.lo then exact 1 else boolean

def isZero (a : Range) : Range :=
  if 0 < a.lo then exact 0 else if a.hi == 0 then exact 1 else boolean

/-- Assume the comparison of the represented values is true. The caller
    keeps the relation attached to those exact definitions, not every value
    with the same interval. Empty intersections denote unreachable edges. -/
def refineLt (a b : Range) : Range × Range :=
  (⟨a.lo,min a.hi (b.hi-1)⟩, ⟨max b.lo (a.lo+1),b.hi⟩)

def refineLe (a b : Range) : Range × Range :=
  (⟨a.lo,min a.hi b.hi⟩, ⟨max b.lo a.lo,b.hi⟩)

/-- The assertion covers every start address in each interval. It is safe
    for fixed fields and dynamically addressed writes, including partial
    overlap; it is not merely an inequality between their start addresses. -/
def disjoint (a : Range) (width : Nat) (b : Range) (size : Nat) : Bool :=
  width == 0 || size == 0 || a.hi+width ≤ b.lo || b.hi+size ≤ a.lo

def lowerThreshold : List Nat → Nat → Nat
  | [], _ => 0
  | t::ts, n => if t ≤ n then max t (lowerThreshold ts n) else lowerThreshold ts n

def upperThreshold : List Nat → Nat → Nat
  | [], n => max (UInt256.size-1) n
  | t::ts, n => if n ≤ t then min t (upperThreshold ts n) else upperThreshold ts n

/-- Widen only the changing side. Caller-supplied thresholds are landmarks,
    never assumed facts: the result still includes both incoming ranges. -/
def widen (thresholds : List Nat) (old next : Range) : Range :=
  let both := old.join next
  ⟨if both.lo < old.lo then lowerThreshold thresholds both.lo else old.lo,
   if old.hi < both.hi then upperThreshold thresholds both.hi else old.hi⟩

@[simp] theorem accepts_iff (r : Range) (n : Nat) : r.accepts n = true ↔ r.contains n := by
  simp [accepts,contains]

theorem top_contains (n : Nat) (h : n < UInt256.size) : top.contains n := by
  simp only [top,contains]
  omega

theorem top_holds (w : UInt256) : top.holds w := top_contains w.toNat w.val.isLt

@[simp] theorem exact_contains (n : Nat) : (exact n).contains n := by simp [exact,contains]

theorem subset_sound {a b : Range} (h : a.subset b = true) {n : Nat}
    (inside : a.contains n) : b.contains n := by
  simp only [subset,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [contains] at *
  omega

theorem join_left {a b : Range} {n : Nat} (h : a.contains n) : (a.join b).contains n := by
  simp only [join,contains] at *
  omega

theorem join_right {a b : Range} {n : Nat} (h : b.contains n) : (a.join b).contains n := by
  simp only [join,contains] at *
  omega

theorem meet_sound {a b : Range} {n : Nat} (ha : a.contains n) (hb : b.contains n) :
    (a.meet b).contains n := by
  simp only [meet,contains] at *
  omega

theorem empty_impossible {a : Range} (h : a.isEmpty = true) {n : Nat} : ¬ a.contains n := by
  simp only [isEmpty,decide_eq_true_eq,contains] at *
  omega

theorem add_sound {a b : Range} {x y : UInt256} (hx : a.holds x) (hy : b.holds y) :
    (a.add b).holds (UInt256.add x y) := by
  unfold add
  split
  · rename_i fits
    simp only [holds,contains] at hx hy
    change a.lo+b.lo ≤ (x.toNat+y.toNat) % UInt256.size ∧
      (x.toNat+y.toNat) % UInt256.size ≤ a.hi+b.hi
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact top_holds _

theorem sub_sound {a b : Range} {x y : UInt256} (hx : a.holds x) (hy : b.holds y) :
    (a.sub b).holds (UInt256.sub x y) := by
  unfold sub
  split
  · rename_i fits
    simp only [holds,contains] at hx hy
    have le : y.val ≤ x.val := show y.toNat ≤ x.toNat by omega
    have eq : (UInt256.sub x y).toNat = x.toNat-y.toNat := Fin.sub_val_of_le le
    simp only [holds,contains,eq]
    omega
  · exact top_holds _

theorem mul_sound {a b : Range} {x y : UInt256} (hx : a.holds x) (hy : b.holds y) :
    (a.mul b).holds (UInt256.mul x y) := by
  unfold mul
  split
  · rename_i fits
    simp only [holds,contains] at hx hy
    have lower := Nat.mul_le_mul hx.1 hy.1
    have upper := Nat.mul_le_mul hx.2 hy.2
    change a.lo*b.lo ≤ (x.toNat*y.toNat) % UInt256.size ∧
      (x.toNat*y.toNat) % UInt256.size ≤ a.hi*b.hi
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt upper fits)]
    exact ⟨lower,upper⟩
  · exact top_holds _

private theorem div_value (x y : UInt256) : (UInt256.div x y).toNat = x.toNat/y.toNat := by
  unfold UInt256.div
  split
  · rename_i zero
    simp [UInt256.toNat,zero]
  · rfl

theorem div_sound {a b : Range} {x y : UInt256} (hx : a.holds x) (hy : b.holds y) :
    (a.div b).holds (UInt256.div x y) := by
  simp only [holds,contains] at hx hy
  unfold div
  split
  · rename_i zero
    have z : b.hi = 0 := by simpa using zero
    have yz : y.toNat = 0 := by omega
    simp only [holds,contains,exact,div_value,yz,Nat.div_zero]
    omega
  · split
    · rename_i positive
      simp only [holds,contains,div_value]
      exact ⟨Nat.div_le_div hx.1 hy.2 (by omega), Nat.div_le_div hx.2 hy.1 (by omega)⟩
    · simp only [holds,contains,div_value]
      exact ⟨Nat.zero_le _,Nat.le_trans (Nat.div_le_self ..) hx.2⟩

theorem and_lowMask {x mask : Nat} (small : x ≤ mask) (checked : lowMask mask = true) :
    x &&& mask = x := by
  have power : mask+1 = 2^((mask+1).log2) := by simpa [lowMask] using checked
  have shape : mask = 2^((mask+1).log2)-1 := by omega
  rw [shape]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)

theorem land_sound {a b : Range} {x y : UInt256} (hx : a.holds x) (hy : b.holds y) :
    (a.land b).holds (UInt256.land x y) := by
  unfold land
  split
  · rename_i checked
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
    have same : y.toNat = b.hi := by
      have := hy
      simp only [holds,contains] at this
      omega
    have masked : x.toNat &&& y.toNat = x.toNat := by
      rw [same]
      exact and_lowMask (Nat.le_trans hx.2 checked.2) checked.1.2
    change a.lo ≤ (x.toNat &&& y.toNat)%UInt256.size ∧
      (x.toNat &&& y.toNat)%UInt256.size ≤ a.hi
    have small : x.toNat < UInt256.size := x.val.isLt
    rw [masked,Nat.mod_eq_of_lt small]
    exact hx
  · split
    · rename_i checked
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
      have same : x.toNat = a.hi := by
        have := hx
        simp only [holds,contains] at this
        omega
      have masked : x.toNat &&& y.toNat = y.toNat := by
        rw [Nat.and_comm,same]
        exact and_lowMask (Nat.le_trans hy.2 checked.2) checked.1.2
      change b.lo ≤ (x.toNat &&& y.toNat)%UInt256.size ∧
        (x.toNat &&& y.toNat)%UInt256.size ≤ b.hi
      have small : y.toNat < UInt256.size := y.val.isLt
      rw [masked,Nat.mod_eq_of_lt small]
      exact hy
    ·
      simp only [holds,contains] at hx hy
      have left : x.toNat &&& y.toNat ≤ x.toNat := Nat.and_le_left
      have right : x.toNat &&& y.toNat ≤ y.toNat := Nat.and_le_right
      have rem := Nat.mod_le (x.toNat &&& y.toNat) UInt256.size
      change 0 ≤ (x.toNat &&& y.toNat) % UInt256.size ∧
        (x.toNat &&& y.toNat) % UInt256.size ≤ min a.hi b.hi
      omega

theorem byte_sound (index value : UInt256) :
    (⟨0,255⟩ : Range).holds (UInt256.byteAt index value) := by
  unfold UInt256.byteAt
  split
  · change 0 ≤ 0 ∧ 0 ≤ 255
    omega
  · have bits : value.toNat >>> (8*(31-index.toNat)) &&& 255 ≤ 255 := Nat.and_le_right
    have rem := Nat.mod_le (value.toNat >>> (8*(31-index.toNat)) &&& 255) UInt256.size
    change 0 ≤ (value.toNat >>> (8*(31-index.toNat)) &&& 255) % UInt256.size ∧
      (value.toNat >>> (8*(31-index.toNat)) &&& 255) % UInt256.size ≤ 255
    omega

theorem leadingZeros_sound (value : UInt256) :
    (⟨0,256⟩ : Range).holds (UInt256.clz value) := by
  unfold UInt256.clz
  split
  · change 0 ≤ 256 ∧ 256 ≤ 256
    omega
  · have small : 255-Nat.log2 value.toNat ≤ 256 := by omega
    have rem := Nat.mod_le (255-Nat.log2 value.toNat) UInt256.size
    change 0 ≤ (255-Nat.log2 value.toNat) % UInt256.size ∧
      (255-Nat.log2 value.toNat) % UInt256.size ≤ 256
    omega

theorem signedLt_sound (x y : UInt256) : boolean.holds (UInt256.slt x y) := by
  unfold UInt256.slt
  split
  · change 0 ≤ 1 ∧ 1 ≤ 1
    omega
  · change 0 ≤ 0 ∧ 0 ≤ 1
    omega

theorem signedGt_sound (x y : UInt256) : boolean.holds (UInt256.sgt x y) := by
  unfold UInt256.sgt
  split
  · change 0 ≤ 1 ∧ 1 ≤ 1
    omega
  · change 0 ≤ 0 ∧ 0 ≤ 1
    omega

theorem lt_contains {a b : Range} {x y : Nat} (hx : a.contains x) (hy : b.contains y) :
    (a.lt b).contains (if x < y then 1 else 0) := by
  simp only [contains] at hx hy
  by_cases actual : x < y <;> by_cases yes : a.hi < b.lo <;>
    by_cases no : b.hi ≤ a.lo <;>
    simp only [lt,actual,yes,no,ite_true,ite_false,exact,boolean,contains] <;> omega

theorem le_contains {a b : Range} {x y : Nat} (hx : a.contains x) (hy : b.contains y) :
    (a.le b).contains (if x ≤ y then 1 else 0) := by
  simp only [contains] at hx hy
  by_cases actual : x ≤ y <;> by_cases yes : a.hi ≤ b.lo <;>
    by_cases no : b.hi < a.lo <;>
    simp only [le,actual,yes,no,ite_true,ite_false,exact,boolean,contains] <;> omega

theorem eq_contains {a b : Range} {x y : Nat} (hx : a.contains x) (hy : b.contains y) :
    (a.eq b).contains (if x = y then 1 else 0) := by
  simp only [contains] at hx hy
  by_cases apart : a.hi < b.lo ∨ b.hi < a.lo
  · have test : (a.hi < b.lo || b.hi < a.lo) = true := by simpa using apart
    have different : x ≠ y := by omega
    simp [eq,test,different,exact,contains]
  · have test : (a.hi < b.lo || b.hi < a.lo) = false := by simpa using apart
    by_cases same : a.lo = a.hi ∧ b.lo = b.hi ∧ a.lo = b.lo
    · have one : (a.lo == a.hi && b.lo == b.hi && a.lo == b.lo) = true := by simpa [Bool.and_eq_true,and_assoc] using same
      have equal : x = y := by omega
      simp [eq,test,one,equal,exact,contains]
    · have many : (a.lo == a.hi && b.lo == b.hi && a.lo == b.lo) = false := by
        simpa [Bool.and_eq_true,and_assoc] using same
      by_cases actual : x = y <;> simp [eq,test,many,actual,boolean,contains]

theorem isZero_contains {a : Range} {x : Nat} (hx : a.contains x) :
    a.isZero.contains (if x = 0 then 1 else 0) := by
  simp only [contains] at hx
  by_cases actual : x = 0 <;> by_cases nonzero : 0 < a.lo <;> by_cases zero : a.hi = 0 <;>
    simp only [isZero,actual,nonzero,zero,beq_iff_eq,ite_true,ite_false,exact,boolean,contains] <;> omega

private theorem toNat_one : (UInt256.ofNat 1).toNat = 1 := rfl
private theorem toNat_zero : (UInt256.ofNat 0).toNat = 0 := rfl

theorem lt_sound {a b : Range} {x y : UInt256} (hx : a.holds x) (hy : b.holds y) :
    (a.lt b).holds (UInt256.lt x y) := by
  have h := lt_contains hx hy
  unfold holds UInt256.lt
  split <;> simpa only [*,ite_true,ite_false,toNat_one,toNat_zero] using h

theorem eq_sound {a b : Range} {x y : UInt256} (hx : a.holds x) (hy : b.holds y) :
    (a.eq b).holds (UInt256.eq x y) := by
  have h := eq_contains hx hy
  unfold holds UInt256.eq
  split <;> simpa only [*,ite_true,ite_false,toNat_one,toNat_zero] using h

theorem isZero_sound {a : Range} {x : UInt256} (hx : a.holds x) :
    a.isZero.holds (UInt256.isZero x) := by
  have h := isZero_contains hx
  unfold holds UInt256.isZero
  split <;> simpa only [*,ite_true,ite_false,toNat_one,toNat_zero] using h

theorem refineLt_sound {a b : Range} {x y : Nat} (hx : a.contains x) (hy : b.contains y)
    (less : x < y) : (refineLt a b).1.contains x ∧ (refineLt a b).2.contains y := by
  simp only [refineLt,contains] at *
  omega

theorem refineLe_sound {a b : Range} {x y : Nat} (hx : a.contains x) (hy : b.contains y)
    (less : x ≤ y) : (refineLe a b).1.contains x ∧ (refineLe a b).2.contains y := by
  simp only [refineLe,contains] at *
  omega

/-- A successful separation test preserves every byte in either nonempty
    window. The concrete memory proof can use this result independently of
    the abstract execution schedule or the precision of other addresses. -/
theorem disjoint_sound {a b : Range} {width size x y : Nat}
    (ok : a.disjoint width b size = true) (hx : a.contains x) (hy : b.contains y) :
    width = 0 ∨ size = 0 ∨ x+width ≤ y ∨ y+size ≤ x := by
  simp only [disjoint,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,contains] at *
  omega

private theorem lower_le (ts : List Nat) (n : Nat) : lowerThreshold ts n ≤ n := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih => simp only [lowerThreshold]; split <;> omega

private theorem le_upper (ts : List Nat) (n : Nat) : n ≤ upperThreshold ts n := by
  induction ts with
  | nil => simp only [upperThreshold]; omega
  | cons t ts ih => simp only [upperThreshold]; split <;> omega

theorem widen_contains {a b : Range} {n : Nat} (ts : List Nat)
    (h : a.contains n ∨ b.contains n) : (widen ts a b).contains n := by
  have inside : (a.join b).contains n := h.elim join_left join_right
  have lower := lower_le ts (a.join b).lo
  have upper := le_upper ts (a.join b).hi
  simp only [widen,contains,join] at *
  by_cases low : min a.lo b.lo < a.lo <;> by_cases high : a.hi < max a.hi b.hi <;>
    simp only [low,high,ite_true,ite_false] <;> omega

end Range

/-- Rounding used by a 32-byte-word allocator. This is an arithmetic helper,
    independent of bytecode PCs, selectors, contract names or storage slots. -/
def roundUp32 (n : Nat) : Nat := ((n+31)/32)*32

theorem roundUp32_bounds {n : Nat} (bound : n ≤ 2^255-1) :
    n ≤ roundUp32 n ∧ roundUp32 n ≤ 2^255 := by
  have remainder := Nat.mod_lt (n+31) (by decide : 0 < 32)
  have split := Nat.mod_add_div (n+31) 32
  have divided : (n+31)/32 ≤ (2^255-1+31)/32 := Nat.div_le_div_right (by omega)
  have upper := Nat.mul_le_mul_right 32 divided
  have limit : ((2^255-1+31)/32)*32 = 2^255 := by decide
  dsimp only [roundUp32]
  rw [limit] at upper
  constructor
  · omega
  · exact upper

/-- The machine-word expression used to reserve a length header followed by
    a rounded byte payload. The theorem below checks all intervening wraps. -/
def allocation32 (base length : UInt256) : UInt256 :=
  UInt256.add (UInt256.add base (UInt256.ofNat 32))
    (UInt256.mul (UInt256.div (UInt256.add length (UInt256.ofNat 31)) (UInt256.ofNat 32))
      (UInt256.ofNat 32))

private theorem word32 : (UInt256.ofNat 32).toNat = 32 := rfl
private theorem word2 : (UInt256.ofNat 2).toNat = 2 := rfl

theorem rounded_word_value (length : UInt256) (bound : length.toNat ≤ 2^255-1) :
    (UInt256.mul (UInt256.div (UInt256.add length (UInt256.ofNat 31)) (UInt256.ofNat 32))
      (UInt256.ofNat 32)).toNat = roundUp32 length.toNat := by
  have room : (2^255-1)+31 < UInt256.size := by decide
  have sum : (UInt256.add length (UInt256.ofNat 31)).toNat = length.toNat+31 := by
    change (length.toNat+31) % UInt256.size = length.toNat+31
    exact Nat.mod_eq_of_lt (by omega)
  have upper := (roundUp32_bounds bound).2
  have halfRoom : 2^255 < UInt256.size := by decide
  change ((UInt256.div (UInt256.add length (UInt256.ofNat 31)) (UInt256.ofNat 32)).toNat *
    (UInt256.ofNat 32).toNat) % UInt256.size = roundUp32 length.toNat
  rw [Range.div_value,sum,word32]
  change roundUp32 length.toNat % UInt256.size = roundUp32 length.toNat
  exact Nat.mod_eq_of_lt (by omega)

/-- Under these explicit unsigned bounds, none of the allocator's ADD, DIV
    or MUL operations wraps. In particular, no initial-state or Solidity
    storage-layout invariant is smuggled into the arithmetic claim. -/
theorem allocation32_value (base length : UInt256)
    (baseBound : base.toNat ≤ 2^255-33) (lengthBound : length.toNat ≤ 2^255-1) :
    (allocation32 base length).toNat = base.toNat+32+roundUp32 length.toNat := by
  have upper := (roundUp32_bounds lengthBound).2
  have modulus : UInt256.size = 2^255+2^255 := by decide
  have halfLarge : 33 ≤ 2^255 := by decide
  have room : base.toNat+32+roundUp32 length.toNat < UInt256.size := by omega
  have header : (UInt256.add base (UInt256.ofNat 32)).toNat = base.toNat+32 := by
    change (base.toNat+32) % UInt256.size = base.toNat+32
    exact Nat.mod_eq_of_lt (by omega)
  change ((UInt256.add base (UInt256.ofNat 32)).toNat +
    (UInt256.mul (UInt256.div (UInt256.add length (UInt256.ofNat 31)) (UInt256.ofNat 32))
      (UInt256.ofNat 32)).toNat) % UInt256.size = _
  rw [header,rounded_word_value length lengthBound,Nat.mod_eq_of_lt room]

theorem allocation32_bounds (base length : UInt256)
    (baseBound : base.toNat ≤ 2^255-33) (lengthBound : length.toNat ≤ 2^255-1) :
    base.toNat+32 ≤ (allocation32 base length).toNat ∧
      (allocation32 base length).toNat ≤ base.toNat+32+2^255 := by
  rw [allocation32_value base length baseBound lengthBound]
  have upper := (roundUp32_bounds lengthBound).2
  omega

theorem div2_length_bound (encoded : UInt256) :
    (UInt256.div encoded (UInt256.ofNat 2)).toNat ≤ 2^255-1 := by
  rw [Range.div_value,word2]
  have wordBound : encoded.toNat ≤ UInt256.size-1 := by
    have small : encoded.toNat < UInt256.size := encoded.val.isLt
    omega
  have divided := Nat.div_le_div_right (c := 2) wordBound
  have limit : (UInt256.size-1)/2 = 2^255-1 := by decide
  simpa only [limit] using divided

/-- Any write beginning at the allocation end is disjoint from the header,
    regardless of its byte count. This is the precise no-clobber fact needed
    when an ABI encoder writes after a dynamically sized object. -/
theorem allocation32_header_disjoint (base encoded : UInt256)
    (baseBound : base.toNat ≤ 2^255-33) (writeSize : Nat) :
    (Range.exact base.toNat).disjoint 32
      (Range.exact (allocation32 base (UInt256.div encoded (UInt256.ofNat 2))).toNat) writeSize = true := by
  have h := (allocation32_bounds base _ baseBound (div2_length_bound encoded)).1
  simp [Range.disjoint,Range.exact,h]

end Decompiler.MemoryRange
