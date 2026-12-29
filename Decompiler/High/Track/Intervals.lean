import Decompiler.High.Track.Values
import Decompiler.Memory.Range

/-!
Propagate closed word bounds through successful binary expressions.
The word transfer functions check for overflow before retaining endpoints.
-/
namespace Decompiler.High.Track.Fact
open EvmLang EvmLang.High EvmSemantics Simplify MemoryRange
open private two from Decompiler.High.Track.Values

private def bounds (i : Info) : Range :=
  match i.interval? with
  | some (lo,hi) => ⟨lo,min hi Range.top.hi⟩
  | none => Range.top

private theorem bounds_hold {i : Info} {v : Scalar} (typed : i.isUnsigned)
    (h : i.matches v) : ∃ w, v = .uint w ∧ (bounds i).holds w := by
  unfold bounds
  cases known : i.interval? with
  | none =>
    obtain ⟨w,rfl⟩ := Info.uint typed h
    exact ⟨w,rfl,Range.top_holds w⟩
  | some p =>
    obtain ⟨w,rfl,lo,hi⟩ := Info.interval h known
    exact ⟨w,rfl,lo,Nat.le_min.mpr ⟨hi,(Range.top_holds w).2⟩⟩

/-- No endpoint is shifted by an unchecked count. A left shift can lose
    high bits, so retain its lower bound only if the upper end fits. -/
private def shiftLeft (u v : Range) : Range :=
  if 256 ≤ v.lo then Range.exact 0
  else if v.hi < 256 then
    let hi := u.hi <<< v.hi
    if hi < UInt256.size then ⟨u.lo <<< v.lo,hi⟩ else Range.top
  else Range.top

private theorem left_mono {a b m n : Nat} (value : a ≤ b) (count : m ≤ n) :
    a <<< m ≤ b <<< n := by
  simp only [Nat.shiftLeft_eq]
  exact Nat.mul_le_mul value (Nat.pow_le_pow_right (by decide) count)

private theorem shiftLeft_sound {u v : Range} {x y} (hx : u.holds x) (hy : v.holds y) :
    (shiftLeft u v).holds (x.shiftLeft y) := by
  unfold shiftLeft
  split
  · rename_i large
    rw [UInt256.shiftLeft,ite_eq_left (Nat.le_trans large hy.1)]
    exact Range.exact_contains 0
  split
  · rename_i small
    dsimp only
    split
    · rename_i fits
      have hi := left_mono hx.2 hy.2
      have eq : (x.shiftLeft y).toNat = x.toNat <<< y.toNat := by
        rw [UInt256.shiftLeft,ite_eq_right (Nat.not_le.mpr (Nat.lt_of_le_of_lt hy.2 small))]
        exact (Nat.mod_mod ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi fits))
      unfold Range.holds
      rw [eq]
      exact ⟨left_mono hx.1 hy.1,hi⟩
    · exact Range.top_holds _
  · exact Range.top_holds _

/-- Logical right shift is decreasing in the count. Every count at or
    above 256 has the same result as shifting a word by 256. -/
private def shiftRight (u v : Range) : Range :=
  ⟨u.lo >>> min v.hi 256,u.hi >>> min v.lo 256⟩

private theorem right_mono {a b m n : Nat} (value : a ≤ b) (count : m ≤ n) :
    a >>> min n 256 ≤ b >>> min m 256 := by
  simp only [Nat.shiftRight_eq_div_pow]
  have order : 2 ^ min m 256 ≤ 2 ^ min n 256 := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.div_le_div value order (Nat.ne_of_gt (Nat.pow_pos (by decide)))

private theorem shiftRight_sound {u v : Range} {x y} (hx : u.holds x) (hy : v.holds y) :
    (shiftRight u v).holds (x.shiftRight y) := by
  have eq : (x.shiftRight y).toNat = x.toNat >>> min y.toNat 256 := by
    rw [UInt256.shiftRight]
    split
    · rename_i large
      rw [Nat.min_eq_right large,Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (show x.toNat < 2^256 from x.val.isLt)]
      rfl
    · rename_i small
      rw [Nat.min_eq_left (by omega : y.toNat ≤ 256)]
      change (x.val >>> y.val).val = _
      rw [Fin.shiftRight_val]
      rfl
  unfold Range.holds
  rw [eq]
  exact ⟨right_mono hx.1 hy.2,right_mono hx.2 hy.1⟩

@[inline] private def via {q a b op} (l : Fact q a) (r : Fact q b)
    (typed : l.info.isUnsigned ∧ r.info.isUnsigned) (transfer : Range → Range → Range)
    (law : ∀ {u v : Range} {x y}, u.holds x → v.holds y →
      ∃ w, oneValue op [] [.uint x,.uint y] = some (.uint w) ∧ (transfer u v).holds w) :
    Option (Fact q (.apply op [] [a,b])) :=
  let out := transfer (bounds l.info) (bounds r.info)
  if out == Range.top then none
  else some ⟨.bounded out.lo out.hi,by
    intro m env value pre hit
    obtain ⟨i,j,left,right,result⟩ := two hit
    obtain ⟨x,rfl,hx⟩ := bounds_hold typed.1 (l.sound pre left)
    obtain ⟨y,rfl,hy⟩ := bounds_hold typed.2 (r.sound pre right)
    obtain ⟨w,eq,inside⟩ := law hx hy
    exact ⟨w,Option.some.inj (result.symm.trans eq),inside⟩⟩

/-- A mask or a shift can narrow an unsigned word with only one bounded
    operand. Skip all endpoint arithmetic when neither side is bounded. -/
private def useful (op : String) : Info → Info → Bool
  | .unsigned,.unsigned => false
  | .unsigned,_ | _,.unsigned => op == "&" || op == ">>" || op == "<<"
  | _,_ => true

/-- After exact folding misses, retain only informative inclusive bounds. -/
def interval? {q a b} (op : String) (l : Fact q a) (r : Fact q b) :
    Option (Fact q (.apply op [] [a,b])) :=
  if typed : l.info.isUnsigned ∧ r.info.isUnsigned then
    if !useful op l.info r.info then none else
    match op with
    | "+" => via l r typed Range.add (fun hx hy => ⟨_,rfl,Range.add_sound hx hy⟩)
    | "*" => via l r typed Range.mul (fun hx hy => ⟨_,rfl,Range.mul_sound hx hy⟩)
    | "-" => via l r typed Range.sub (fun hx hy => ⟨_,rfl,Range.sub_sound hx hy⟩)
    | "&" => via l r typed Range.land (fun hx hy => ⟨_,rfl,Range.land_sound hx hy⟩)
    | "<<" => via l r typed shiftLeft (fun hx hy => ⟨_,rfl,shiftLeft_sound hx hy⟩)
    | ">>" => via l r typed shiftRight (fun hx hy => ⟨_,rfl,shiftRight_sound hx hy⟩)
    | _ => none
  else none

end Decompiler.High.Track.Fact
