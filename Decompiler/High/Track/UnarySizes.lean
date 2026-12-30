import Decompiler.High.Track.Values
import Decompiler.Memory.Range

/-!
Propagate storage byte lengths and ABI sizes through successful unary
evaluations. Exact words use the language operations, including wraps.
-/
namespace Decompiler.High.Track.Fact
open EvmLang EvmLang.High EvmSemantics Simplify MemoryRange
open private one from Decompiler.High.Track.Values

/-- Even headers use the low byte. No validity assumption on the encoded length
    is needed, so an even header can also encode a value above 31. -/
theorem storageBytesLength_toNat (x : UInt256) :
    (storageBytesLength x).toNat =
      if x.toNat % 2 = 0 then x.toNat % 256 / 2 else x.toNat / 2 := by
  have mask (k : Nat) : (x.toNat &&& (2^k-1)) % UInt256.size = x.toNat % 2^k := by
    have small : x.toNat < UInt256.size := x.val.isLt
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left small),Nat.and_two_pow_sub_one_eq_mod]
  simp only [storageBytesLength,show (x.land 1).toNat = x.toNat % 2 from mask 1,beq_iff_eq]
  split
  · exact congrArg (· / 2) (show (x.land 255).toNat = x.toNat % 256 from mask 8)
  · rfl

theorem storageBytesLength_le (x : UInt256) : (storageBytesLength x).toNat ≤ x.toNat / 2 := by
  rw [storageBytesLength_toNat]
  split
  · exact Nat.div_le_div_right (Nat.mod_le ..)
  · exact Nat.le_refl _

theorem storageBytesLength_lt (x : UInt256) : (storageBytesLength x).toNat < 2^255 :=
  Nat.lt_of_le_of_lt (storageBytesLength_le x) (Nat.lt_of_le_of_lt (div2_length_bound x) (by decide))

theorem roundUp32_mono {x y : Nat} (h : x ≤ y) : roundUp32 x ≤ roundUp32 y :=
  Nat.mul_le_mul_right 32 (Nat.div_le_div_right (Nat.add_le_add_right h 31))

/-- Rounding commutes with reduction modulo the word size. -/
theorem ceil32Word_mod (x : UInt256) :
    (ceil32Word x).toNat = roundUp32 x.toNat % UInt256.size := by
  change (((31 + x.toNat) % 2^256 / 32) * 32) % 2^256 = ((x.toNat + 31) / 32 * 32) % 2^256
  omega

theorem dynamicByteSize_mod (x : UInt256) :
    (dynamicByteSize x).toNat = (roundUp32 x.toNat + 32) % UInt256.size := by
  change (32 + (ceil32Word x).toNat) % UInt256.size = _
  rw [ceil32Word_mod, Nat.add_comm, Nat.mod_add_mod]

theorem ceil32Word_toNat (x : UInt256) (room : x.toNat + 31 < UInt256.size) :
    (ceil32Word x).toNat = roundUp32 x.toNat := by
  rw [ceil32Word_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) room)

/-- Reserve headroom for adding 31 before division and 32 after rounding. -/
theorem dynamicByteSize_toNat (x : UInt256) (room : x.toNat + 63 < UInt256.size) :
    (dynamicByteSize x).toNat = roundUp32 x.toNat + 32 := by
  rw [dynamicByteSize_mod]
  have rounded : roundUp32 x.toNat ≤ x.toNat + 31 := Nat.div_mul_le_self ..
  exact Nat.mod_eq_of_lt (by omega)

/-- A singleton interval also gives an exact argument, even at a wrap. -/
@[inline] private def exactInput? : (i : Info) →
    Option {x : UInt256 // ∀ {s}, i.matches s → s = .uint x}
  | .word x => some ⟨x,fun h => h⟩
  | .bounded lo hi =>
    if ok : lo = hi ∧ lo < UInt256.size then some ⟨UInt256.mk ⟨lo,ok.2⟩,by
      rintro _ ⟨w,rfl,lower,upper⟩
      exact congrArg Scalar.uint (congrArg UInt256.mk (Fin.ext (show w.toNat = lo by omega)))⟩
    else none
  | _ => none

@[inline] private def exactSize? {q a op} (v : Fact q a) (f : UInt256 → UInt256)
    (eval : ∀ x, oneValue op [] [.uint x] = some (.uint (f x))) :
    Option (Fact q (.apply op [] [a])) := do
  let ⟨x,known⟩ ← exactInput? v.info
  return ⟨.word (f x),by
    intro m env result pre hit
    obtain ⟨i,arg,out⟩ := one hit
    rw [known (v.sound pre arg),eval] at out
    exact (Option.some.inj out).symm⟩

/-- The global bound covers signed inputs too. An unsigned header bound
    also bounds the masked payload, so we can halve its upper endpoint. -/
private def storageBound {q a} (v : Fact q a) : Fact q (.apply "storage.bytes_length" [] [a]) :=
  let limit := match v.info with
    | .bounded _ hi => min (hi / 2) (2^255-1)
    | _ => 2^255-1
  ⟨.bounded 0 limit,by
    intro m env result pre hit
    obtain ⟨i,arg,out⟩ := one hit
    obtain ⟨x,num,rfl⟩ : ∃ x, i.numeric = some x ∧ result = .uint (storageBytesLength x) := by
      cases i <;> first | contradiction | exact ⟨_,rfl,(Option.some.inj out).symm⟩
    refine ⟨_,rfl,Nat.zero_le _,?_⟩
    have cap := Nat.le_sub_one_of_lt (storageBytesLength_lt x)
    have hx := v.sound pre arg
    unfold limit
    cases eq : v.info <;> try exact cap
    rw [eq] at hx
    obtain ⟨w,rfl,_,upper⟩ := hx
    cases num
    exact Nat.le_min.mpr ⟨Nat.le_trans (storageBytesLength_le _) (Nat.div_le_div_right upper),cap⟩⟩

@[inline] private def rounded? {q a op} (v : Fact q a) (extra : Nat) (f : UInt256 → UInt256)
    (eval : ∀ x, oneValue op [] [.uint x] = some (.uint (f x)))
    (value : ∀ x, x.toNat + 31 + extra < UInt256.size → (f x).toNat = roundUp32 x.toNat + extra) :
    Option (Fact q (.apply op [] [a])) :=
  exactSize? v f eval <|> do
    let ⟨(lo,hi),bounds⟩ ← v.info.interval?.attach
    if room : hi + 31 + extra < UInt256.size then
      return ⟨.bounded (roundUp32 lo + extra) (roundUp32 hi + extra),by
        intro m env result pre hit
        obtain ⟨i,arg,out⟩ := one hit
        obtain ⟨x,rfl,lower,upper⟩ := Info.interval (v.sound pre arg) bounds
        refine ⟨f x,Option.some.inj (out.symm.trans (eval x)),?_⟩
        rw [value x (by omega)]
        exact ⟨Nat.add_le_add_right (roundUp32_mono lower) _,
          Nat.add_le_add_right (roundUp32_mono upper) _⟩⟩
    else none

/-- Retain exact modular results even when interval arithmetic would wrap. -/
def size? {q a} (name : String) (v : Fact q a) : Option (Fact q (.apply name [] [a])) :=
  match name with
  | "storage.bytes_length" =>
    exactSize? v storageBytesLength (fun _ => rfl) <|> some (storageBound v)
  | "abi.ceil32" => rounded? v 0 ceil32Word (fun _ => rfl) ceil32Word_toNat
  | "abi.dynamic_size" => rounded? v 32 dynamicByteSize (fun _ => rfl) dynamicByteSize_toNat
  | _ => none

/-- Exact inputs require no headroom hypothesis, including at either wrap. -/
theorem size?_word {q a x} (v : Fact q a) (known : v.info = .word x) :
    (size? "storage.bytes_length" v).map Fact.info = some (.word (storageBytesLength x)) ∧
    (size? "abi.ceil32" v).map Fact.info = some (.word (ceil32Word x)) ∧
    (size? "abi.dynamic_size" v).map Fact.info = some (.word (dynamicByteSize x)) := by
  cases v
  cases known
  exact ⟨rfl,rfl,rfl⟩

/-- Even with no header bounds, both size operations retain useful bounds. -/
theorem size?_storage_bounds {q a} (v : Fact q a) (unknown : v.info.interval? = none) :
    ∃ len, size? "storage.bytes_length" v = some len ∧
      len.info = .bounded 0 (2^255-1) ∧
      (size? "abi.ceil32" len).map Fact.info = some (.bounded 0 (2^255)) ∧
      (size? "abi.dynamic_size" len).map Fact.info = some (.bounded 32 (2^255+32)) := by
  obtain ⟨len,hit,known⟩ : ∃ len, size? "storage.bytes_length" v = some len ∧
      len.info = .bounded 0 (2^255-1) := by
    obtain ⟨i,_⟩ := v
    cases i <;> first | contradiction | exact ⟨_,rfl,rfl⟩
  refine ⟨len,hit,known,?_⟩
  cases len
  cases known
  exact ⟨rfl,rfl⟩

end Decompiler.High.Track.Fact
