import Decompiler.High.Flow.BoundsCompile

/-!
When a small index is shifted directly into a branch target, its
interval contains many values in the holes between valid strides.
Retain the exact image of the candidate interval under the EVM shift.
The image includes invalid destinations. Indirect still checks every
physical label and retains the failing alternative until it proves
that every encoded word has a target.
-/
namespace Decompiler.High.Flow.Bounds
open EvmSemantics EVM
open Dispatcher (Valid)

private def shiftedLabels (k : UInt256) (a : Arg) : List Nat :=
  (List.range' (interval a).1 ((interval a).2 - (interval a).1)).map fun n =>
    ((UInt256.ofNat n).shiftLeft k).toNat

/-- The proposed list is exactly the image of the abstract interval.
    The bound is checked before constructing the list. Members need
    not be legal labels: a failing jump must remain representable. -/
private theorem shiftedLabels_spec (k : UInt256) (a : Arg) :
    (shiftedLabels k a).length = (interval a).2 - (interval a).1 ∧
    ∀ dest, dest ∈ shiftedLabels k a ↔ ∃ n, (interval a).1 ≤ n ∧ n < (interval a).2 ∧
      ((UInt256.ofNat n).shiftLeft k).toNat = dest := by
  constructor
  · simp [shiftedLabels]
  intro dest
  simp only [shiftedLabels,List.mem_map,List.mem_range'_1]
  constructor
  · rintro ⟨n,⟨lo,hi⟩,eq⟩
    exact ⟨n,lo,by omega,eq⟩
  · rintro ⟨n,lo,hi,eq⟩
    exact ⟨n,⟨lo,by omega⟩,eq⟩

private theorem mem_shiftedLabels {env a x} (read : Arg.word env a = some x) (k : UInt256) :
    (x.shiftLeft k).toNat ∈ shiftedLabels k a := by
  obtain ⟨lo,hi⟩ := within read
  refine ((shiftedLabels_spec k a).2 _).mpr ⟨x.toNat,lo,hi,?_⟩
  have copy : UInt256.ofNat x.toNat = x := by unfold UInt256.ofNat UInt256.toNat; simp
  rw [copy]

private def stride {src pc port} (k : UInt256) (a : Arg) (rest : List Arg)
    (site : Valid src pc .SHL none)
    (cap : rest.length+1 ≤ 1024) (fresh : Nat) (free : Fresh fresh rest) (safe : floor port ≤ fresh) :
    Step src pc (.literal k::a::rest) port :=
  ⟨.choices fresh (shiftedLabels k a)::rest,true,fun tail =>
    calculationAs (binaryRule .shl).metered site [.literal k,a] rest rfl
      (by change ([Arg.literal k,a] ++ rest).length + 1 ≤ 1024 + 2
          simp only [List.length_append,List.length_cons,List.length_nil]; omega)
      fresh free safe (.choices fresh (shiftedLabels k a)) (by
        intro env xs read
        rw [arguments_cons,arguments_cons] at read
        rw [show Arg.word env (.literal k) = some k from rfl] at read
        cases ax : a.word env <;> simp [ax,arguments] at read
        subst xs
        exact Arg.choices_word.mpr ⟨by simp [List.lookup],mem_shiftedLabels ax k⟩) tail⟩

def stride? {src pc port} (slots : List Arg) (site : Valid src pc .SHL none)
    (fresh : Nat) (safe : floor port ≤ fresh) : Option (Step src pc slots port) := do
  let next := src[pc.toNat+1]?.getD 0
  guard (next == 0x56 || next == 0x57)
  match h : slots with
  | .literal k::a::rest =>
    guard (a.binding.isSome && k.toNat > 0 && (interval a).2 - (interval a).1 ≤ 256)
    if room : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
      return h ▸ stride k a rest site room.1 fresh room.2 safe
    else none
  | _ => none

/-- The low bits of a shifted word are zero even after the EVM's
    modular reduction. Adding a base can change only their residue
    class. An arbitrary high part still requires a bad-jump leaf. -/
private theorem shifted_low (k x : UInt256) (small : k.toNat < 256) :
    (x.shiftLeft k).toNat % 2^k.toNat = 0 := by
  simp only [UInt256.shiftLeft,ite_eq_right (Nat.not_le.mpr small),Nat.shiftLeft_eq]
  change (x.toNat * 2^k.toNat % UInt256.size % UInt256.size) % 2^k.toNat = 0
  have divides : 2^k.toNat ∣ UInt256.size := Nat.pow_dvd_pow 2 (Nat.le_of_lt small)
  rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ divides,Nat.mul_mod_left]

private theorem added_low {k low : Nat} (base x : UInt256) (small : k ≤ 256)
    (known : x.toNat % 2^k = low) :
    (base+x).toNat % 2^k = (base.toNat+low) % 2^k := by
  change (base.toNat+x.toNat) % UInt256.size % 2^k = _
  have divides : 2^k ∣ UInt256.size := Nat.pow_dvd_pow 2 small
  rw [Nat.mod_mod_of_dvd _ divides, ← known, Nat.add_mod_mod]

private def lowStep {src pc port} (o : Operator) (a b : Arg) (rest : List Arg)
    (site : Valid src pc o.op none) (arity : o.op.popArity = 2) (push : o.op.pushArity = 1)
    (room : rest.length+1 ≤ 1024) (fresh : Nat) (free : Fresh fresh rest) (safe : floor port ≤ fresh)
    (k low : Nat) (holds : ∀ {env x y}, a.word env = some x → b.word env = some y →
      (o.value [x,y]).toNat % 2^k = low) : Step src pc (a::b::rest) port :=
  ⟨.fragment fresh k low::rest,true,fun tail =>
    calculationAs o.metered site [a,b] rest arity.symm
      (by simp only [Operator.metered,List.length_append,List.length_cons,List.length_nil,push,arity]; omega)
      fresh free safe (.fragment fresh k low) (by
        intro env xs read
        rw [arguments_cons,arguments_cons] at read
        cases av : a.word env <;> simp [av] at read
        cases bv : b.word env <;> simp [bv,arguments] at read
        subst xs
        exact Arg.fragment_word.mpr ⟨by simp [List.lookup],holds av bv⟩) tail⟩

/-- Nominate SHL followed by a constant base, ADD and a transfer.
    Small input intervals already have a more precise range rule. -/
def baseStep? {src pc op port} (slots : List Arg) (site : Valid src pc op none)
    (fresh : Nat) (safe : floor port ≤ fresh) : Option (Step src pc slots port) := do
  guard (op == .SHL || op == .ADD)
  let transfer (p : Nat) := src[p]? == some 0x56 || src[p]? == some 0x57
  match h : slots with
  | .literal k::a::rest =>
    if ok : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
      match ho : op with
      | .CompBit .SHL =>
        let width := pushWidth (src[pc.toNat+1]?.getD 0)
        let add := pc.toNat+2+width
        guard (width > 0 && src[add]? == some 1 && transfer (add+1) &&
          a.binding.isSome && (interval a).2 - (interval a).1 > 256)
        if small : k.toNat < 256 then
          return h ▸ lowStep (binaryRule .shl) (.literal k) a rest (by rw [ho] at site; exact site)
            rfl rfl ok.1 fresh ok.2 safe k.toNat 0 (by
              intro env x y val _
              cases val
              exact shifted_low k y small)
        else none
      | .StopArith .ADD =>
        guard (transfer (pc.toNat+1))
        match ha : a with
        | .fragment id bits low =>
          if small : bits ≤ 256 then
            return h ▸ ha ▸ lowStep (binaryRule .add) (.literal k) (.fragment id bits low) rest
              (by rw [ho] at site; exact site) rfl rfl ok.1 fresh ok.2 safe bits
              ((k.toNat+low) % 2^bits) (by
                intro env x y val read
                cases val
                exact added_low k y small (Arg.fragment_word.mp read).2)
          else none
        | _ => none
      | _ => none
    else none
  | _ => none

end Decompiler.High.Flow.Bounds
