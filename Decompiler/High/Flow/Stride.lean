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

end Decompiler.High.Flow.Bounds
