import Decompiler.High.Track.Facts
import Decompiler.Proof.Memory

/-!
Seed just the literal word addresses read by the initial straight-line
prefix. An MSTORE8 or a partial replacement can then patch a known word.
The expressions supply addresses only. The facts themselves follow from
empty memory at message entry, independently of the candidate scan.
-/
namespace Decompiler.High.Track
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured Flow

private def wordAt : EvmLang.High.Expr → Option Nat
  | .apply "unpack_bytes" [.uint 256]
      [.apply "slice_zero_padded" [] [.buffer,.literal (.uint p),.literal (.uint n)]] =>
    if n == 32 then some p.toNat else none
  | .setBuffer (.apply "overlay" [] [.buffer,_,
      .apply "slice_zero_padded" [] [.buffer,.literal (.uint p),.literal (.uint n)]]) =>
    if n == 0 then none else some p.toNat
  | _ => none

private def address : EvmLang.High.Expr → Option Nat
  | .meter _ e => wordAt e
  | e => wordAt e

private def prefixReads : Nat → List Nat → EvmLang.High.Expr → List Nat
  | 0,seen,_ => seen
  | fuel+1,seen,.bind _ _ rhs body | fuel+1,seen,.seq rhs body =>
    match address rhs with
    | some p =>
      let next := if seen.contains p then seen else p::seen
      if next.length ≥ 8 then next else prefixReads fuel next body
    | none => prefixReads fuel seen body
  | fuel+1,seen,.meter _ body => prefixReads fuel seen body
  | _,seen,_ => seen

def entryFacts (e : EvmLang.High.Expr) : Context :=
  {buffer := (prefixReads 32 [] e).map (fun p => (p,0)),pristine := true}

theorem entryFacts_ok (e : EvmLang.High.Expr) {m : ByteArray} (empty : m = .empty) :
    (entryFacts e).holds m [] := by
  subst m
  refine ⟨?_,⟨by simp [List.lookup],by simp [entryFacts,Context.get,Info.word?]⟩,by simp [entryFacts,sourcesHold],fun _ => rfl⟩
  intro p v found
  obtain ⟨_,_,eq⟩ := List.mem_map.mp found
  cases eq
  exact (IR.Memory.zero_past {} _ (Nat.zero_le _)).symm

end Decompiler.High.Track
