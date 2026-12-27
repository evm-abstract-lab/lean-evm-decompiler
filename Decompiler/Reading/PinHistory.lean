import Std.Data.HashSet.Lemmas

/-!
A pure binding may oscillate between a named definition with a
single user and an expanded expression referenced by multiple uses.
Remember the decisions that were reversed in one finalization. The
history affects inlining only. Dependency closure and the structural
fixed-point check still run after the new bindings have been installed.
-/
namespace Decompiler.Reading

structure PinHistory where
  seen : Std.HashSet Nat := {}
  retained : Std.HashSet Nat := {}

namespace PinHistory

def observe (history : PinHistory) (required : List Nat) : PinHistory :=
  { seen := history.seen.insertMany required
    retained := history.retained.insertMany (required.filter history.seen.contains) }

theorem seen_iff (h : PinHistory) (required : List Nat) (pc : Nat) :
    pc ∈ (h.observe required).seen ↔ pc ∈ h.seen ∨ pc ∈ required := by
  simp [observe]

theorem retained_iff (h : PinHistory) (required : List Nat) (pc : Nat) :
    pc ∈ (h.observe required).retained ↔
    pc ∈ h.retained ∨ (pc ∈ required ∧ pc ∈ h.seen) := by
  simp [observe]

theorem once (required : List Nat) (pc : Nat) :
    pc ∉ (({} : PinHistory).observe required).retained := by
  simp [retained_iff]

theorem twice (h : PinHistory) (a b : List Nat) (pc : Nat) (first : pc ∈ a) (again : pc ∈ b) :
    pc ∈ ((h.observe a).observe b).retained :=
  (retained_iff _ _ _).mpr (.inr ⟨again,(seen_iff _ _ _).mpr (.inr first)⟩)

theorem preserved (h : PinHistory) (a : List Nat) (pc : Nat) (old : pc ∈ h.retained) :
    pc ∈ (h.observe a).retained := (retained_iff _ _ _).mpr (.inl old)

end PinHistory
end Decompiler.Reading
