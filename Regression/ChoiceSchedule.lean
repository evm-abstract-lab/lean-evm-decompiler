import Decompiler.High.Track.Choice

/-!
Check the exact private traversal used by the comparison pass. The list of
candidate keys may contain every key, duplicates, or no key at all. Neither
the algorithm that supplied it nor any uniqueness property is a premise.
-/
namespace Regression.ChoiceSchedule

open DecompilerBase.Structured Decompiler.High.Track.Choice
open private Decompiler.High.Track.Choice.visit Decompiler.High.Track.Choice.possible
  from Decompiler.High.Track.Choice

/-- The no-sharing path ends immediately after the first proved edit. -/
theorem unshared (e : Evidence) :
    optimize? e false = (do
      guard (Decompiler.High.Track.Choice.possible e.document.body)
      let first ← Decompiler.High.Track.Choice.visit [] 1024 e.document.body
      guard first.trace.changed
      return (Decompiler.High.Track.Choice.publish e first, first.trace)) := by
  rfl

/-- Keep the original program if a proposed traversal fails. -/
private def attempt (e : Evidence) (keys : List UInt64) (fuel : Nat) : Evidence :=
  match Decompiler.High.Track.Choice.visit keys fuel e.document.body with
  | none => e
  | some edit => Decompiler.High.Track.Choice.publish e edit

private theorem source (e : Evidence) (keys : List UInt64) (fuel : Nat) :
    (attempt e keys fuel).source = e.source := by
  unfold attempt
  split <;> rfl

/-- Different candidate lists and recursion budgets can produce different
    texts. Both retain every observable behavior of the same source. -/
theorem interchangeable (e : Evidence) (a b : List UInt64) (m n : Nat) (inv : Decompiler.Invocation) :
    let x := (attempt e a m).document
    let y := (attempt e b n).document
    Equivalent (language x) (x.start (input inv)) (language y) (y.start (input inv)) := by
  have left := (attempt e a m).proof.correct inv
  have right := (attempt e b n).proof.correct inv
  rw [source] at left right
  exact {
    left := left.right
    right := right.right
    prefixes := fun es => (left.prefixes es).symm.trans (right.prefixes es)
    outcomes := fun es => (left.outcomes es).symm.trans (right.outcomes es)
    infinite := left.infinite.symm.trans right.infinite
    silent := fun es => (left.silent es).symm.trans (right.silent es)
    streams := fun events => (left.streams events).symm.trans (right.streams events) }

/-- info: 'Regression.ChoiceSchedule.unshared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unshared

/-- info: 'Regression.ChoiceSchedule.interchangeable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interchangeable

end Regression.ChoiceSchedule
