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

namespace Counter

open EvmLang EvmLang.High Decompiler.High.Track

/- The execution and location theorems hold for arbitrary source terms.
   This additionally checks kernel reduction of the actual matcher, with
   an outer counter read and a hidden memory read in the same scope. -/
private def entry := [Fee.fixed 1]
private def load := [Fee.fixed 3,.fixed 3,.memory 3 (.var 0) (.const 32) 0]
private def test := [Fee.fixed 3,.fixed 3,.fixed 3,.fixed 3,.fixed 3,.fixed 10]
private def sample := Expr.apply "unpack_bytes" [.uint 256]
  [.apply "slice_zero_padded" [] [.buffer,.var 0,.literal (.uint 32)]]
private def limit (e : Expr) := Expr.apply "-" [] [e,.literal (.uint 1)]
private def increment := Expr.apply "+" [] [.literal (.uint 1),.var 1]

private def original (body after : Expr) :=
  let bound := Expr.apply ">=" [] [.var 1,limit (.var 3)]
  let head := Expr.meter entry (.bind false [some 3] (.meter load sample)
    (.meter test (.branch bound (.exitLoop (.var 1)) body)))
  Expr.bind false [some 8] (.meter [.fixed 2] (.bind true [some 1] (.literal (.uint 0))
    (.loop [.number] (.bind false [some 2] head (.seq (.assign 1 (.var 2)) .nextIter))))) after

private def compact :=
  let target := Expr.meter entry (.meter load (.meter test (.apply "<" [] [.var 1,limit sample])))
  Expr.seq (.meter [.fixed 2] (.bind true [some 1] (.literal (.uint 0))
    (.whileDo target (.bind false [some 2] increment (.assign 1 (.var 2)))))) (.literal .unit)

theorem reduction :
    (WhileTest.candidate? (original increment (.literal .unit))).map (·.term) = some compact ∧
    (WhileTest.candidate? (original (.var 3) (.literal .unit))).isNone = true ∧
    (WhileTest.candidate? (original increment (.var 8))).isNone = true ∧
    (WhileTest.candidate? (original increment
      (.meter [.memory 3 (.var 8) (.const 32) 0] (.literal .unit)))).isNone = true := by
  decide +kernel

end Counter

end Regression.ChoiceSchedule
