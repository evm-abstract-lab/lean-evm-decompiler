import Std

/-!
A bounded history forgets old evidence; it does not assert that every state
matching the shortened history also satisfies facts established on a represented
execution. In particular, these list laws do not justify preserving an arbitrary
heap under a weaker path predicate. The caller still owns execution coverage,
joins between overlapping paths, and the validity of its published facts.
-/

namespace Decompiler.BoundedHistory

universe u

variable {α : Type u}

/-- Retain the newest `keep` old entries and append the new observation. -/
def retainAppend (keep : Nat) (old : List α) (fresh : α) : List α :=
  old.drop (old.length - keep) ++ [fresh]

/-- The production path-history allowance includes the newly observed guard. -/
def push32 (old : List α) (fresh : α) : List α :=
  retainAppend 31 old fresh

theorem retainAppend_length_le (keep : Nat) (old : List α) (fresh : α) :
    (retainAppend keep old fresh).length ≤ keep + 1 := by
  simp only [retainAppend, List.length_append, List.length_drop, List.length_singleton]
  omega

/-- Forgetting cannot manufacture an observation that was never recorded. -/
theorem mem_of_mem_retainAppend {keep : Nat} {old : List α} {fresh item : α}
    (member : item ∈ retainAppend keep old fresh) : item ∈ old ∨ item = fresh := by
  simp only [retainAppend, List.mem_append, List.mem_singleton] at member
  exact member.elim (fun h => Or.inl (List.mem_of_mem_drop h)) Or.inr

theorem fresh_mem_retainAppend (keep : Nat) (old : List α) (fresh : α) :
    fresh ∈ retainAppend keep old fresh := by
  simp [retainAppend]

/-- Every execution satisfying all old observations and the new observation
    satisfies the retained history. The converse is deliberately not claimed. -/
theorem retainAppend_satisfied (holds : α → Prop) (keep : Nat)
    (old : List α) (fresh : α)
    (oldHolds : ∀ item ∈ old, holds item) (freshHolds : holds fresh) :
    ∀ item ∈ retainAppend keep old fresh, holds item := by
  intro item member
  rcases mem_of_mem_retainAppend member with original | equal
  · exact oldHolds item original
  · exact equal ▸ freshHolds

theorem push32_length_le (old : List α) (fresh : α) :
    (push32 old fresh).length ≤ 32 :=
  retainAppend_length_le 31 old fresh

theorem mem_of_mem_push32 {old : List α} {fresh item : α}
    (member : item ∈ push32 old fresh) : item ∈ old ∨ item = fresh :=
  mem_of_mem_retainAppend member

theorem fresh_mem_push32 (old : List α) (fresh : α) :
    fresh ∈ push32 old fresh :=
  fresh_mem_retainAppend 31 old fresh

theorem push32_satisfied (holds : α → Prop) (old : List α) (fresh : α)
    (oldHolds : ∀ item ∈ old, holds item) (freshHolds : holds fresh) :
    ∀ item ∈ push32 old fresh, holds item :=
  retainAppend_satisfied holds 31 old fresh oldHolds freshHolds

end Decompiler.BoundedHistory
