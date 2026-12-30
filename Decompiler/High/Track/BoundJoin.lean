import Decompiler.High.Track.Facts

namespace Decompiler.High.Track.Info
open EvmLang EvmSemantics

@[inline] private def hull (lo₁ hi₁ lo₂ hi₂ : Nat) : Info :=
  .bounded (min lo₁ lo₂) (max hi₁ hi₂)

/-- Join unsigned results of two returning arms. Only equal literals
    remain substitutable. Snapshot agreement is handled separately. -/
def common (a b : Info) : Info :=
  match a, b with
  | .unknown, _ | _, .unknown | .snapshot _, _ | _, .snapshot _ => .unknown
  | .unsigned, _ | _, .unsigned => .unsigned
  | .word x, .word y =>
    if x = y then a else hull x.toNat x.toNat y.toNat y.toNat
  | .word x, .bounded lo hi => hull x.toNat x.toNat lo hi
  | .bounded lo hi, .word y => hull lo hi y.toNat y.toNat
  | .bounded lo₁ hi₁, .bounded lo₂ hi₂ => hull lo₁ hi₁ lo₂ hi₂

theorem common_word (w : UInt256) : common (.word w) (.word w) = .word w := by
  simp [common]

theorem common_interval {a b : Info} {lo₁ hi₁ lo₂ hi₂ : Nat}
    (ha : a.interval? = some (lo₁,hi₁)) (hb : b.interval? = some (lo₂,hi₂)) :
    (common a b).interval? = some (min lo₁ lo₂, max hi₁ hi₂) := by
  cases a <;> cases ha <;> cases b <;> cases hb <;> try rfl
  rw [common]
  split
  · subst_vars
    simp [interval?]
  · rfl

theorem common_isUnsigned (a b : Info) :
    (common a b).isUnsigned = (a.isUnsigned && b.isUnsigned) := by
  cases a <;> cases b <;> try rfl
  rw [common]
  split <;> rfl

theorem common_unsigned {a b : Info} (ha : a.isUnsigned) (hb : b.isUnsigned)
    (unbounded : a = .unsigned ∨ b = .unsigned) : common a b = .unsigned := by
  rcases unbounded with rfl | rfl
  · cases b <;> first | rfl | contradiction
  · cases a <;> first | rfl | contradiction

private theorem hull_matches {a b : Info} {v : Scalar} {lo₁ hi₁ lo₂ hi₂ : Nat}
    (h : a.matches v ∨ b.matches v)
    (ha : a.interval? = some (lo₁,hi₁)) (hb : b.interval? = some (lo₂,hi₂)) :
    (hull lo₁ hi₁ lo₂ hi₂).matches v := by
  rcases h with left | right
  · obtain ⟨w,rfl,lo,hi⟩ := interval left ha
    exact ⟨w,rfl,Nat.le_trans (Nat.min_le_left ..) lo,Nat.le_trans hi (Nat.le_max_left ..)⟩
  · obtain ⟨w,rfl,lo,hi⟩ := interval right hb
    exact ⟨w,rfl,Nat.le_trans (Nat.min_le_right ..) lo,Nat.le_trans hi (Nat.le_max_right ..)⟩

theorem common_matches {a b : Info} {v : Scalar} (h : a.matches v ∨ b.matches v) :
    (common a b).matches v := by
  cases a <;> cases b <;> try trivial
  · rename_i x y
    rw [common]
    split
    · subst y
      exact h.elim id id
    · exact hull_matches h rfl rfl
  all_goals first | exact hull_matches h rfl rfl | exact h.elim (uint rfl) (uint rfl)

end Decompiler.High.Track.Info
