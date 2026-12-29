import Decompiler.High.Flow.FramePlan
import Batteries.Tactic.OpenPrivate

/-!
Exact alias boundary for a retained length and a message output window.
These facts concern the lookup used by the checked frame walker. The
execution proofs of each charged instruction remain in the walker.
-/
namespace Regression.FrameLengths
open Decompiler Decompiler.High.Flow EvmSemantics
open private Decompiler.High.Flow.FrameWords.untouched from Decompiler.High.Flow.FrameWords
open private Decompiler.High.Flow.FrameCall.apart from Decompiler.High.Flow.FrameCall

private theorem lookup_filter (cells : Cells) (f : UInt256 → Bool) (q : UInt256) :
    (cells.filter (fun p => f p.1)).lookup q =
      if f q then cells.lookup q else none := by
  induction cells with
  | nil => simp
  | cons pair rest ih =>
    rcases pair with ⟨p,x⟩
    by_cases same : p = q
    · subst p
      cases eq : f q <;> simp [eq, List.lookup, ih]
    · have diff : (q == p) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      cases eq : f p <;> simp [eq, List.lookup, ih, diff]

private theorem transferred (cells : Cells) (args : List Arg) (q : UInt256) (dst len : Arg) :
    FrameWords.stored? (FrameCall.callCells cells (args ++ [dst, len])) (.literal q) =
      if Decompiler.High.Flow.FrameCall.apart q dst len then FrameWords.stored? cells (.literal q)
      else none := by
  simp only [FrameCall.callCells, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, FrameWords.stored?]
  exact lookup_filter cells (fun key => Decompiler.High.Flow.FrameCall.apart key dst len) q

/-- With an unknown output address only a known zero length is enough
    to keep the word. A known address above it suffices for every length. -/
theorem imprecise (cells : Cells) (args : List Arg) (q d n : UInt256) (x y : Nat) :
    let read := fun dst len => FrameWords.stored?
      (FrameCall.callCells cells (args ++ [dst, len])) (.literal q)
    let old := FrameWords.stored? cells (.literal q)
    read (.local x) (.local y) = none ∧
    read (.local x) (.literal n) = (if n.toNat = 0 then old else none) ∧
    read (.literal d) (.local y) = (if q.toNat + 32 ≤ d.toNat then old else none) := by
  simp [transferred, Decompiler.High.Flow.FrameCall.apart]

/-- A literal requested reply touching even one byte invalidates the
    previous word. A zero-sized request preserves it at every offset.
    This describes analysis of the requested range, even when the
    callee happens to return fewer bytes. -/
theorem reply (cells : Cells) (args : List Arg) (base dst n : UInt256) :
    FrameWords.stored? (FrameCall.callCells cells (args ++ [.literal dst, .literal n]))
        (.literal base) =
      if base.toNat + 32 ≤ dst.toNat ∨ dst.toNat + n.toNat ≤ base.toNat ∨ n.toNat = 0 then
        FrameWords.stored? cells (.literal base)
      else none := by
  rw [transferred]
  simp only [Decompiler.High.Flow.FrameCall.apart, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc]

/-- Follow a length word, a subsequent write above it and the trailing
    CALL operands. The suspended stack and the old cells are arbitrary. -/
theorem payload (policy : FramePlan.Policy) (targets : IR.Targets) (pc : Nat)
    (cells : Cells) (args : List Arg) (base size pos dst n : UInt256) (v : Arg) (keep : Bool)
    (tracked : policy.cursors.contains base.toNat = true)
    (active : policy.skipStore.contains pc = false)
    (above : base.toNat + 32 ≤ pos.toNat) :
    let track := policy.keep targets pc (.literal base) (.literal size)
    let header := FrameWords.update track cells (.literal base) (.literal size)
    let data := FrameWords.update keep header (.literal pos) v
    let returned := FrameCall.callCells data (args ++ [.literal dst, .literal n])
    FrameWords.stored? returned (.literal base) =
      if base.toNat + 32 ≤ dst.toNat ∨ dst.toNat + n.toNat ≤ base.toNat ∨ n.toNat = 0 then
        some size
      else none := by
  have selected : policy.keep targets pc (.literal base) (.literal size) = true := by
    simp [FramePlan.Policy.keep, tracked, active]
  have ne : base ≠ pos := by
    intro equal
    subst pos
    omega
  dsimp only
  rw [reply, selected]
  split
  · cases v <;> cases keep <;>
      simp [FrameWords.stored?, FrameWords.update, Decompiler.High.Flow.FrameWords.untouched, above, List.lookup,
        show (base == pos) = false from beq_eq_false_iff_ne.mpr ne]
  · rfl

/-- info: 'Regression.FrameLengths.imprecise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms imprecise

/-- info: 'Regression.FrameLengths.reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reply

/-- info: 'Regression.FrameLengths.payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms payload

end Regression.FrameLengths
