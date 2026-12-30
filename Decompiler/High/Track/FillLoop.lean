import Decompiler.High.Track.FillStep

/-!
A post-test decides whether the new cursor is used as a destination.
On continue, account for the two assignments and both scope exits.
On break, only the completed writes matter. No trip count is assumed.
-/
namespace Decompiler.High.Track.WordFill
open EvmLang EvmLang.High EvmSemantics EVM
open Simplify (update)

structure Plan extends Row where
  first : List Fee
  types : List Ty
  reg : Nat
  last : Nat

def advance (p : Nat) : EvmLang.High.Expr :=
  .seq (.assign p (.var (p+2))) (.seq (.assign (p+1) (.var (p+3))) .nextIter)

def Plan.body (r : Plan) : EvmLang.High.Expr :=
  .bind false [some (r.reg+2),some (r.reg+3)] (.meter r.first (r.data r.reg r.last)) (advance r.reg)

def regs (p : Nat) (x : Locals) (a : UInt256) (v : Scalar) : Locals :=
  (p,.uint a)::(p+1,v)::x

private theorem move {m : ByteArray} {x : Locals} {p : Nat} {a b : UInt256} {u v : Scalar}
    {Q : Post} {K : OnTransfer} (next : K m (regs p x b v) none) :
    Segment m ((p+2,.uint b)::(p+3,v)::regs p x a u)
      (advance p) (Segment.pop 2 Q) (Segment.unwind 2 K) := by
  have first : update.run p (.uint b) ((p+2,.uint b)::(p+3,v)::regs p x a u) =
      some ((p+2,.uint b)::(p+3,v)::regs p x b u) := by
    simp only [regs,update.cons,beq_eq_false_iff_ne.mpr (show p ≠ p+2 by omega),
      beq_eq_false_iff_ne.mpr (show p ≠ p+3 by omega),beq_self_eq_true]
    rfl
  have second : update.run (p+1) v ((p+2,.uint b)::(p+3,v)::regs p x b u) =
      some ((p+2,.uint b)::(p+3,v)::regs p x b v) := by
    simp only [regs,update.cons,beq_eq_false_iff_ne.mpr (show p+1 ≠ p+2 by omega),
      beq_eq_false_iff_ne.mpr (show p+1 ≠ p+3 by omega),
      beq_eq_false_iff_ne.mpr (show p+1 ≠ p by omega),beq_self_eq_true]
    rfl
  unfold advance
  have one : ((p+2,.uint b)::(p+3,v)::regs p x a u).lookup (p+2) = some (.uint b) := by simp
  have two : ((p+2,.uint b)::(p+3,v)::regs p x b u).lookup (p+3) = some v := by
    rw [List.lookup_cons]; simp [beq_eq_false_iff_ne.mpr (show p+3 ≠ p+2 by omega)]
  apply Segment.assignFrom one first
  apply Segment.assignFrom two second
  apply Segment.nextIter
  exact next

def Above (lo : Nat) (p : UInt256) : Prop := lo ≤ p.toNat ∧ p.toNat+32 < UInt256.size

def Stable (lo : Nat) (keep : ByteArray → Prop) : Prop :=
  ∀ m addr w, keep m → lo ≤ addr → keep (MachineState.writeBytes m (IR.be32 w) addr)

private def invariant (keep : ByteArray → Prop) (lo p : Nat) (x : Locals) : Pre :=
  fun m y => keep m ∧ ∃ a u, y = regs p x a u ∧ Above lo a

private theorem monotone {a : UInt256} {lo : Nat} (ok : Above lo a)
    (fits : (UInt256.add 32 a).toNat+32 < UInt256.size) : Above lo (UInt256.add 32 a) := by
  refine ⟨?_,fits⟩
  have eq : (UInt256.add 32 a).toNat = (32 + a.toNat) % UInt256.size := rfl
  rw [eq,Nat.mod_eq_of_lt (by rw [Nat.add_comm];exact ok.2),Nat.add_comm]
  exact Nat.le_trans ok.1 (Nat.le_add_right ..)

theorem loop {r : Plan} {x : Locals} {m : ByteArray} {a : UInt256} {u : Scalar}
    {Q : Post} {K : OnTransfer} {keep : ByteArray → Prop} {lo : Nat}
    (safe : independent r.read = true) (early : r.last < r.reg) (space : Space x r.last)
    (stable : Stable lo keep) (pre : keep m) (start : Above lo a)
    (after : ∀ t y vs, keep t → (y : Locals).drop 2 = x → Q t y vs) :
    Segment m (regs r.reg x a u) (.loop r.types r.body) Q K := by
  apply Segment.loop (I := invariant keep lo r.reg x)
  · exact ⟨pre,_,_,rfl,start⟩
  rintro t _ ⟨stored,p,v,rfl,ok⟩
  have outside : Space (regs r.reg x p v) r.last := by
    intro val lookup
    unfold regs at lookup
    rw [skip early,skip (Nat.lt_succ_of_lt early)] at lookup
    exact space val lookup
  unfold Plan.body
  apply Segment.bind (R := fun z y vs =>
    keep z ∧ y = regs r.reg x p v ∧ ∃ b w, vs = [.uint b,w] ∧ Above lo b)
  · apply Segment.meter
    apply data safe early outside (a := p)
    · simp [regs]
    · intro w value fits
      exact ⟨stable t _ w stored ok.1,rfl,_,_,rfl,monotone ok fits⟩
    · intro w vs
      exact after _ _ _ (stable t _ w stored ok.1) rfl
  rintro z _ _ ⟨ready,rfl,b,w,rfl,step⟩ _
  dsimp only
  apply move (p := r.reg) (x := x) (a := p) (b := b) (u := v) (v := w)
    (Q := fun m y _ => invariant keep lo r.reg x m y)
    (K := fun m y ret => match ret with
      | none => invariant keep lo r.reg x m y
      | some vs => Q m y vs)
  exact ⟨ready,b,w,rfl,step⟩

end Decompiler.High.Track.WordFill
