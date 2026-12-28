import Decompiler.High.Track.EnvSteps

/-!
A literal displacement from a stable native word can name a previous
value. The source must still be live when the offset cancels. Use the
same rule for either order of addition and only for right subtraction.
-/
namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

structure Shift (q : Names) (e : EvmLang.High.Expr) where
  key : Key
  read : ∀ {s x}, Holds q s x → fetch s.memory x e = some (.uint (key.value s))

variable {q : Names} {e : EvmLang.High.Expr} {limit : Nat}

/-- Success under the very same hypotheses. Both sides evaluate to the
    exact scalar, including its unsigned representation. -/
private theorem Shift.run (old : Shift q e) (ok : admissible true limit e = true)
    {other : EvmLang.High.Expr} {cap : Nat} (valid : admissible true cap other = true)
    (hit : ∀ {s x}, Holds q s x →
      fetch s.memory x other = some (.uint (old.key.value s))) : Gives q e other (some old.key) := by
  intro src d s x a b r h next
  apply evaluated r ok valid
  · intro w got
    exact (hit h).trans ((old.read h).symm.trans got)
  · intro w got
    apply next r h
    intro k eq
    cases eq
    exact Option.some.inj (got.symm.trans (old.read h))

theorem Shift.keep (old : Shift q e) (ok : admissible true limit e = true) :
    Gives q e e (some old.key) :=
  old.run ok ok old.read

theorem Shift.reuse (old : Shift q e) (ok : admissible true limit e = true)
    {n : Nat} (prior : (n,old.key) ∈ q) : Gives q e (.var n) (some old.key) :=
  old.run ok (other := .var n) (cap := n+1) (by simp [admissible]) (fun h => h _ _ prior)

private theorem add_right (x y : UInt256) :
    x.add y = UInt256.ofNat (y.toNat + x.toNat) := by
  rw [Nat.add_comm]
  rfl

def shift? (q : Names) : (e : EvmLang.High.Expr) → Option (Shift q e)
  | .apply "+" [] [.var n,.literal (.uint c)] => do
    let ⟨k,found⟩ ← (atom q (.var n)).attach
    guard (!(k matches .word _))
    return ⟨k.addOffset c.toNat,by
      intro s x h
      have src := atom_value h found
      unfold fetch at src ⊢
      rw [readTerm,readTerms,src,Key.addOffset_value]
      exact congrArg (some ∘ Scalar.uint) (add_right _ _)⟩
  | .apply "+" [] [.literal (.uint c),.var n] => do
    let ⟨k,found⟩ ← (atom q (.var n)).attach
    guard (!(k matches .word _))
    return ⟨k.addOffset c.toNat,by
      intro s x h
      have src := atom_value h found
      unfold fetch at src ⊢
      simp only [readTerm,readTerms,Key.addOffset_value,show x.lookup n = _ from src]
      rfl⟩
  | .apply "-" [] [.var n,.literal (.uint c)] => do
    let ⟨k,found⟩ ← (atom q (.var n)).attach
    guard (!(k matches .word _))
    return ⟨k.addOffset (UInt256.size-c.toNat),by
      intro s x h
      have src := atom_value h found
      unfold fetch at src ⊢
      rw [readTerm,readTerms,src,Key.addOffset_value]
      rfl⟩
  | _ => none

end Decompiler.High.Track.Decisions
