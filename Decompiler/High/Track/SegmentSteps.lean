import Decompiler.High.Track.SegmentControl
import Decompiler.High.Track.SegmentData

/-!
Eliminate the lexical scaffolding in loop proofs. Neither a successful
load nor its return type is needed to continue after an unknown binding.
Only a successful scalar read can be used in a following computation.
-/
namespace Decompiler.High.Track.Segment
open EvmLang EvmLang.High EvmSemantics EVM Flow
open Simplify (added valuesFor admissible admissibleList readTerms readTerm update)

variable {m : ByteArray} {x : Locals} {Q : Post} {K : OnTransfer}
  {e u : EvmLang.High.Expr} {key : Nat} {fees : List Fee}

def pop (n : Nat) (p : Post) : Post := fun m y vs => p m (y.drop n) vs
def unwind (n : Nat) (p : OnTransfer) : OnTransfer := fun m y v => p m (y.drop n) v

theorem bindTerm {k} (ok : admissible true k e = true)
    (more : ∀ v, fetch m x e = some v →
      Segment m ((key,v)::x) u (pop 1 Q) (unwind 1 K)) :
    Segment m x (.bind false [some key] (.meter fees e) u) Q K := by
  apply bind (R := fun t y vs => t = m ∧ y = x ∧ ∃ v, vs = [v] ∧ fetch m x e = some v)
  · apply meter
    apply term ok
    exact fun v h => ⟨rfl,rfl,v,rfl,h⟩
  rintro _ _ _ ⟨rfl,rfl,v,rfl,h⟩ _
  have one : valuesFor [some key] [v] = [v] := by cases v <;> rfl
  rw [one]
  exact @more v h

theorem bindRead {k name es} (ok : admissibleList true k es = true)
    (safe : Track.independent name = true)
    (more : ∀ v, Segment m ((key,v)::x) u (pop 1 Q) (unwind 1 K)) :
    Segment m x (.bind false [some key] (.meter fees (.apply name [] es)) u) Q K := by
  apply bind (R := fun t y _ => t = m ∧ y = x)
  · apply meter
    apply independent ok safe
    exact fun _ => ⟨rfl,rfl⟩
  rintro _ _ vs ⟨rfl,rfl⟩ fits
  have len : (valuesFor [some key] vs).length = 1 := (eq_of_beq fits).symm
  dsimp only
  generalize valuesFor [some key] vs = vals at *
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
  exact @more v

theorem putWord {id val : Nat} {addr : UInt256}
    (hit : x.lookup id = some (.uint addr))
    (more : ∀ w, Segment (MachineState.writeBytes m (IR.be32 w) addr.toNat) x u Q K) :
    Segment m x (.seq (.meter fees (.setBuffer (.apply "overlay" []
      [.buffer,.var id,.apply "pack_bytes" [.uint 256] [.var val]]))) u) Q K := by
  apply seq (R := fun t y _ => y = x ∧ ∃ w, t = MachineState.writeBytes m (IR.be32 w) addr.toNat)
  · apply meter
    apply wordStore hit
    exact fun w => ⟨rfl,w,rfl⟩
  rintro _ _ _ ⟨rfl,w,rfl⟩
  exact more w

theorem assignFrom {source : Nat} {v : Scalar} {z : Locals}
    (read : x.lookup source = some v) (write : update.run key v x = some z)
    (more : Segment m z u Q K) : Segment m x (.seq (.assign key (.var source)) u) Q K := by
  apply seq (R := fun t y _ => t = m ∧ y = z)
  · apply assign (R := fun t y vs => t = m ∧ y = x ∧ vs = [v])
    · apply term (limit := source+1) (by simp [admissible])
      intro b h
      have same : v = b := Option.some.inj (read.symm.trans h)
      exact ⟨rfl,rfl,by rw [same]⟩
    · rintro _ _ _ _ ⟨rfl,rfl,same⟩ changed
      cases same
      exact ⟨rfl,Option.some.inj (changed.symm.trans write)⟩
  · rintro _ _ _ ⟨rfl,rfl⟩
    exact more

theorem choose {k} {a b : EvmLang.High.Expr} (ok : admissible true k e = true)
    (yes : fetch m x e = some (.boolean true) → Segment m x a Q K)
    (no : fetch m x e = some (.boolean false) → Segment m x b Q K) :
    Segment m x (.meter fees (.branch e a b)) Q K := by
  apply meter
  apply branch (R := fun t y vs => t = m ∧ y = x ∧ ∃ v, vs = [v] ∧ fetch m x e = some v)
  · apply term ok
    exact fun v h => ⟨rfl,rfl,v,rfl,h⟩
  · rintro _ _ ⟨rfl,rfl,v,eq,h⟩
    cases eq
    exact yes h
  · rintro _ _ ⟨rfl,rfl,v,eq,h⟩
    cases eq
    exact no h

end Decompiler.High.Track.Segment
