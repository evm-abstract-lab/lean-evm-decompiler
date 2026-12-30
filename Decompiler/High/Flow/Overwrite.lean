import Decompiler.High.Flow.Packed

/-!
A mapping lookup can write to the same scratch words as the preceding
lookup. Keep the earlier address calculation and all its prices. When
the next pair of stores covers every pending write, the exact image
after the second pair needs no copy of those older bytes.
-/
namespace Decompiler.High.Flow.Packed
open EvmSemantics EVM EvmLang EvmLang.High
open Immutable (Image Holds Suffix)

private def put (mem : ByteArray) (p : UInt256) (x : UInt256) :=
  MachineState.writeBytes mem (IR.be32 x) p.toNat

private def writePair (mem : ByteArray) (p q x y : UInt256) := put (put mem p x) q y

/-- Equality includes the length and the zero-filled gap on growth. -/
theorem writePair_overwrite (base : ByteArray) (p q x y r v : UInt256)
    (covered : r = p ∨ r = q) :
    writePair (put base r v) p q x y = writePair base p q x y := by
  apply Proof.Memory.bytes_ext
  · simp only [writePair,put,MachineState.writeBytes_size,Proof.Memory.be32_size,
      ite_eq_right (by decide : ¬ 32 = (0:Nat))]
    rcases covered with rfl | rfl <;> omega
  · intro i _
    simp only [writePair,put,MachineState.writeBytes_getElem?_getD,Proof.Memory.be32_size]
    rcases covered with rfl | rfl <;> split <;> first | rfl | (split <;> rfl)

private def covered (p q : UInt256) : Image → Bool
  | .initial => true
  | .arithmetic prev .. => covered p q prev
  | .store prev (.literal r) _ => (r == p || r == q) && covered p q prev
  | _ => false

private theorem twoWords {src base env i mem} (h : Holds src base env i mem) (p q x y : UInt256)
    (fits : covered p q i = true) : writePair mem p q x y = writePair base p q x y := by
  induction h with
  | initial => rfl
  | arithmetic _ _ _ _ ih => exact ih fits
  | @store prev prior pos arg off v _ addr _ ih =>
    cases pos <;> try contradiction
    case literal r =>
      cases addr
      simp [covered] at fits
      exact (writePair_overwrite prior p q x y off v fits.1).trans (ih fits.2)
  | _ => contradiction

private structure Latest (i : Image) where
  prev : Image
  offset : UInt256
  arg : Arg
  written : ∀ {src base env mem}, Holds src base env i mem →
    ∃ before v, Holds src base env prev before ∧ arg.word env = some v ∧ mem = put before offset v

private def latest : (i : Image) → Option (Latest i)
  | .store prev (.literal offset) arg => some ⟨prev,offset,arg,by
      intro src base env mem h
      cases h with
      | store before pos value =>
        cases pos
        exact ⟨_,_,before,value,rfl⟩⟩
  | .arithmetic prev .. => do
    let x ← latest prev
    return ⟨x.prev,x.offset,x.arg,by
      intro src base env mem h
      cases h with
      | arithmetic prior _ _ _ => exact x.written prior⟩
  | _ => none

structure Shorter (i : Image) where
  image : Image
  retained : ∀ {src base env mem}, Holds src base env i mem → Holds src base env image mem

def Shorter.restore {src pc args i b} (cut : Shorter i) (tail : Suffix src pc args cut.image b) :
    Suffix src pc args i b where
  body := tail.body
  closes := fun d s env ks vs m r vals h => tail.closes d s env ks vs m r vals (cut.retained h)

/-- Forget only writes covered by the last two literal destinations.
    Any unsupported memory access rejects this proposal. -/
def shorter? (i : Image) : Option (Shorter i) := do
  let y ← latest i
  let x ← latest y.prev
  if fits : covered x.offset y.offset x.prev = true then
    return ⟨.store (.store .initial (.literal x.offset) x.arg) (.literal y.offset) y.arg,by
      intro src base env mem h
      obtain ⟨m,v,prev,b,rfl⟩ := y.written h
      obtain ⟨prior,u,old,a,rfl⟩ := x.written prev
      rw [show put (put prior x.offset u) y.offset v = writePair base x.offset y.offset u v from
        twoWords old x.offset y.offset u v fits]
      exact .store (.store .initial rfl a) rfl b⟩
  else none

end Decompiler.High.Flow.Packed
