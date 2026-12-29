import Decompiler.High.ObservationLimits.Boundary

/-!
A positive result is evidence that no structured text can reproduce the
first observable operation. A negative result says nothing about success
or failure of the remaining analysis.
-/
namespace Decompiler.High.ObservationLimits

private def observes? (b : UInt8) : Option (PLift (∃ op, RecordsOperand b op)) :=
  match b with
  | 0x54 => some ⟨⟨_,.sload⟩⟩
  | 0x55 => some ⟨⟨_,.sstore⟩⟩
  | 0x5c => some ⟨⟨_,.tload⟩⟩
  | 0x5d => some ⟨⟨_,.tstore⟩⟩
  | 0xf0 => some ⟨⟨_,.create⟩⟩
  | 0xf1 => some ⟨⟨_,.call⟩⟩
  | 0xf2 => some ⟨⟨_,.callcode⟩⟩
  | 0xf4 => some ⟨⟨_,.delegate⟩⟩
  | 0xf5 => some ⟨⟨_,.create2⟩⟩
  | 0xfa => some ⟨⟨_,.static⟩⟩
  | 0xff => some ⟨⟨_,.destroy⟩⟩
  | _ => none

def atEntry? (src : ByteArray) : Option (PLift (Obstruction src)) :=
  match first : src[0]? with
  | none => none
  | some b => (observes? b).map fun w => ⟨by
      obtain ⟨op,observed⟩ := w.down
      exact ⟨b,op,first,observed⟩⟩

theorem atEntry?_exact (src : ByteArray) :
    (atEntry? src).isSome = true ↔ Obstruction src := by
  constructor
  · intro h
    exact ((atEntry? src).get h).down
  · rintro ⟨b,op,head,effect⟩
    unfold atEntry?
    split
    · rename_i empty
      simp [head] at empty
    · rename_i value byte
      have same : value = b := Option.some.inj (byte.symm.trans head)
      subst value
      rw [Option.isSome_map]
      cases effect <;> rfl

end Decompiler.High.ObservationLimits
