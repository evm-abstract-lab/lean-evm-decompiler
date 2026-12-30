import Decompiler.High.Outline.ImageChain

namespace Decompiler.High.Outline.ImageChain
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private ImageChoice.tuple from Decompiler.High.Outline.ChoiceValues
open private ImageChoice.Destination.leave from Decompiler.High.Outline.ChoiceDeliver

variable {p : Site} {ns : List Nat} {ρ : Names} {arm : ImageChoice.Arm}
  {d d' : Document} {s : State} {x z : Locals} {m : ByteArray}
  {a b : List Kont} {R : Machine → Machine → Prop}

private theorem unwind (live : s.isDone = false) (n : Nat) (vs : List Scalar) :
    Silent d (machine s z (List.replicate n (.pop 1) ++ b) (.values vs))
      (machine s (z.drop n) b (.values vs)) := by
  induction n generalizing z with
  | zero => rw [List.drop_zero]; exact ⟨0,.nil _⟩
  | succ n ih =>
    have rest := ih (z := z.drop 1)
    rw [List.drop_drop,Nat.add_comm 1 n] at rest
    apply Silent.then _ rest
    apply Silent.one
    rw [List.replicate_succ,List.cons_append,step_live live]
    rfl

/-- Return from the selected arm into the same helper. Its original
    caller-side bindings and all branch-local byte versions are gone. -/
theorem Arm.run {width : Nat} (c : Arm ρ arm width) (nonempty : width ≠ 0)
    (live : s.isDone = false)
    (matched : Matches ρ x z m)
    (done : ∀ (t : State), t.isDone = false → ∀ (mem : ByteArray) (vs : List Scalar),
      vs.length = width → Pair d d' R
        (machine (withMemory t mem) x a (.values vs))
        (machine t z b (.values (vs ++ [contents mem])))) :
    Pair d d' R (machine (withMemory s m) x a (.eval arm.source))
      (machine s z b (.eval c.body)) := by
  have someValues : arm.values.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
    intro empty
    have size := c.size
    rw [empty] at size
    exact nonempty size.symm)
  unfold ImageChoice.Arm.source ImageChoice.ending
  rw [someValues,ite_eq_right (by decide : ¬false = true)]
  refine c.gen.lowered.frames (u := Meters arm.fees (ImageChoice.result arm.scalar arm.values))
    (v := Meters c.fees (.tuple (c.result.terms ++ [.var c.gen.finalNames.current])))
    live matched false (by simp) ?_
  intro t ready _ xs env mem restore _ _ agree
  apply c.bill.run agree.lookup ready
  intro last running _
  apply ImageChoice.tuple running agree c.valid c.result arm.scalar
  intro vs size
  rw [c.size] at size
  have back := unwind (d := d') (z := env) (b := b) running c.gen.lines.length (vs ++ [contents mem])
  rw [restore] at back
  exact before (ImageChoice.Destination.leave (s := withMemory last mem) running xs vs) back
    (done last running mem vs size)

theorem Compiled.choose (c : Compiled p ns) (live : s.isDone = false)
    (matched : Matches c.head.finalNames x z m)
    (done : ∀ (t : State), t.isDone = false → ∀ (mem : ByteArray) (vs : List Scalar),
      vs.length = p.ids.length → Pair d d' R
        (machine (withMemory t mem) x a (.values vs))
        (machine t z b (.values (vs ++ [contents mem])))) :
    Pair d d' R (machine (withMemory s m) x a (.eval (Meters p.prices p.choice.source)))
      (machine s z b (.eval c.decision)) := by
  unfold Compiled.decision
  apply c.bill.run matched.lookup live
  intro t active _
  have ready : (withMemory t m).isDone = false := active
  have left : d.step (machine (withMemory t m) x a (.eval p.choice.source)) =
      some (machine (withMemory t m) x (.choose p.choice.yes.source p.choice.no.source::a)
        (.eval p.choice.test),[]) := by rw [step_live ready]; rfl
  have right : d'.step (machine t z b (.eval (.branch c.test.term c.yes.body c.no.body))) =
      some (machine t z (.choose c.yes.body c.no.body::b) (.eval c.test.term),[]) := by
    rw [step_live active]; rfl
  apply before (.one left) (.one right)
  apply termValue (m := m) active matched.lookup (fun _ => matched.buffer c.valid) c.test
  intro w
  cases w <;> try exact stuck (by exact ready) (by exact active) (by rw [step_live ready]; rfl)
  case boolean flag =>
    cases flag
    · apply before _ _ (c.no.run (by simp [Site.ids]) active matched done)
      · apply Silent.one; rw [step_live ready]; rfl
      · apply Silent.one; rw [step_live active]; rfl
    · apply before _ _ (c.yes.run (by simp [Site.ids]) active matched done)
      · apply Silent.one; rw [step_live ready]; rfl
      · apply Silent.one; rw [step_live active]; rfl

end Decompiler.High.Outline.ImageChain
