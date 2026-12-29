import Batteries.Tactic.OpenPrivate
import Decompiler.High.Images.Relation

namespace Decompiler.High.Images
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private EvmLang.High.contextual from EvmLang.Resources

variable {h : Bool} {d : Document} {s t : State} {env : Locals} {a b : List Kont}
  {e f : Expr} {price : Fee} {fees : List Fee}

theorem memoryCharge (s : State) (m : ByteArray) (env : Locals) (f : Fee) :
    charge env (Outline.withMemory s m) f =
      (charge env s f).map (fun t => Outline.withMemory t m) := by
  cases q : f.quote env s.activeWords.toNat with
  | some p =>
    obtain ⟨cost,words⟩ := p
    rw [charge_of_quote q,charge_of_quote (s := Outline.withMemory s m) q,Outline.pay_memory]
    rfl
  | none =>
    have q' : f.quote env (Outline.withMemory s m).activeWords.toNat = none := q
    simp only [charge,q',q]
    cases f <;> try rfl
    case returnRange base dst src len rate =>
      cases read : src.resolve env <;> simp [EvmLang.High.contextual,read]
      cases len.resolve env <;> simp
      cases bill : (Fee.memory base dst len rate).quote env s.activeWords.toNat <;>
        simp [Outline.withMemory,bill]
      split <;> rename_i bound <;> simp [bound]
      exact Outline.pay_memory s m _ _
    case accountRange base owner dst len rate =>
      cases addr : owner.resolve env <;> simp [EvmLang.High.contextual,addr]
      cases bill : (Fee.memory base dst len rate).quote env s.activeWords.toNat <;>
        simp [Outline.withMemory,bill]
      exact Outline.pay_memory s m _ _

private theorem advance {p : State} (st : States h s t) (left : charge env s price = some p) :
    ∃ q, charge env t price = some q ∧ States h p q ∧ observeExit p = observeExit q := by
  cases st with
  | same => exact ⟨_,left,.same,rfl⟩
  | delayed m =>
    rw [memoryCharge] at left
    obtain ⟨q,ok,rfl⟩ := Option.map_eq_some_iff.mp left
    exact ⟨_,ok,.delayed m,rfl⟩

theorem meterStep (st : States h s t) (live : s.isDone = false)
    (after : ∀ p q, States h p q → charge env s price = some p → charge env t price = some q →
      Rel d 0 (machine p env a (.eval (.meter fees e))) (machine q env b (.eval (.meter fees f)))) :
    Advances d (machine s env a (.eval (.meter (price::fees) e)))
      (machine t env b (.eval (.meter (price::fees) f))) := by
  have go (state : State) (ks : List Kont) (u : Expr) (active : state.isDone = false) :
      d.step (machine state env ks (.eval (.meter (price::fees) u))) = (do
        let v ← charge env state price
        some (machine v env ks (.eval (.meter fees u)),observeExit v)) := by
    rw [step_live active]; rfl
  cases left : charge env s price with
  | none => exact Advances.stuck (by rw [go s a e live,left]; rfl)
  | some p =>
    obtain ⟨q,right,agree,events⟩ := advance st left
    exact Advances.one (es := observeExit q) (by rw [go s a e live,left]; simp [events])
      (by rw [go t b f (st.done.symm.trans live),right]; rfl) (after _ _ agree left right)

end Decompiler.High.Images
