import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.WordLoop

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

open private chargeAll from Decompiler.High.Outline.Payments

variable {x y : Locals} {d d' : Document} {s : State} {m : ByteArray}
  {rel : Machine → Machine → Prop} {a b : List Kont} {src dst : Expr}

theorem indices (i j : Nat) : (i == j) = decide (i = j) :=
  Bool.eq_iff_iff.mpr (by simp)

private theorem fixedPrefix {ρ : Names} {fs gs : List Fee} (ns : List Nat) (tail : Prices ρ fs gs) :
    Prices ρ (ns.map Fee.fixed ++ fs) (ns.map Fee.fixed ++ gs) := by
  induction ns with
  | nil => exact tail
  | cons k _ ih =>
    let f : Price ρ (.fixed k) := ⟨.fixed k,fun _ _ => rfl,fun _ _ bad => by contradiction⟩
    exact .cons f ih

theorem payFixed (live : s.isDone = false) (ns : List Nat)
    (after : ∀ t : State, t.isDone = false →
      Pair d d' rel (machine (withMemory t m) x a (.eval src)) (machine t y b (.eval dst))) :
    Pair d d' rel (machine (withMemory s m) x a (.eval (.meter (ns.map Fee.fixed) src)))
      (machine s y b (.eval (.meter (ns.map Fee.fixed) dst))) := by
  let ρ : Names := ⟨[],0,0,false⟩
  have same : Reads ρ x y := by simp [Reads,ρ]
  have prices : Prices ρ (ns.map Fee.fixed) (ns.map Fee.fixed) := by
    simpa using fixedPrefix ns (Prices.nil (ρ := ρ))
  exact chargeAll same prices live (fun t h _ => after t h)

/-- A memory fee reads the same cursor in the caller and in the
    helper, including if either resolves to an invalid operand. -/
theorem payAccess (live : s.isDone = false) (ns : List Nat) {i j : Nat} {v : Scalar}
    (hx : x.lookup i = some v) (hy : y.lookup j = some v)
    (after : ∀ t : State, t.isDone = false →
      Pair d d' rel (machine (withMemory t m) x a (.eval src)) (machine t y b (.eval dst))) :
    Pair d d' rel (machine (withMemory s m) x a (.eval (.meter (access ns i) src)))
      (machine s y b (.eval (.meter (access ns j) dst))) := by
  let ρ : Names := ⟨[(i,j)],0,j+1,false⟩
  have same : Reads ρ x y := by
    intro u k found
    by_cases key : u = i
    · subst u
      simp [ρ,List.lookup] at found
      subst k
      exact ⟨Nat.lt_succ_self _,v,hx,hy⟩
    · simp [ρ,List.lookup,beq_eq_false_iff_ne.mpr key] at found
  let f : Price ρ (.memory 3 (.var i) (.const 32) 0) :=
    ⟨.memory 3 (.var j) (.const 32) 0,by
      intro old new look words
      obtain ⟨_,_,l,r⟩ := look i j (by simp [ρ,List.lookup])
      simp only [Fee.quote,Operand.resolve,l,r],by
      intro env t miss
      rw [charge,miss]; rfl⟩
  exact chargeAll same (fixedPrefix ns (.cons f .nil)) live (fun t h _ => after t h)

theorem runValue {k l : Nat} (live : s.isDone = false)
    (source : admissible true k src = true) (target : simple l dst = true)
    (eq : readTerm (some (contents m)) x src = compute y dst)
    (after : ∀ value, compute y dst = some value → Pair d d' rel
      (machine (withMemory s m) x a (.values [value])) (machine s y b (.values [value]))) :
    Pair d d' rel (machine (withMemory s m) x a (.eval src)) (machine s y b (.eval dst)) := by
  have left := evaluateWith (d := d) true x a (show (withMemory s m).isDone = false from live) src source
  have right := evaluate (d := d') y b live dst target
  change Arrives _ _ ((readTerm (some (contents m)) x src).map _) at left
  rw [eq] at left
  cases h : compute y dst with
  | none =>
    rw [h] at left
    obtain ⟨u,path,active,bad⟩ := left
    exact ⟨u,_,path,⟨0,.nil _⟩,active,live,.stuck bad⟩
  | some v =>
    rw [h] at left right
    exact before left right (after v h)

end Decompiler.High.Outline.WordLoop
