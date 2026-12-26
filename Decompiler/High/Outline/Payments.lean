import Decompiler.High.Outline.Names

/-!
Only buffer-independent prices can be moved into a pure function.
The active memory word count belongs to the gas state, not the current
bytes. Preserve each expansion and exponent price before the corresponding
operation, including failure partway through a grouped attribute.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

def withMemory (s : State) (m : ByteArray) := {s with memory := m}

variable {d d' : Document} {s : State} {ρ : Names} {x y : Locals} {m : ByteArray}
    {resume : Machine → Machine → Prop} {a b : List Kont} {src dst : Expr}

theorem before {old new head start}
    (left : Silent d old head) (right : Silent d' new start) (finished : Pair d d' resume head start) :
    Pair d d' resume old new := by
  obtain ⟨u,v,l,r,p⟩ := finished
  exact ⟨u,v,left.then l,right.then r,p⟩

theorem stuck {old new : Machine} (left : old.done = false) (right : new.done = false)
    (bad : d.step old = none) : Pair d d' resume old new :=
  ⟨old,new,⟨0,.nil _⟩,⟨0,.nil _⟩,left,right,.stuck bad⟩

theorem beginBoth {old new head start}
    (left : d.step old = some (head,[])) (right : d'.step new = some (start,[]))
    (run : Pair d d' resume head start) : Both d d' resume old new := by
  obtain ⟨u,v,⟨_,l⟩,⟨_,r⟩,p⟩ := run
  exact ⟨u,v,⟨_,.cons left l⟩,⟨_,.cons right r⟩,p⟩

structure PriceInput (ρ : Names) (a : Operand) where
  operand : Operand
  equal : ∀ {x y m}, Matches ρ x y m → a.resolve x = operand.resolve y

def priceInput (ρ : Names) : (a : Operand) → Option (PriceInput ρ a)
  | .const k => some ⟨.const k,fun _ => rfl⟩
  | .var n => do
    let ⟨i,read⟩ ← (ρ.refs.lookup n).attach
    return ⟨.var i,by
      intro x y m h
      obtain ⟨_,_,a,b⟩ := h.lookup n i read
      rw [Operand.resolve,Operand.resolve,a,b]⟩

structure Price (ρ : Names) (f : Fee) where
  fee : Fee
  equal : ∀ {x y m}, Matches ρ x y m → ∀ w, f.quote x w = fee.quote y w
  direct : ∀ x (s : State), f.quote x s.activeWords.toNat = none → charge x s f = none

def liftPrice (ρ : Names) : (f : Fee) → Option (Price ρ f)
  | .fixed k => some ⟨.fixed k,fun _ _ => rfl,fun _ _ h => by contradiction⟩
  | .exponent base p => do
    let arg ← priceInput ρ p
    return ⟨.exponent base arg.operand,fun h _ => by rw [Fee.quote,Fee.quote,arg.equal h],
      fun _ _ miss => by rw [charge,miss]; rfl⟩
  | .memory base p n rate => do
    let off ← priceInput ρ p
    let size ← priceInput ρ n
    return ⟨.memory base off.operand size.operand rate,
      fun h _ => by rw [Fee.quote,Fee.quote,off.equal h,size.equal h],
      fun _ _ miss => by rw [charge,miss]; rfl⟩
  | .ranges base p q n rate => do
    let off ← priceInput ρ p
    let other ← priceInput ρ q
    let size ← priceInput ρ n
    return ⟨.ranges base off.operand other.operand size.operand rate,
      fun h _ => by rw [Fee.quote,Fee.quote,off.equal h,other.equal h,size.equal h],
      fun _ _ miss => by rw [charge,miss]; rfl⟩
  | _ => none

inductive Prices (ρ : Names) : List Fee → List Fee → Prop where
  | nil : Prices ρ [] []
  | cons {f fs gs} (price : Price ρ f) :
      Prices ρ fs gs → Prices ρ (f::fs) (price.fee::gs)

def liftPrices (ρ : Names) : (fs : List Fee) → Option {gs : List Fee // Prices ρ fs gs}
  | [] => some ⟨[],.nil⟩
  | f::fs => do
    let p ← liftPrice ρ f
    let ⟨gs,rest⟩ ← liftPrices ρ fs
    return ⟨p.fee::gs,.cons p rest⟩

private theorem paid {f fees t} (active : s.isDone = false) (quote : charge x s f = some t) :
    d.step (machine s x a (.eval (.meter (f::fees) src))) =
      some (machine t x a (.eval (.meter fees src)),observeExit t) := by
  rw [step_live active]
  change (do let u ← charge x s f
             some (machine u x a (.eval (.meter fees src)),observeExit u)) = _
  rw [quote]; rfl

theorem pay_memory (s : State) (m : ByteArray) (cost words : Nat) :
    pay (withMemory s m) cost words = withMemory (pay s cost words) m := by
  by_cases paid : cost ≤ s.gasAvailable <;> simp [pay,withMemory,paid]

theorem exit_memory (s : State) (m : ByteArray) : observeExit (withMemory s m) = observeExit s := rfl

def Meters (fs : List Fee) (body : Expr) := if fs.isEmpty then body else .meter fs body

private theorem chargeAll {fs gs} (matches' : Matches ρ x y m)
    (costs : Prices ρ fs gs) (live : s.isDone = false)
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory →
      Pair d d' resume (machine (withMemory t m) x a (.eval src)) (machine t y b (.eval dst))) :
    Pair d d' resume (machine (withMemory s m) x a (.eval (.meter fs src)))
      (machine s y b (.eval (.meter gs dst))) := by
  induction costs generalizing s with
  | nil =>
    refine before (.one ?_) (.one ?_) (done s live rfl)
    · rw [step_live (show (withMemory s m).isDone = false from live)]; rfl
    · rw [step_live live]; rfl
  | @cons f fs gs price _ ih =>
    cases cost : f.quote x s.activeWords.toNat with
    | none =>
      have bad := price.direct x (withMemory s m) cost
      apply stuck
      · exact live
      · exact live
      rw [step_live (show (withMemory s m).isDone = false from live)]
      change (do let u ← charge x (withMemory s m) f
                 some (machine u x a (.eval (.meter fs src)),observeExit u)) = none
      rw [bad]; rfl
    | some pair =>
      obtain ⟨amount,words⟩ := pair
      let t := pay s amount words
      have left : charge x (withMemory s m) f = some (withMemory t m) := by
        rw [charge_of_quote (s := withMemory s m) (cost := amount) (words := words) cost,pay_memory]
      have right : charge y s price.fee = some t :=
        charge_of_quote ((price.equal matches' _).symm.trans cost)
      have lo := paid (d := d) (fees := fs) (a := a) (src := src)
        (show (withMemory s m).isDone = false from live) left
      have hi := paid (d := d') (fees := gs) (a := b) (src := dst) live right
      rw [exit_memory] at lo
      cases running : t.isDone with
      | false =>
        have noEvent : observeExit t = [] := by simp [observeExit,running]
        rw [noEvent] at lo hi
        exact before (.one lo) (.one hi) (ih running (fun z active unchanged => done z active (unchanged.trans (by unfold t pay; split <;> rfl))))
      | true =>
        exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit lo hi running running⟩

theorem Prices.run {fs gs} (costs : Prices ρ fs gs) (matches' : Matches ρ x y m)
    (live : s.isDone = false)
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory →
      Pair d d' resume (machine (withMemory t m) x a (.eval src)) (machine t y b (.eval dst))) :
    Pair d d' resume (machine (withMemory s m) x a (.eval (Meters fs src)))
      (machine s y b (.eval (Meters gs dst))) := by
  cases costs with
  | nil => exact done s live rfl
  | cons price rest => exact chargeAll matches' (.cons price rest) live done

end Decompiler.High.Outline
