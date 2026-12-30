import Decompiler.High.Track.ChoiceSlots
import Decompiler.High.Simplify.Rewrite

/-!
Replace a repeated pair with a charge on the first choice bit. An
intervening guard can still exit before the second computation. Its
normal continuation has the same buffer, so the first successful reads
remain available. The replacement refreshes both lexical scopes.
-/
namespace Decompiler.High.Track.Choice
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before beginBoth)
open private Decompiler.High.Track.Repeat.install from Decompiler.High.Track.RepeatSteps
open private Decompiler.High.Simplify.enter Decompiler.High.Simplify.resumePrices
  from Decompiler.High.Simplify.Prices

structure Guard (bit : Nat) where
  fees : List Fee
  test : Expr
  pass : Bool
  exit : Expr
  ok : admissible true bit test = true
  stops : Closed bit exit
  prices : fees.all (independent bit) = true

structure Join where
  slots : Slots
  pick : Pick slots.first
  first : List Fee
  second : List Fee
  beforeYes : List Nat
  beforeNo : List Nat
  afterYes : List Nat
  afterNo : List Nat
  check : Option (Guard slots.bit)
  ok : second.all (independent slots.bit) = true

namespace Join
variable (j : Join) {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {w z : Scalar} {flag : Bool} {u v : Expr} {R : Machine → Machine → Prop}

def middle (e : Expr) : Expr :=
  match j.check with
  | none => e
  | some g => .seq (.meter g.fees (guardArm g.test g.pass g.exit)) e

def original (u : Expr) : Expr :=
  .bind false [some j.slots.first,some j.slots.second]
    (.meter j.first (j.pick.body false j.beforeYes j.beforeNo))
    (j.middle (.bind false [some j.slots.bit,some j.slots.last]
      (.meter j.second (j.pick.body false j.afterYes j.afterNo)) u))

def cost : List Fee := j.second ++ schedule j.slots.bit j.afterYes j.afterNo

def changed (v : Expr) : Expr :=
  .bind false [some j.slots.first,some j.slots.second,some j.slots.bit]
    (.meter j.first (j.pick.body true j.beforeYes j.beforeNo))
    (j.middle (payFirst j.cost v))

private theorem cross (live : s.isDone = false) (eq : Apart j.slots.bit x y)
    (next : ∀ {t : State}, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.eval u)) (machine t y b (.eval v))) :
    Pair d d' R (machine s x a (.eval (j.middle u))) (machine s y b (.eval (j.middle v))) := by
  unfold middle
  cases j.check with
  | none => exact next live rfl
  | some g => exact guarded g.ok g.stops g.prices live eq next

private theorem secondChoice (live : s.isDone = false) (eq : Scope.agree {} x y)
    (found : Found j.pick s x flag w z) :
    Pair d d' (Resume {} j.slots.next x y a b u v)
      (machine s (j.slots.prior w z ++ x) (.pop 2::a)
        (.eval (.bind false [some j.slots.bit,some j.slots.last]
          (.meter j.second (j.pick.body false j.afterYes j.afterNo)) u)))
      (machine s (j.slots.current w z flag ++ y) (.pop 3::b) (.eval (payFirst j.cost v))) := by
  let l := j.slots.prior w z ++ x
  let r := j.slots.current w z flag ++ y
  let names := [some j.slots.bit,some j.slots.last]
  let orig : Expr := .meter j.second (j.pick.body false j.afterYes j.afterNo)
  have enter : Silent d (machine s l (.pop 2::a) (.eval (.bind false names orig u)))
      (machine s l (.bind names u::.pop 2::a) (.eval orig)) := by
    apply Silent.one; rw [step_live live]; rfl
  apply before enter (Decompiler.High.Simplify.enter live j.cost v r (.pop 3::b))
  have fields : ∃ more inner, pending j.cost (feeOperand v) = (more,inner) := ⟨_,_,rfl⟩
  obtain ⟨more,inner,shape⟩ := fields
  have prices : appendPrices j.cost (feeOperand v) =
      .meter (j.second ++ (schedule j.slots.bit j.afterYes j.afterNo ++ more)) inner := by
    unfold appendPrices
    rw [shape]
    simp only [cost,List.append_assoc]
  rw [prices]
  apply (Prices.keep (j.slots.apart w z flag eq) j.ok).prefix live
  intro t active mem
  have again := found.preserve mem (j.slots.earlier (x := x) w z)
  apply Pick.repeat j.afterYes j.afterNo active again (j.slots.readBit w z flag)
  intro q ready
  have finish := Decompiler.High.Track.Repeat.install (d := d) (ids := [j.slots.bit,j.slots.last])
    (vs := [w,z]) (e := u) (x := l) (a := .pop 2::a) ready rfl
  apply before (.one finish) (Decompiler.High.Simplify.resumePrices ready (afterPrices shape))
  refine ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,ready,ready,.success ?_⟩
  exact .prepaidBlocks 2 2 (j.slots.extend w z flag) rfl (Nat.succ_pos _)

theorem fragment (u v : Expr) :
    Fragment {} j.slots.next (j.original u) (j.changed v) u v where
  statement := rfl
  runs := by
    intro d d' _ s live x y eq a b pre prior
    cases pre with
    | true => exact False.elim (Nat.not_lt_zero _ (prior rfl))
    | false =>
      unfold original changed
      apply beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
      apply Repeat.priced live eq
      intro t active _
      apply j.pick.first j.beforeYes j.beforeNo active eq
      intro r bit i h ready found
      apply before (.one (Decompiler.High.Track.Repeat.install
        (ids := [j.slots.first,j.slots.second]) (vs := [i,h]) ready rfl))
        (.one (Decompiler.High.Track.Repeat.install
          (ids := [j.slots.first,j.slots.second,j.slots.bit]) (vs := [i,h,.boolean bit]) ready rfl))
      apply j.cross ready (j.slots.apart i h bit eq)
      intro q final mem
      exact j.secondChoice final eq (found.preserve mem (fun _ _ => rfl))

end Join
end Decompiler.High.Track.Choice
