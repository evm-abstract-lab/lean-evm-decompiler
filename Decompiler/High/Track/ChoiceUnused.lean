import Decompiler.High.Track.ChoiceJoin

/-!
A caller that does not repeat the selection can use the same
three-result helper by ignoring the Boolean. A wildcard does not
allocate a local. The original two names and their order are intact.
-/
namespace Decompiler.High.Track.Choice
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Decompiler.High.Track.Repeat.install from Decompiler.High.Track.RepeatSteps

structure Unused where
  n : Nat
  m : Nat
  fs : List Fee
  pick : Pick n
  yes : List Nat
  no : List Nat

namespace Unused
variable (j : Unused)

def original (u : Expr) : Expr :=
  .bind false [some j.n,some j.m] (.meter j.fs (j.pick.body false j.yes j.no)) u

def changed (v : Expr) : Expr :=
  .bind false [some j.n,some j.m,none] (.meter j.fs (j.pick.body true j.yes j.no)) v

theorem fragment (u v : Expr) :
    Fragment {} {} (j.original u) (j.changed v) u v where
  statement := rfl
  runs := by
    intro d d' _ s live x y eq a b pre prior
    cases pre with
    | true => exact False.elim (Nat.not_lt_zero _ (prior rfl))
    | false =>
      unfold original changed
      apply Outline.beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
      apply Repeat.priced live eq
      intro t active _
      apply j.pick.first j.yes j.no active eq
      intro q bit i h ready _
      have install : d'.step (machine q y (.bind [some j.n,some j.m,none] v::b)
          (.values [i,h,.boolean bit])) =
          some (machine q ((j.n,i)::(j.m,h)::y) (.pop 2::b) (.eval v),[]) := by
        rw [step_live ready,Simplify.bindStep]
        rfl
      apply Outline.before (.one (Decompiler.High.Track.Repeat.install
        (ids := [j.n,j.m]) (vs := [i,h]) ready rfl)) (.one install)
      exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,ready,ready,
        .success (.retainBlocks rfl rfl (.push [(j.n,i),(j.m,h)] .base))⟩

end Unused
end Decompiler.High.Track.Choice
