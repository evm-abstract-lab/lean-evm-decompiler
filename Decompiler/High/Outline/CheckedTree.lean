import Decompiler.High.Outline.CheckedGuard
import Decompiler.High.Outline.CheckedFinish

/-!
A shared decision can return either a single value or an empty revert.
A pure helper cannot revert. Encode its result as a value and a success
flag, then let the caller perform the original exit. A rejection is
terminal in the source, even under nested bindings and sequences.
Only the pure computation and charges up to that exit run in the helper.
-/
namespace Decompiler.High.Outline.Checked
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open Selection

abbrev failed := Expr.tuple [.literal (.uint 0),.literal (.boolean false)]

inductive Denied (ρ : Names) : Expr → Expr → Prop where
  | bail {fs gs} : Prices ρ fs gs → Denied ρ (Meters fs reject) (Meters gs failed)

inductive Tree (image : Bool) : Names → Expr → Expr → Prop where
  | value {ρ e} (v : Term image ρ e) :
      Tree image ρ e (.tuple [v.term,.literal (.boolean true)])
  | failure {ρ} : Tree image ρ reject failed
  | priced {ρ f fs gs a b} : Prices ρ (f::fs) gs → Tree image ρ a b →
      Tree image ρ (.meter (f::fs) a) (Meters gs b)
  | bind {ρ ns e v a b} (names : Binding ρ ns) :
      Leaf image ρ e v → Tree image names.out a b →
      Tree image ρ (.bind false ns e a) (.bind false names.target v b)
  | cut {ρ c f fs gs yes no ok bad} (test : Term image ρ c) :
      Prices ρ (f::fs) gs → Denied ρ no bad → Tree image ρ yes ok →
      Tree image ρ (.seq (.meter (f::fs) (.branch c (.literal .unit) no)) yes)
        (Meters gs (.branch (invert test.term) bad ok))
  | fork {ρ c a b x y} (test : Term image ρ c) : Tree image ρ a x → Tree image ρ b y →
      Tree image ρ (.branch c a b) (.branch test.term x y)

inductive Choice (image : Bool) (ρ : Names) : Expr → Expr → Prop where
  | choose {c a b x y} (test : Term image ρ c) : Tree image ρ a x → Tree image ρ b y →
      Choice image ρ (.branch c a b) (.branch test.term x y)

private def denied (ρ : Names) : (e : Expr) → Option {v : Expr // Denied ρ e v}
  | .meter (f::fs) e => do
    let ⟨gs,bills⟩ ← liftPrices ρ (f::fs)
    if same : e = reject then return ⟨Meters gs failed,by rw [same]; exact .bail bills⟩
    else none
  | e =>
    if same : e = reject then some ⟨failed,by rw [same]; exact .bail .nil⟩
    else none

private def transform (image : Bool) (ρ : Names) :
    (e : Expr) → Option {v : Expr // Tree image ρ e v}
  | .meter (f::fs) e => do
    let ⟨gs,bills⟩ ← liftPrices ρ (f::fs)
    let ⟨v,body⟩ ← transform image ρ e
    return ⟨Meters gs v,.priced bills body⟩
  | .bind false ns e u => do
    let names := bindings ρ ns
    let ⟨v,rhs⟩ ← leaf image ρ e
    let ⟨b,body⟩ ← transform image names.out u
    return ⟨.bind false names.target v b,.bind names rhs body⟩
  | .branch c a b => do
    let test ← term image ρ c
    let ⟨x,left⟩ ← transform image ρ a
    let ⟨y,right⟩ ← transform image ρ b
    return ⟨.branch test.term x y,.fork test left right⟩
  | .seq (.meter (f::fs) (.branch c (.literal .unit) no)) yes => do
    let test ← term image ρ c
    let ⟨gs,bills⟩ ← liftPrices ρ (f::fs)
    let ⟨bad,exit⟩ ← denied ρ no
    let ⟨ok,body⟩ ← transform image ρ yes
    return ⟨Meters gs (.branch (invert test.term) bad ok),.cut test bills exit body⟩
  | e => do
    if same : e = reject then return ⟨failed,by rw [same]; exact .failure⟩
    let v ← term image ρ e
    return ⟨.tuple [v.term,.literal (.boolean true)],.value v⟩
termination_by structural e => e

def lower (image : Bool) (ρ : Names) : (e : Expr) → Option {v : Expr // Choice image ρ e v}
  | .branch c a b => do
    let test ← term image ρ c
    let ⟨x,left⟩ ← transform image ρ a
    let ⟨y,right⟩ ← transform image ρ b
    return ⟨.branch test.term x y,.choose test left right⟩
  | _ => none

end Decompiler.High.Outline.Checked
