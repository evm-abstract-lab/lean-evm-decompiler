import Decompiler.High.Track.RepeatSpec
import Decompiler.High.Track.Control
import Decompiler.High.Simplify.Sound

/-!
Checked changes confined to an effect-free interval. The two programs
keep the same ordered bindings and evaluate each charge in place. The
interval can occur inside a loop. Neither a saved check nor any local
fact escapes its lexical range or crosses a change to the buffer.
-/
namespace Decompiler.High.Track.Repeat
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured
open Outline (before beginBoth stuck)

variable {d d' : Document} {x y : Locals} {s : State} {a b : List Kont} {R : Machine → Machine → Prop}
    {P Q T : Pre} {e f u v c h i j : EvmLang.High.Expr} {fs : List Fee} {flag : Bool}

/-- The result of a successful prefix has the same private memory and
    the same new scopes on both machines. A later step may rely on a
    predicate proved only on this normal continuation. -/
def Leads (P Q : Pre) (src dst tail more : EvmLang.High.Expr) :=
  ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont} {R : Machine → Machine → Prop},
    s.isDone = false → Scope.agree {} x y → P s.memory x →
    (∀ {t : State} {l r : Locals} {left right : List Kont}, t.isDone = false →
      Scope.agree {} l r → LocalScopes x y a b l r left right → Q t.memory l →
      Pair d d' R (machine t l left (.eval tail)) (machine t r right (.eval more))) →
    Both d d' R (machine s x a (.eval src)) (machine s y b (.eval dst))

private theorem append {l r u v left right a' b'}
    (h : LocalScopes x y a b l r u v) (t : LocalScopes l r u v left right a' b') :
    LocalScopes x y a b left right a' b' := by
  induction t with
  | base => exact h
  | push xs _ ih => exact .push xs ih

theorem Leads.then (first : Leads P Q e f u v) (later : Leads Q T u v i j) :
    Leads P T e f i j := by
  intro d d' s x y a b R live eq pre next
  apply first live eq pre
  intro t l r left right active read enters facts
  obtain ⟨p,q,⟨_,one⟩,⟨_,two⟩,out⟩ := later (d := d) (d' := d') (a := left) (b := right)
    (R := R) active read facts (fun ready same more valid => next ready same (append enters more) valid)
  exact ⟨p,q,⟨_,one⟩,⟨_,two⟩,out⟩

theorem Leads.fragment (first : boundary e = true) (start : ∀ m x, P m x) (run : Leads P Q e f u v) :
    Fragment {} {} e f u v where
  statement := first
  runs := by
    intro d d' _ s live x y agree a b pre prior
    cases pre
    · apply run live agree (start _ _)
      intro t l r left right active _ scopes _
      exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,active,active,.success (.retainBlocks rfl rfl scopes)⟩
    · exact False.elim (Nat.not_lt_zero _ (prior rfl))

private theorem named (ids : List Nat) (vs : List Scalar) (len : vs.length = ids.length) :
    valuesFor (ids.map some) vs = vs ∧ added (ids.map some) vs = ids.zip vs := by
  constructor
  · unfold valuesFor
    split
    · rename_i wrong
      have length := congrArg List.length wrong
      simp at length len
      omega
    · rfl
  · induction ids generalizing vs with
    | nil => rfl
    | cons n ids ih =>
      cases vs with
      | nil => contradiction
      | cons v vs =>
        simp only [List.map_cons,added,List.zip_cons_cons,List.filterMap_cons,Option.map_some]
        exact congrArg (List.cons (n,v)) (ih vs (Nat.succ.inj len))

private theorem install {ids : List Nat} {vs : List Scalar} (live : s.isDone = false)
    (len : vs.length = ids.length) :
    d.step (machine s x (.bind (ids.map some) e :: a) (.values vs)) =
      some (machine s (ids.zip vs ++ x) (.pop (ids.zip vs).length :: a) (.eval e),[]) := by
  rw [step_live live,bindStep]
  obtain ⟨actual,placed⟩ := named ids vs len
  simp [actual,placed,guard,len]

/-- A pure calculation may teach the next guard a new value number.
    A native read can preserve earlier numbers without revealing its
    result. Both forms must execute at the original payment point. -/
structure Delivers (P Q : Pre) (ns : List Nat) (e : EvmLang.High.Expr)
    (target : EvmLang.High.Expr := e) : Prop where
  run : ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
      {R : Machine → Machine → Prop}, s.isDone = false → Scope.agree {} x y → P s.memory x →
    (∀ {t : State} {vs : List Scalar}, t.isDone = false → vs.length = ns.length →
      Q t.memory (ns.zip vs ++ x) → Pair d d' R (machine t x a (.values vs)) (machine t y b (.values vs))) →
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval target))

theorem Evaluates.deliver {ns : List Nat} (value : Evaluates e ns.length)
    (save : ∀ {m x vs}, P m x → result m x e = some vs → vs.length = ns.length →
      Q m (ns.zip vs ++ x)) : Delivers P Q ns e where
  run := by
    intro d d' s x y a b R live eq pre next
    apply value.run live eq
    intro t vs active mem hit len
    exact next active len (by rw [mem]; exact save pre hit len)

theorem Leads.bind {ns : List Nat} (value : Delivers P Q ns e f) :
    Leads P Q (.bind false (ns.map some) e u) (.bind false (ns.map some) f v) u v := by
  intro d d' s x y a b R live eq pre next
  apply beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
  apply value.run live eq pre
  intro t vs active len kept
  apply before (.one (install active len)) (.one (install active len))
  exact next active (eq.push (ns.zip vs) (fun _ _ => Nat.zero_le _)) (.push _ .base) kept

end Decompiler.High.Track.Repeat
