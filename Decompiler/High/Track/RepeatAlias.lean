import Decompiler.High.Track.RepeatCompare
import Decompiler.High.Track.RepeatGuards

/-! A copied local can decide a comparison before any guard has run.
    The table equates optional reads. Only a successful comparison
    supplies the two numeric operands. -/
namespace Decompiler.High.Track.Repeat.Facts
open EvmLang EvmLang.High EvmSemantics Simplify
open private name name_eq here Valid.aliases from Decompiler.High.Track.RepeatFacts
open private Compares eq ne lt gt le ge from Decompiler.High.Track.RepeatCompare

private theorem sameResult {q : Context} {i j : Nat} {op : String} {pass : Bool}
    {f : UInt256 → UInt256 → Bool} (same : name q.aliases i = name q.aliases j)
    (law : Compares op f) (self : ∀ v, f v v = pass) :
    Predicts (Holds q) (.apply op [] [.var i,.var j]) pass := by
  intro m x actual pre hit
  have valid := Valid.aliases (here pre)
  have reads : x.lookup i = x.lookup j := by
    rw [name_eq valid i,name_eq valid j,same]
  obtain ⟨u,v,left,right,out⟩ := (law ..).mp hit
  change (x.lookup i).bind Scalar.numeric = some u at left
  change (x.lookup j).bind Scalar.numeric = some v at right
  rw [reads,right] at left
  cases left
  exact out.symm.trans (self _)

/-- Only two local operands with the same protected representative
    qualify. The accepted arm must agree with the comparison. -/
def aliasComparison? (q : Context) (c : Expr) (pass : Bool) :
    Option (PLift (Predicts (Holds q) c pass)) :=
  if q.aliases.isEmpty then none else
  match c with
  | .apply op [] [.var i,.var j] =>
    if same : name q.aliases i = name q.aliases j ∧ name q.aliases i ∈ q.used then
      match op,pass with
      | "==",true => some ⟨sameResult same.1 eq (by simp)⟩
      | "!=",false => some ⟨sameResult same.1 ne (by simp)⟩
      | "<",false => some ⟨sameResult same.1 lt (by simp)⟩
      | ">",false => some ⟨sameResult same.1 gt (by simp)⟩
      | "<=",true => some ⟨sameResult same.1 le (by simp)⟩
      | ">=",true => some ⟨sameResult same.1 ge (by simp)⟩
      | _,_ => none
    else none
  | _ => none

open private rhs term from Decompiler.High.Track.RepeatFacts

/-- A fresh metered copy alone suffices, in either operand order.
    There is no entry in the table of observed comparisons. -/
theorem aliasComparison?_copy (fs : List Fee) {n i : Nat} (fresh : n ≠ i) :
    ∃ r, bind? initial [n] (.meter fs (.var i)) = some r ∧ r.val.tests = [] ∧
      ∀ a b, (a = n ∧ b = i) ∨ (a = i ∧ b = n) →
        let hit := fun op pass =>
          (aliasComparison? r.val (.apply op [] [.var a,.var b]) pass).isSome = true
        hit "==" true ∧ hit "!=" false ∧ hit "<" false ∧ hit ">" false ∧
          hit "<=" true ∧ hit ">=" true := by
  have copy : ∃ r, bind? initial [n] (.meter fs (.var i)) = some r ∧
      r.val.tests = [] ∧ r.val.aliases = [(n,i)] ∧ i ∈ r.val.used := by
    unfold bind?
    dsimp only
    split
    · refine ⟨_,rfl,rfl,rfl,?_⟩
      change i ∈ (initial.used.insert i).insertMany [n]
      simp
    · rename_i miss
      simp [rhs,term,initial,name,Ne.symm fresh] at miss
  obtain ⟨r,bound,empty,aliases,used⟩ := copy
  refine ⟨r,bound,empty,?_⟩
  intro a b order
  rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [aliasComparison?,aliases,name,beq_eq_false_iff_ne.mpr (Ne.symm fresh),used]

end Decompiler.High.Track.Repeat.Facts
