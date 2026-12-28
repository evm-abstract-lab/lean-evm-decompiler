import Decompiler.High.Track.RepeatFacts
import Decompiler.High.Track.RepeatSteps
import Decompiler.High.Track.RepeatValues

/-!
Reuse an earlier successful read within a fixed buffer interval. Both
sides still charge the original access, including memory expansion.
-/
namespace Decompiler.High.Track.Repeat
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private valuesRetains from Decompiler.High.Track.RepeatValues

/-- A successful evaluation of the source installs the same scalar on
    both machines. A failed source read need not supply an alias. The
    postcondition is tied to these exact locals and this memory. -/
theorem Delivers.reuse {q r : Facts.Context} {n j cap : Nat} {fs : List Fee}
    {e : EvmLang.High.Expr} (ok : admissible true cap e = true)
    (record : ∀ {m x vs}, Facts.Holds q m x → result m x (.meter fs e) = some vs →
      vs.length = [n].length → Facts.Holds r m ([n].zip vs ++ x))
    (old : (n,j) ∈ r.aliases) (ne : j ≠ n) :
    Delivers (Facts.Holds q) (Facts.Holds r) [n] (.meter fs e) (.meter fs (.var j)) where
  run := by
    intro d d' s x y a b R live eq held next
    apply priced live eq
    intro t active same
    have left := evaluateWith (d := d) true x a active e ok
    cases hit : readTerm (image t true) x e with
    | none =>
      rw [hit] at left
      obtain ⟨_,path,ready,bad⟩ := left
      exact Outline.before path ⟨0,.nil _⟩ (Outline.stuck ready active bad)
    | some w =>
      have value : result t.memory x (.meter fs e) = some [w] := by
        rw [result]
        have shape : result t.memory x e =
            (fetch t.memory x e).map (fun v => [v]) := by
          cases e <;> try contradiction
          all_goals rfl
        rw [shape,show fetch t.memory x e = some w from hit]; rfl
      have stored : Facts.Holds r t.memory ((n,w)::x) := record (same.symm ▸ held) value rfl
      have read : y.lookup j = some w := (eq.present (valuesRetains j)).symm.trans
        (stored.before old ne)
      rw [hit] at left
      have right := evaluateWith (d := d') true y b active (.var j)
        (limit := j+1) (by simp [admissible])
      rw [readTerm,read] at right
      exact Outline.before left right (next active rfl stored)

end Decompiler.High.Track.Repeat
