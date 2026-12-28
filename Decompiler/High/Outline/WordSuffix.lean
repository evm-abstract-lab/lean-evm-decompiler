import Decompiler.High.Outline.WordEntry
import Decompiler.High.Outline.Return

/-!
A suffix which reads only the completed copy, its two cursors and
remaining size can run inside the copy helper. Every read and write
sees the latest image. The source keeps the loop's three words on its
stack until the continuation returns or jumps. None of them escapes
the helper on the target side.
-/
namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

def suffixNames (j : Nat) : Names := ⟨[(j,12),(j+1,13),(j+2,14)],15,16,true⟩
def hidden (q : Scope) (j : Nat) := ScopeAfter q [j,j+1,j+2] []

structure Suffix (q : Scope) (j : Nat) (ls : List Line) where
  generated : Body (suffixNames j) ls
  results : Results (hidden q j) ls generated.finalNames
  stores : writes ls = true

variable {q : Scope} {j : Nat} {ls : List Line} {d d' : Document} {s : State}
  {x y : Locals} {a b : List Kont} {u v : Expr}

def suffix? (q : Scope) (j : Nat) (ls : List Line) (live : List Nat) :
    Option (Suffix q j ls) := do
  if stores : writes ls then
    let gen ← lower (suffixNames j) ls
    let out ← results? (hidden q j) ls gen.finalNames live
    return ⟨gen,out,stores⟩
  else none

def Suffix.tail (p : Suffix q j ls) := block p.generated.lines (yieldValues p.results.selected)

private def saved (w : Words) (m : ByteArray) (z : Locals) :=
  w.locals 12 ((15,contents m)::z)

private theorem available (j : Nat) (x z : Locals) (w : Words) (m : ByteArray) :
    Matches (suffixNames j) (w.locals j x) (saved w m z) m where
  buffer := fun _ => rfl
  bound := fun _ => by simp [suffixNames]
  lookup := by
    intro n k seen
    by_cases a : n = j
    · subst n
      simp [suffixNames] at seen
      subst k
      exact ⟨by simp [suffixNames],_,by simp [Words.locals],rfl⟩
    by_cases b : n = j+1
    · subst n
      simp [suffixNames,List.lookup,beq_eq_false_iff_ne.mpr a] at seen
      subst k
      exact ⟨by simp [suffixNames],_,by simp [Words.locals,List.lookup,beq_eq_false_iff_ne.mpr a],rfl⟩
    simp [suffixNames,List.lookup,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b] at seen
    split at seen <;> try contradiction
    rename_i hit
    cases seen
    exact ⟨by simp [suffixNames],_,by simp [Words.locals,List.lookup,hit,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b],rfl⟩

theorem Suffix.run (p : Suffix q j ls) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (live : s.isDone = false) (m : ByteArray) (w : Words) (z : Locals) :
    Pair d d' (Resume q p.results.next x y a b u v)
      (machine (withMemory s m) x (.bind (names j) (block ls u)::a) (.values w.values))
      (machine s z (.bind slots p.tail::.restore y::continuation p.results v::b)
        (.values (w.values ++ [contents m]))) := by
  let old := w.locals j x
  let new := saved w m z
  have left : d.step (machine (withMemory s m) x (.bind (names j) (block ls u)::a) (.values w.values)) =
      some (machine (withMemory s m) old (.pop 3::a) (.eval (block ls u)),[]) := by
    rw [step_live (show (withMemory s m).isDone = false from live)]; rfl
  have right : d'.step (machine s z (.bind slots p.tail::.restore y::continuation p.results v::b)
      (.values (w.values ++ [contents m]))) = some
        (machine s new (.pop 4::.restore y::continuation p.results v::b) (.eval p.tail),[]) := by
    rw [step_live live]; rfl
  apply before (.one left) (.one right)
  have ext : Extension q (hidden q j) (w.locals j []) [] :=
    restored (Scope.tracks_table active) clean rfl (by simp) (by simp) (by simp)
  apply p.generated.lowered.run live (available j x z w m) false (by simp)
  intro t ready _ xs env mem bound _ matched
  exact finishWith p.results ready bound (fun h => by rw [p.stores] at h; contradiction)
    matched p.generated.lines.length [4] (fun _ suffix => Resume.hiddenBlock ext suffix)

end Decompiler.High.Outline.WordLoop
