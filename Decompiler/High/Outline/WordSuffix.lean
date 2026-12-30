import Decompiler.High.Outline.WordSeed
import Decompiler.High.Outline.Return

/-!
The suffix may use both the original call arguments and the completed
copy. Its memory reads see the latest image. The source keeps the
loop's three words on its stack until the continuation returns or
jumps. The caller no longer needs any of them in the new program.
-/
namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

def hidden (q : Scope) (j : Nat) := ScopeAfter q [j,j+1,j+2] []

/-- In the caller the end of a constant-sized destination may already
    have been folded. The copy function receives both original words. -/
def endOperand (window : Bool) (args : List Expr) : Option EndOperand.Binding :=
  match window,args with
  | true,[_,.literal (.uint dst),.literal (.uint size)] =>
    some ⟨size.add dst,.apply "+" [] [.var 3,.var 2]⟩
  | _,_ => none

structure Suffix (q : Scope) (j : Nat) (args : List Expr) (ls : List Line) where
  generated : Body (seedNames j args) ls
  results : Results (hidden q j) ls generated.finalNames
  stores : writes ls = true
  window : Bool

variable {q : Scope} {j : Nat} {args : List Expr} {ls : List Line} {d d' : Document} {s : State}
  {x y : Locals} {a b : List Kont} {u v : Expr}

def suffix? (q : Scope) (j : Nat) (args : List Expr) (ls : List Line) (live : List Nat) (window : Bool) :
    Option (Suffix q j args ls) := do
  if stores : writes ls then
    let gen ← lower (seedNames j args) ls
    let out ← results? (hidden q j) ls gen.finalNames live
    return ⟨gen,out,stores,window⟩
  else none

def Suffix.tail (p : Suffix q j args ls) :=
  blockWithEnd (endOperand p.window args) p.generated.lines (yieldValues p.results.selected)

private def saved (w : Words) (m : ByteArray) (z : Locals) :=
  w.locals 12 ((15,contents m)::z)

/-- The initial arguments remain below the loop results. The additions
    use the original machine word operation, including wraparound. -/
private theorem capturedEnd {im : Option Scalar} {input : Words}
    (window : Bool) (j : Nat) (w : Words) (m initial : ByteArray)
    (read : readTerms im x args = some input.values) :
    EndOperand.Known (endOperand window args) (seedNames j args).next
      (saved w m (params input initial)) := by
  intro p ok
  unfold endOperand at ok
  split at ok <;> try contradiction
  rename_i src dst size
  cases ok
  obtain ⟨a,b,c⟩ := input
  cases first : readTerm im x src <;> simp [Words.values,readTerms,readTerm,first] at read
  obtain ⟨rfl,rfl,rfl⟩ := read
  constructor
  · intro n lo
    simp [seedNames] at lo
    simp [simple,admissible,admissibleList,show unaryOutput "+" [] = true from rfl,
      show 3 < n by omega,show 2 < n by omega]
  · rfl

theorem Suffix.run {im : Option Scalar} {input : Words} (p : Suffix q j args ls) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (live : s.isDone = false) (m : ByteArray) (w : Words) (initial : ByteArray)
    (read : readTerms im x args = some input.values) :
    Pair d d' (Resume q p.results.next x y a b u v)
      (machine (withMemory s m) x (.bind (names j) (block ls u)::a) (.values w.values))
      (machine s (params input initial) (.bind slots p.tail::.restore y::continuation p.results v::b)
        (.values (w.values ++ [contents m]))) := by
  let old := w.locals j x
  let new := saved w m (params input initial)
  have left : d.step (machine (withMemory s m) x (.bind (names j) (block ls u)::a) (.values w.values)) =
      some (machine (withMemory s m) old (.pop 3::a) (.eval (block ls u)),[]) := by
    rw [step_live (show (withMemory s m).isDone = false from live)]; rfl
  have right : d'.step (machine s (params input initial) (.bind slots p.tail::.restore y::continuation p.results v::b)
      (.values (w.values ++ [contents m]))) = some
        (machine s new (.pop 4::.restore y::continuation p.results v::b) (.eval p.tail),[]) := by
    rw [step_live live]; rfl
  apply before (.one left) (.one right)
  have ext : Extension q (hidden q j) (w.locals j []) [] :=
    restored (Scope.tracks_table active) clean rfl (by simp) (by simp) (by simp)
  apply p.generated.lowered.runWithEnd (capturedEnd p.window j w m initial read) live
    (seedMatch j w m initial read) false (by simp)
  intro t ready _ xs env mem bound _ matched
  exact finishWith p.results ready bound (fun h => by rw [p.stores] at h; contradiction)
    matched p.generated.lines.length [4] (fun _ suffix => Resume.hiddenBlock ext suffix)

end Decompiler.High.Outline.WordLoop
