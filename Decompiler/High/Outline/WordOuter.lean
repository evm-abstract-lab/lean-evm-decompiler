import Decompiler.High.Outline.WordEntry
import Decompiler.High.Outline.WordRun
import Decompiler.High.Outline.Invoke

/-!
Bind the three loop results and the returned bytes in the caller's
existing binding. The successor sees the three words, while the fourth
name is used only to install the new buffer.
-/
namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

open private covered mem_hide from Decompiler.High.Outline.Results
open private storeImage from Decompiler.High.Outline.Return
open private runPrices from Decompiler.High.Outline.Invoke

def outerNext (q : Scope) (j tmp : Nat) :=
  ScopeAfter q [j,j+1,j+2,tmp] [j,j+1,j+2]

/-- The invocation enters the argument list silently, even when a preceding
    contraction has already entered the binding and the first fee can fail. -/
def Site.outerArg (p : Site) (id j tmp : Nat) (fees : List Fee) (v : Expr) : Expr :=
  .bind false (names j ++ [some tmp]) (.invoke id (.meter fees .buffer::p.args))
    (.seq (.setBuffer (.var tmp)) v)

variable {q : Scope} {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {j tmp : Nat} {u v : Expr}

private theorem outerExtension (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (clear : q.clear (names j) = true) (hidden : q.visible tmp = false)
    (out : Words) (buf : ByteArray) :
    Extension q (outerNext q j tmp) (out.locals j []) (out.locals j [(tmp,contents buf)]) := by
  refine ⟨rfl,Nat.le_max_left ..,?_,fun _ mem => covered q mem,by simp [Words.locals],?_⟩
  · intro n mem
    apply covered q
    exact List.mem_append_left [tmp] (show n ∈ [j,j+1,j+2] from mem)
  intro old new agree
  have missing (n : Nat) := Std.HashMap.getElem?_eq_none (Std.HashMap.not_mem_of_isEmpty (a := n) clean)
  have extra : q.agree old ((tmp,contents buf)::new) := by
    intro n
    by_cases eq : n = tmp
    · subst n; simp [missing,hidden]
    · simpa [missing,List.lookup,beq_eq_false_iff_ne.mpr eq] using agree n
  have safe : ∀ n ∈ (out.locals j []).map Prod.fst, q.limit ≤ n := by
    simpa [Words.locals,Scope.clear,names] using clear
  intro n
  have same := extra.push _ safe n
  have used := Scope.tracks_table active
  simp only [Simplify.Scope.extend,used,if_true,missing] at same
  simp only [outerNext,ScopeAfter,Std.HashMap.getElem?_empty]
  intro ok
  apply same
  have visible : (n ∈ q.names ∧ n ∉ [j,j+1,j+2,tmp]) ∨ n ∈ [j,j+1,j+2] := by
    simpa [Scope.visible,Scope.tracks,active,mem_hide] using ok
  have kept : n ∈ q.names ∨ n ∈ [j,j+1,j+2] := visible.imp And.left id
  simpa [Scope.visible,Scope.tracks,active,Words.locals] using kept

private def afterCall (j tmp : Nat) (v : Expr) : Kont :=
  .bind (names j ++ [some tmp]) (.seq (.setBuffer (.var tmp)) v)

private theorem finishOuter (live : s.isDone = false) (small : tmp < j)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (clear : q.clear (names j) = true) (hidden : q.visible tmp = false)
    (buf : ByteArray) (out : Words) :
    Pair d d' (Resume q (outerNext q j tmp) x y a b u v)
      (machine (withMemory s buf) x (.bind (names j) u::a) (.values out.values))
      (machine s y (afterCall j tmp v::b) (.values (out.values ++ [contents buf]))) := by
  let xs := out.locals j []
  let ys := out.locals j [(tmp,contents buf)]
  have read : (ys++y).lookup tmp = some (contents buf) := by
    simp (disch := omega) [ys,Words.locals,List.lookup,beq_eq_false_iff_ne.mpr]
  have old : d.step (machine (withMemory s buf) x (.bind (names j) u::a) (.values out.values)) =
      some (machine (withMemory s buf) (xs++x) (.pop 3::a) (.eval u),[]) := by
    rw [step_live (show (withMemory s buf).isDone = false from live)]; rfl
  have new : d'.step (machine s y (afterCall j tmp v::b) (.values (out.values ++ [contents buf]))) =
      some (machine s (ys++y) (.pop 4::b) (.eval (.seq (.setBuffer (.var tmp)) v)),[]) := by
    rw [step_live live]; rfl
  exact ⟨_,_,.one old,(Silent.one new).then (storeImage live read),live,live,
    .success (.grouped (outerExtension active clean clear hidden out buf))⟩

private theorem runOuter (p : Site) (id : Nat) (live : s.isDone = false) (agree : q.agree x y)
    (safe : p.safe q = true) (found : d'.functions.find? (·.name == id) = some (declaration id p.template))
    (small : tmp < j) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (clear : q.clear (names j) = true) (hidden : q.visible tmp = false) :
    Pair d d' (Resume q (outerNext q j tmp) x y a b u v)
      (machine s x (.bind (names j) u::a) (.eval p.source))
      (machine s y (.collect (.fn id) [] p.args::afterCall j tmp v::b) (.eval .buffer)) := by
  have weaken {r old new} (h : Both d d' r old new) : Pair d d' r old new := by
    obtain ⟨_,_,⟨_,l⟩,⟨_,r⟩,done⟩ := h
    exact ⟨_,_,⟨_,l⟩,⟨_,r⟩,done⟩
  apply weaken
  apply enterBuffer p id live agree safe found
  intro args
  apply runLoop (s := s) (m := s.memory) (env := params args s.memory) p.template p.base args live
  intro t running
  exact finishOuter running small active clean clear hidden

private theorem startOuter {outs : List (Option Nat)} {tail : Expr} {src dst : Expr} {rel : Machine → Machine → Prop} {right : Machine}
    (live : s.isDone = false) (pre : Bool)
    (step : d'.step (machine s y (.bind outs tail::b) (.eval dst)) = some (right,[]))
    (run : Pair d d' rel (machine s x (.bind (names j) u::a) (.eval src)) right) :
    Both d d' rel (machine s x a (.eval (.bind false (names j) src u)))
      (Prepared s y b (.bind false outs dst tail) pre) := by
  have bind : d.step (machine s x a (.eval (.bind false (names j) src u))) =
      some (machine s x (.bind (names j) u::a) (.eval src),[]) := by rw [step_live live]; rfl
  cases pre with
  | true => exact beginBoth bind step run
  | false =>
    have start : d'.step (machine s y b (.eval (.bind false outs dst tail))) =
        some (machine s y (.bind outs tail::b) (.eval dst),[]) := by rw [step_live live]; rfl
    exact beginBoth bind start (before ⟨0,.nil _⟩ (.one step) run)

theorem startPaid {outs : List (Option Nat)} {tail : Expr} {rel : Machine → Machine → Prop}
    (p : Site) (id : Nat) (fees : List Fee) (live : s.isDone = false) (pre : Bool)
    (agree : q.agree x y) (bill : fees.all q.keepFee = true)
    (more : ∀ t : State, t.isDone = false → Pair d d' rel
      (machine t x (.bind (names j) u::a) (.eval p.source))
      (machine t y (.collect (.fn id) [] p.args::.bind outs tail::b) (.eval .buffer))) :
    Both d d' rel (machine s x a (.eval (.bind false (names j) (.meter fees p.source) u)))
      (Prepared s y b (.bind false outs (.invoke id (.meter fees .buffer::p.args)) tail) pre) := by
  let ks := Kont.bind outs tail::b
  let head := Expr.meter fees .buffer
  have call : d'.step (machine s y ks (.eval (.invoke id (head::p.args)))) =
      some (machine s y ks (.args (.fn id) [] (head::p.args)),[]) := by rw [step_live live]; rfl
  have take : d'.step (machine s y ks (.args (.fn id) [] (head::p.args))) =
      some (machine s y (.collect (.fn id) [] p.args::ks) (.eval head),[]) := by rw [step_live live]; rfl
  apply startOuter live pre call
  exact before ⟨0,.nil _⟩ (.one take) (runPrices live agree bill more)

/-- Keep every front fee in the caller, before the buffer sample and before
    the remaining arguments. This placement allows any retained fee list. -/
theorem Site.shareOuterArg (p : Site) (id j tmp : Nat) (fees : List Fee)
    (small : tmp < j) (hidden : q.visible tmp = false) (clear : q.clear (names j) = true)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (safe : p.safe q = true) (bill : fees.all q.keepFee = true)
    (found : q.table.find? (·.name == id) = some (declaration id p.template))
    (u v : Expr) :
    Fragment q (outerNext q j tmp) (.bind false (names j) (.meter fees p.source) u)
      (p.outerArg id j tmp fees v) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    apply startPaid p id fees live pre agree bill
    intro t running
    exact runOuter p id running agree safe (by rw [← table]; exact found)
      small active clean clear hidden

end Decompiler.High.Outline.WordLoop
