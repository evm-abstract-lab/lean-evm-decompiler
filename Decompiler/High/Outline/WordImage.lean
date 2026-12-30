import Decompiler.High.Outline.WordOuter

/-!
When every caller discards both cursors and the remaining size, the
helper returns only the final buffer. The caller installs it directly
and continues with all three source names hidden.
-/
namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

open private runPrices from Decompiler.High.Outline.Invoke

def imageDecl (id : Nat) (c : Template) := extended id c [.bytes] (.var 15)

def Site.imageUse (p : Site) (id : Nat) (fees : List Fee) (v : Expr) :=
  Expr.seq (.setBuffer (.invoke id (.meter fees .buffer::p.args))) v

private theorem projectImage {d : Document} {s : State} {y z : Locals} {b : List Kont}
    (live : s.isDone = false) (buf : ByteArray) (w : Words) :
    Silent d (machine s z (.bind slots (.var 15)::.restore y::b) (.values (w.values ++ [contents buf])))
      (machine s y b (.values [contents buf])) := by
  let env := w.locals 12 ((15,contents buf)::z)
  let ks := Kont.pop 4::.restore y::b
  refine (Silent.one (b := machine s env ks (.eval (.var 15))) ?_).then
    ((Silent.one (b := machine s env ks (.values [contents buf])) ?_).then
      ((Silent.one (b := machine s z (.restore y::b) (.values [contents buf])) ?_).then
        (.one (restoreStep live))))
  all_goals rw [step_live live]; rfl

private theorem finishImage {d d' : Document} {q : Scope} {s : State} {x y : Locals}
    {a b : List Kont} {j : Nat} {u v : Expr} (active : q.table ≠ [])
    (clean : q.subst.isEmpty = true) (live : s.isDone = false) (buf : ByteArray) (w : Words) (z : Locals) :
    Pair d d' (Resume q (ScopeAfter q [j,j+1,j+2] []) x y a b u v)
      (machine (withMemory s buf) x (.bind (names j) u::a) (.values w.values))
      (machine s z (.bind slots (.var 15)::.restore y::.setBuffer::.next v::b)
        (.values (w.values ++ [contents buf]))) := by
  have ext : Extension q (ScopeAfter q [j,j+1,j+2] []) (w.locals j []) [] :=
    restored (Scope.tracks_table active) clean rfl (by simp) (by simp) (by simp)
  have ready : (withMemory s buf).isDone = false := live
  have bind : d.step (machine (withMemory s buf) x (.bind (names j) u::a) (.values w.values)) =
      some (machine (withMemory s buf) (w.locals j x) (.pop 3::a) (.eval u),[]) := by
    rw [step_live ready]; rfl
  have put : d'.step (machine s y (.setBuffer::.next v::b) (.values [contents buf])) =
      some (machine (withMemory s buf) y (.next v::b) (.values [.unit]),[]) := by
    rw [step_live live]
    change some (machine (withMemory s ⟨buf.data.toList.toArray⟩) y (.next v::b) (.values [.unit]),[]) = _
    simp
  have resume : d'.step (machine (withMemory s buf) y (.next v::b) (.values [.unit])) =
      some (machine (withMemory s buf) y b (.eval v),[]) := by rw [step_live ready]; rfl
  exact ⟨_,_,.one bind,(projectImage live buf w).then ((Silent.one put).then (.one resume)),
    ready,ready,.success (.hiddenTuple ext)⟩

/-- Charge the caller's fees before sampling the buffer. Both prepared
    and fresh sequences enter the setter before evaluating the call. -/
theorem Site.imageOnly {q : Scope} (p : Site) (id j : Nat) (fees : List Fee)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (safe : p.safe q = true) (bill : fees.all q.keepFee = true)
    (found : q.table.find? (·.name == id) = some (imageDecl id p.template)) (u v : Expr) :
    Fragment q (ScopeAfter q [j,j+1,j+2] []) (.bind false (names j) (.meter fees p.source) u)
      (p.imageUse id fees v) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    let call := Expr.invoke id (.meter fees .buffer::p.args)
    let left := machine s x (.bind (names j) u::a) (.eval (.meter fees p.source))
    let right := machine s y (.setBuffer::.next v::b) (.eval call)
    have bind : d.step (machine s x a (.eval (.bind false (names j) (.meter fees p.source) u))) =
        some (left,[]) := by rw [step_live live]; rfl
    have start : d'.step (machine s y (.next v::b) (.eval (.setBuffer call))) =
        some (right,[]) := by rw [step_live live]; rfl
    suffices run : Pair d d' (Resume q (ScopeAfter q [j,j+1,j+2] []) x y a b u v) left right by
      cases pre with
      | true => exact beginBoth bind start run
      | false =>
        have enter : d'.step (machine s y b (.eval (p.imageUse id fees v))) =
            some (machine s y (.next v::b) (.eval (.setBuffer call)),[]) := by rw [step_live live]; rfl
        exact beginBoth bind enter (before ⟨0,.nil _⟩ (.one start) run)
    apply before ⟨0,.nil _⟩ (toBuffer p id live (.meter fees .buffer))
    apply runPrices live agree bill
    intro t running
    have weaken {r old new} (h : Both d d' r old new) : Pair d d' r old new := by
      obtain ⟨_,_,⟨_,l⟩,⟨_,r⟩,done⟩ := h
      exact ⟨_,_,⟨_,l⟩,⟨_,r⟩,done⟩
    apply weaken
    apply enterBufferNext p id [.bytes] (.var 15) running agree safe (by rw [← table]; exact found)
    intro args _
    apply runLocal (s := t) (m := t.memory) (env := params args t.memory) p.template p.base args running
    intro z ready buf out
    exact finishImage active clean ready buf out (params args t.memory)

end Decompiler.High.Outline.WordLoop
