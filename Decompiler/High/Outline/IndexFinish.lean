import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.IndexModel
import Decompiler.High.Outline.IndexBoundary

namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

open private storeImage from Decompiler.High.Outline.Return

def nextScope (q : Scope) (j tmp : Nat) := ScopeAfter q [j,tmp] [j]
def receive (j tmp : Nat) (v : Expr) : Kont :=
  .bind [some j,some tmp] (.seq (.setBuffer (.var tmp)) v)

variable {q : Scope} {s : State} {d d' : Document} {x y z : Locals}
  {a b : List Kont} {u v : Expr} {j tmp : Nat} {R : Machine → Machine → Prop}

/-- Restore the caller, bind the loop result and install the returned image
    before handing control to the two successors. -/
theorem finishOuter (live : s.isDone = false)
    (small : tmp < j) (hidden : q.visible tmp = false) (clear : q.clear [some j] = true)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (w : Scalar) (mem : ByteArray) :
    Pair d d' (fun p t => R p t ∨ LoopExit q (nextScope q j tmp) x y a b u v p t)
      (machine (withMemory s mem) x (.bind [some j] u::a) (.values [w]))
      (machine s z (.restore y::receive j tmp v::b) (.values [w,contents mem])) := by
  let ys : Locals := [(j,w),(tmp,contents mem)]
  have read : (ys++y).lookup tmp = some (contents mem) := by
    simp [ys,List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt small)]
  have bind : d'.step (machine s y (receive j tmp v::b) (.values [w,contents mem])) =
      some (machine s (ys++y) (.pop 2::b) (.eval (.seq (.setBuffer (.var tmp)) v)),[]) := by
    rw [step_live live]
    rfl
  exact ⟨_,_,.one (letStep (s := withMemory s mem) live w),
    (returnFrom live _ 0).then ((Silent.one bind).then (storeImage live read)),live,live,
    .success (.inr (.grouped (privateResult hidden clear active clean w (contents mem))))⟩

/-- The wildcard introduces no local. Each side pushes just one binding for
    `j`, and the successor cannot read either value after the image is stored. -/
theorem finishDiscard (live : s.isDone = false)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (w : Scalar) (mem : ByteArray) :
    Pair d d' (fun p t => R p t ∨ LoopExit q (ScopeAfter q [j] []) x y a b u v p t)
      (machine (withMemory s mem) x (.bind [some j] u::a) (.values [w]))
      (machine s z (.restore y::.bind [none,some j] (.seq (.setBuffer (.var j)) v)::b)
        (.values [w,contents mem])) := by
  let ys : Locals := [(j,contents mem)]
  have ext : Extension q (ScopeAfter q [j] []) [(j,w)] ys :=
    Outline.restored (Scope.tracks_table active) clean rfl (fun _ h => h) (by simp) (by simp)
  have read : (ys++y).lookup j = some (contents mem) := by simp [ys]
  have bind : d'.step (machine s y (.bind [none,some j] (.seq (.setBuffer (.var j)) v)::b)
      (.values [w,contents mem])) =
      some (machine s (ys++y) (.pop 1::b) (.eval (.seq (.setBuffer (.var j)) v)),[]) := by
    rw [step_live live]
    rfl
  exact ⟨_,_,.one (letStep (s := withMemory s mem) live w),
    (returnFrom live _ 0).then ((Silent.one bind).then (storeImage live read)),live,live,
    .success (.inr (.grouped ext))⟩

end Decompiler.High.Outline.IndexLoop
