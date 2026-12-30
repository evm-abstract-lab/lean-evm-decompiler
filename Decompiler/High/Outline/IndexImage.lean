import Decompiler.High.Outline.IndexEntry
import Decompiler.High.Outline.IndexRun

/-! When no caller needs the index, return only the byte image. Neither
    the pure declaration nor its uses need a placeholder for the word.
    The lexical check on the whole tail still includes every fee operand. -/
namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

variable {q : Scope} {d d' : Document} {s : State} {x y z : Locals}
  {a b : List Kont} {u v : Expr} {j : Nat} {R : Machine → Machine → Prop}

def commit (ns : List Nat) (id : Nat) (fees : List Fee) (v : Expr) :=
  Expr.seq (.setBuffer (invoke id fees ns)) v

private theorem install (live : s.isDone = false)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true) (w : Scalar) (mem : ByteArray) :
    Pair d d' (fun l r => R l r ∨ LoopExit q (ScopeAfter q [j] []) x y a b u v l r)
      (machine (withMemory s mem) x (.bind [some j] u::a) (.values [w]))
      (machine s z (.restore y::.setBuffer::.next v::b) (.values [contents mem])) := by
  have ext : Extension q (ScopeAfter q [j] []) [(j,w)] [] :=
    restored (Scope.tracks_table active) clean rfl (by simp) (by simp) (by simp)
  have put : d'.step (machine s y (.setBuffer::.next v::b) (.values [contents mem])) =
      some (machine (withMemory s mem) y (.next v::b) (.values [.unit]),[]) := by
    rw [step_live live]
    change some (machine (withMemory s ⟨mem.data.toList.toArray⟩) y (.next v::b) (.values [.unit]),[]) = _
    simp
  have ready : (withMemory s mem).isDone = false := live
  have resume : d'.step (machine (withMemory s mem) y (.next v::b) (.values [.unit])) =
      some (machine (withMemory s mem) y b (.eval v),[]) := by rw [step_live ready]; rfl
  exact ⟨_,_,.one (letStep ready w),(returnFrom live _ 0).then ((Silent.one put).then (.one resume)),
    ready,ready,.success (.inr (.commit ext))⟩

theorem Lowered.imageOnly {p : Site} {ns : List Nat} (plan : Lowered p ns)
    (id j : Nat) (fees : List Fee)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ n ∈ ns, q.visible n = true) (bill : fees.all q.keepFee = true)
    (found : q.table.find? (·.name == id) = some (plan.declaration id false)) (u v : Expr) :
    Fragment q (ScopeAfter q [j] []) (.bind false [some j] (.meter fees p.source) u)
      (commit ns id fees v) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    let head := invoke id fees ns
    let stack := Kont.setBuffer::.next v::b
    let left := machine s x (.bind [some j] u::a) (.eval (.meter fees p.source))
    let right := machine s y stack (.eval head)
    have bind : d.step (machine s x a (.eval (.bind false [some j] (.meter fees p.source) u))) =
        some (left,[]) := by rw [step_live live]; rfl
    have start : d'.step (machine s y (.next v::b) (.eval (.setBuffer head))) =
        some (right,[]) := by rw [step_live live]; rfl
    suffices run : Pair d d' (Resume q (ScopeAfter q [j] []) x y a b u v) left right by
      cases pre
      · have enter : d'.step (machine s y b (.eval (commit ns id fees v))) =
            some (machine s y (.next v::b) (.eval (.setBuffer head)),[]) := by rw [step_live live]; rfl
        exact beginBoth bind enter (before ⟨0,.nil _⟩ (.one start) run)
      · exact beginBoth bind start run
    have call : d'.step right =
        some (machine s y stack (.args (.fn id) [] (.meter fees .buffer::ns.map Expr.var)),[]) := by
      rw [step_live live]; rfl
    apply before ⟨0,.nil _⟩ (.one call)
    apply IndexLoop.prepare false plan id fees live agree active clean known bill (by rw [← table]; exact found)
    intro t running env h
    refine ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,running,running,.success (.repeats ?_)⟩
    apply plan.run false running h
    intro leftDoc rightDoc z valid w mem
    exact install valid active clean w mem

end Decompiler.High.Outline.IndexLoop
