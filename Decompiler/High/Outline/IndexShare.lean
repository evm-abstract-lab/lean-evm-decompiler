import Decompiler.High.Outline.IndexRun
import Decompiler.High.Outline.IndexEntry
import Decompiler.High.Outline.IndexFinish

namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

def caller (ns : List Nat) (id j tmp : Nat) (fees : List Fee) (v : Expr) :=
  Expr.bind false [some j,some tmp] (invoke id fees ns) (.seq (.setBuffer (.var tmp)) v)

def dropped (ns : List Nat) (id j : Nat) (fees : List Fee) (v : Expr) :=
  Expr.bind false [none,some j] (invoke id fees ns) (.seq (.setBuffer (.var j)) v)

/-- The result pattern matters only when control returns to the caller. -/
private theorem Lowered.outer {q next : Scope} {p : Site} {ns : List Nat} (plan : Lowered p ns)
    {j : Nat} {outs : List (Option Nat)} {u v body : Expr} (id : Nat) (fees : List Fee)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ n ∈ ns, q.visible n = true) (bill : fees.all q.keepFee = true)
    (found : q.table.find? (·.name == id) = some (plan.declaration id))
    (finish : ∀ {d d' : Document} {s : State} {x y z : Locals} {a b : List Kont}
        {R : Machine → Machine → Prop}, s.isDone = false → ∀ (w : Scalar) (mem : ByteArray),
      Pair d d' (fun p t => R p t ∨ LoopExit q next x y a b u v p t)
        (machine (withMemory s mem) x (.bind [some j] u::a) (.values [w]))
        (machine s z (.restore y::.bind outs body::b) (.values [w,contents mem]))) :
    Fragment q next (.bind false [some j] (.meter fees p.source) u)
      (.bind false outs (invoke id fees ns) body) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    apply enter plan id fees live agree active clean known bill (by rw [← table]; exact found) pre
    intro t running env h
    refine ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,running,running,.success (.repeats ?_)⟩
    apply plan.run true running h
    intro left right z valid w mem
    exact finish valid w mem

/-- Both names are introduced by one tuple binding. The original result
    stays visible while the private image is out of scope in the tail. -/
theorem Lowered.direct {q : Scope} {p : Site} {ns : List Nat} (plan : Lowered p ns)
    (id j tmp : Nat) (fees : List Fee) (small : tmp < j) (hidden : q.visible tmp = false)
    (clear : q.clear [some j] = true) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ n ∈ ns, q.visible n = true) (bill : fees.all q.keepFee = true)
    (found : q.table.find? (·.name == id) = some (plan.declaration id)) (u v : Expr) :
    Fragment q (nextScope q j tmp) (.bind false [some j] (.meter fees p.source) u)
      (caller ns id j tmp fees v) u v := by
  apply plan.outer id fees active clean known bill found
  exact fun live => finishOuter live small hidden clear active clean

/-- Reuse the index slot for the returned image. The successor must check
    with `j` hidden, including reads in its prices. -/
theorem Lowered.discard {q : Scope} {p : Site} {ns : List Nat} (plan : Lowered p ns)
    (id j : Nat) (fees : List Fee)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ n ∈ ns, q.visible n = true) (bill : fees.all q.keepFee = true)
    (found : q.table.find? (·.name == id) = some (plan.declaration id)) (u v : Expr) :
    Fragment q (ScopeAfter q [j] []) (.bind false [some j] (.meter fees p.source) u)
      (dropped ns id j fees v) u v := by
  apply plan.outer id fees active clean known bill found
  exact fun live => finishDiscard live active clean

end Decompiler.High.Outline.IndexLoop
