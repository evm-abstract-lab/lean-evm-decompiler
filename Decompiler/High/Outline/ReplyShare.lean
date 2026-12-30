import Decompiler.High.Outline.ReplyEntry
import Decompiler.High.Outline.ReplyStages
import Decompiler.High.Outline.ReplyFinish
import Decompiler.High.Outline.ReplyChoice

/-!
A call replaces the actual size binding and the conditional allocation.
The zero arm still returns the source sentinel and unchanged memory.
-/
namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured

theorem Site.share {q : Scope} (p : Site) (id : Nat)
    (active : q.tracks = true) (clean : q.subst.isEmpty = true)
    (bills : p.prefixFees.all q.keepFee = true)
    (decl : q.table.find? (·.name == id) = some (declaration id p.costs))
    (u v : EvmLang.High.Expr) : Fragment q (p.next q) (p.source u) (p.call id v) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    apply enter p id live agree bills (by rw [← table]; exact decl) pre
    intro t running top empty
    let n := UInt256.ofNat t.returnData.size
    let atSource := ((p.localId,Scalar.uint n)::x)
    let atTarget := params n t.memory t.returnData
    let addr := if n == 0 then p.costs.absent else cursor t
    have program : Together t atSource atTarget (sourceChoice p.localId p.costs)
        (body p.costs) (Done n addr) := by
      refine choice p.localId p.costs ?_ (s := t) (x := atSource) (y := atTarget) (n := n)
        rfl (by simp [atSource,List.lookup]) rfl rfl rfl
      intro z xs ys size len left right buf data
      exact produce p.localId p.costs (@doneWords) len left right buf data
    have offset : held t t.memory t.pc = t := by
      unfold held raw
      rw [← empty]
    have run := program (d := d) (d' := d') (buf := t.memory) (pc := t.pc)
      (a := .bind (oldNames p.localId) u::.pop 1::a) (b := .restore y::afterCall p.localId v::b)
      (R := Resume q (p.next q) x y a b u v) running top (by
        rintro z _ _ alive clear ⟨rfl,rfl⟩
        exact finish p alive clear active clean n addr t.memory t.pc atTarget)
    rw [offset] at run
    exact run

end Decompiler.High.Outline.ReplyBuffer
