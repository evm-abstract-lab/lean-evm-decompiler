import Decompiler.High.Outline.WordSuffix
import Decompiler.High.Outline.WordOuter

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {q : Scope} {j : Nat} {ls : List Line} {p : Site}

def Suffix.invoke (post : Suffix q j p.args ls) (id : Nat) (fees : List Fee) (v : Expr) :=
  Expr.bind false (post.results.locals.map some) (.invoke id (.meter fees .buffer::p.args))
    (post.results.finish v)

def resultsTy (live : List Nat) : List Ty := List.replicate live.length .number ++ [.bytes]

/-- The first fee stays on argument zero. The suffix's own first fee
    is paid only after the last successful iteration or an empty copy.
    The caller receives no intermediate image or cursor. -/
theorem Suffix.share (post : Suffix q j p.args ls) (id : Nat) (fees : List Fee)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (safe : p.safe q = true) (bill : fees.all q.keepFee = true)
    (found : q.table.find? (·.name == id) =
      some (extended id p.template (resultsTy post.results.live) post.tail)) (u v : Expr) :
    Fragment q post.results.next (.bind false (names j) (.meter fees p.source) (block ls u))
      (post.invoke (p := p) id fees v) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    apply startPaid p id fees live pre agree bill
    intro t running
    have weaken {r old new} (h : Both d d' r old new) : Pair d d' r old new := by
      obtain ⟨_,_,⟨_,l⟩,⟨_,r⟩,done⟩ := h
      exact ⟨_,_,⟨_,l⟩,⟨_,r⟩,done⟩
    apply weaken
    apply enterBufferNext p id (resultsTy post.results.live) post.tail running agree safe
      (by rw [← table]; exact found)
    intro args read
    apply runLocal (s := t) (m := t.memory) (env := params args t.memory) p.template p.base args running
    intro z ready buf out
    exact post.run active clean ready buf out t.memory read

end Decompiler.High.Outline.WordLoop
