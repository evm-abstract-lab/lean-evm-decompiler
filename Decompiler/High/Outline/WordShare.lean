import Decompiler.High.Outline.WordRun
import Decompiler.High.Outline.WordEntry

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

/-- The single call returns to exactly the old caller's continuation.
    Couple the remaining program only after all helper locals have
    been dropped and the returned image has been installed. -/
theorem Site.share {q : Scope} (p : Site) (id : Nat) (ok : p.safe q = true)
    (found : q.table.find? (·.name == id) = some (declaration id p.template))
    (u v : Expr) : Fragment q q p.source (p.call id) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    apply enter p id live agree ok (by rw [← table]; exact found)
    intro args
    apply runLoop (s := s) (m := s.memory) (env := params args s.memory) p.template p.base args live
    intro t active buf out
    exact ⟨_,_,⟨0,.nil _⟩,commitResult active p.base buf y b out,active,active,.success .returned⟩

end Decompiler.High.Outline.WordLoop
