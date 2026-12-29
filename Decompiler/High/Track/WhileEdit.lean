import Decompiler.High.Track.WhileExit
import Decompiler.High.Track.WhileStart
import Decompiler.High.Track.ConditionJoin

/-!
Match an explicit loop with one mutable counter and a dead outer result.
Check both continuations in the corresponding lexical scope. A read of
the loop result or of a private header local, even in a fee, blocks the edit.
-/
namespace Decompiler.High.Track.WhileTest
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Condition.keep from Decompiler.High.Track.ConditionJoin

structure Result (e : Expr) where
  term : Expr
  prices : List Fee
  site : Site
  valid : Code {} e term

def possible : Expr → Bool
  | .meter _ (.bind true [some _] _ (.loop [.number] (.bind false [some _] _ _))) => true
  | _ => false

def candidate? : (e : Expr) → Option (Result e)
  | .bind false [some n] (.meter fees (.bind true [some i] init
      (.loop [.number] (.bind false [some j] head (.seq (.assign k (.var t)) .nextIter))))) tail => do
    if ok : k = i ∧ t = j ∧ admissible true 65536 init = true then
      let ⟨p,site,gate,ix,tmp,header,off⟩ ← header? i j head
      -- A second break in this loop still carries the old result
      -- type. A break in a nested loop belongs to that loop instead.
      guard (independentExit p.body)
      let stable ← Condition.keep p.scope off p.body
      let later ← Condition.keep (Scope.hide n) rfl tail
      return ⟨.seq (.meter fees (.bind true [some i] init
        (.whileDo p.condition p.iteration))) tail,fees,site,by
        rw [ok.1,ok.2.1,← ix,← tmp,← header]
        exact .counter (start p n fees init ok.2.2) gate stable.down later.down⟩
    else none
  | _ => none

end Decompiler.High.Track.WhileTest
