import Decompiler.High.Track.WhileExit
import Decompiler.High.Track.WhileStart
import Decompiler.High.Track.WhileGuard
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

private structure Kept (i j : Nat) (head : Expr) where
  header : Header i j head
  body : Code header.counter.scope header.counter.body header.counter.body

private def retain {i j head} (h : Header i j head) : Option (Kept i j head) := do
  -- A second break in this loop still carries the old result type.
  -- Nested loops have their own result types.
  guard (independentExit h.counter.body)
  return ⟨h,(← Condition.keep h.counter.scope h.untracked h.counter.body).down⟩

def candidate? : (e : Expr) → Option (Result e)
  | .bind false [some n] (.meter fees (.bind true [some i] init
      (.loop [.number] (.bind false [some j] head (.seq (.assign k (.var t)) .nextIter))))) tail => do
    if ok : k = i ∧ t = j ∧ admissible true 65536 init = true then
      -- If either private name is used later, keep the ordinary while.
      let ⟨⟨p,site,gate,ix,tmp,header,_⟩,stable⟩ ←
        (Guard.candidate? i j head >>= retain) <|> (header? i j head >>= retain)
      let later ← Condition.keep (Scope.hide n) rfl tail
      return ⟨.seq (.meter fees (.bind true [some i] init
        (.whileDo p.condition p.iteration))) tail,fees,site,by
        rw [ok.1,ok.2.1,← ix,← tmp,← header]
        exact .counter (start p n fees init ok.2.2) gate stable later.down⟩
    else none
  | _ => none

end Decompiler.High.Track.WhileTest
