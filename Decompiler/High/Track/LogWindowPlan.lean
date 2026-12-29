import Decompiler.High.Track.LogWindow
import Decompiler.High.Track.Rewrite

namespace Decompiler.High.Track.Erase.LogWindow
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

/-- Look at the consumer first. Only a constant view that matches
    every byte written by the immediately preceding store is eligible. -/
private def propose? (store event : EvmLang.High.Expr) : Option Site := do
  let .meter (g::gs) (.apply name [] (.apply "buffer.view" []
    [.literal (.uint pos),.literal (.uint len)]::topics)) := event | none
  let tag ← tag? name
  let .meter (f::fs) (.setBuffer (.apply "overlay" [] [.buffer,.literal (.uint dst),
    .apply "pack_bytes" [.uint width] [v]])) := store | none
  let narrow := width == 8
  guard (dst == pos && (narrow || width == 256) && fs.length+gs.length+2 ≤ 128)
  if ok : len.toNat = bytes narrow ∧
      admissible true limit (write (.literal (.uint pos)) (pack narrow v)) ∧
      simple limit (pack narrow v) ∧ simpleList limit topics ∧
      (f::fs).all supported ∧ (g::gs).all supported ∧
      (f::fs).getLast? = some (.memory 3 (.const pos.toNat) (.const len.toNat) 0) then
    return ⟨tag,narrow,pos,len,v,topics,f::fs,g::gs,
      ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2⟩
  else none

def parse? (store event : EvmLang.High.Expr) :
    Option {w : Site // ∀ u, w.source u = .seq store (.seq event u)} := do
  let w ← propose? store event
  if ok : EvmLang.High.Expr.meter w.before (.setBuffer w.store) = store ∧
      EvmLang.High.Expr.meter w.after w.old = event then
    return ⟨w,by intro u; rw [Site.source,ok.1,ok.2]⟩
  else none

private def ending : EvmLang.High.Expr → Bool
  | .meter _ e => ending e
  | .apply "stop" [] [] | .apply "return" [] [_] | .apply "revert" [] [_] => true
  | _ => false

/-- The existing backward proof can turn an independent return frame
    into an immediate value. Require the rewritten tail to be terminal
    and its actual input demand to be empty. -/
def use? {through post u store event} (proposal : {w : Site //
    ∀ v, w.source v = .seq store (.seq event v)}) (tail : Edit through post u) :
    Option (Edit through post (.seq store (.seq event u))) := do
  guard (ending tail.term)
  match need : tail.input with
  | .view g =>
    if empty : g.past ≤ g.first then
      let ⟨w,matched⟩ := proposal
      return .replace .free (w.replacement tail.term) (.logged w.before w.after tail.history) (by
        rw [← matched]
        apply w.keep
        apply Keeps.require tail.correct
        intro m n _
        rw [need]
        exact fun i lo hi => (Nat.not_lt.mpr (Nat.le_trans empty lo) hi).elim) rfl
    else none
  | _ => none

end Decompiler.High.Track.Erase.LogWindow
