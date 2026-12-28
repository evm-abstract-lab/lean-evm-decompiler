import Decompiler.High.Outline.IndexModel

namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM Flow

private def unpriced : Expr → List Fee × Expr
  | .meter fs e => (fs,e)
  | e => ([],e)

/-- The price of the next index stays after the last private write.
    Stop at a bounded straight-line suffix, without unrolling the loop. -/
private def statements : Nat → Expr → Option (List Line × List Fee × Expr)
  | 0,_ => none
  | fuel+1,.bind false [some n] a b => do
    let (fs,e) := unpriced a
    let (ls,rest) ← statements fuel b
    return (⟨some n,fs,e⟩::ls,rest)
  | fuel+1,.seq a b => do
    let (fs,.setBuffer e) := unpriced a | none
    let (ls,rest) ← statements fuel b
    return (⟨none,fs,e⟩::ls,rest)
  | _+1,e => some ([],unpriced e)

private def propose : Expr → Option Site
  | .bind true [some i] (.literal (.uint seed))
      (.loop [.number] (.bind false [_] (.meter checks (.branch test yes no)) _)) => do
    let onTrue := yes matches .exitLoop _
    let (lines,prices,step) ← statements 17 (if onTrue then no else yes)
    guard (writes lines)
    return ⟨i,seed,checks,test,onTrue,lines,prices,step⟩
  | _ => none

/-- In particular, check which variable leaves the loop and which one
    the back edge assigns. A similar test or byte expression does not
    imply the same control transfer. -/
def parse? (e : Expr) : Option {p : Site // p.source = e} := do
  let p ← propose e
  if ok : p.source = e then return ⟨p,ok⟩
  else none

end Decompiler.High.Outline.IndexLoop
