import Decompiler.High.Outline.ReplyBuffer
import Decompiler.High.Outline.ReplySize

namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Simplify Flow DecompilerBase.Structured

open private runPrices from Decompiler.High.Outline.Invoke
open private Forwarded.Eval Forwarded.argument Forwarded.reply from Decompiler.High.Outline.Forwarded

/-- Collect both byte arguments in the state left by the length read.
    Neither argument changes the state before the helper starts. -/
theorem invokeWithReply {s : State} {y : Locals} {b : List Kont} {d : Document}
    {id : Nat} {c : Costs} (live : s.isDone = false) (top : s.callStack = [])
    (decl : d.functions.find? (fun (f : Func) => f.name == id) = some (declaration id c))
    (n : UInt256) :
    Silent d (machine s y (.collect (.fn id) [] [.buffer,dataRead]::b) (.values [.uint n]))
      (machine s (params n s.memory s.returnData) (.restore y::b) (.eval (body c))) := by
  have collect : d.step (machine s y (.collect (.fn id) [] [.buffer,dataRead]::b) (.values [.uint n])) =
      some (machine s y b (.args (.fn id) [.uint n] [.buffer,dataRead]),[]) := by
    rw [step_live live]; rfl
  have buffer : Forwarded.Eval d s y .buffer (contents s.memory) := by
    intro ks
    apply Silent.one
    rw [step_live live]; rfl
  apply (Silent.one collect).then
  apply (Forwarded.argument live _ _ _ buffer).then
  apply (Forwarded.argument live _ _ _ (Forwarded.reply live top)).then
  apply Silent.one
  rw [step_live live]
  change (do
    let f ← d.functions.find? (fun (f : Func) => f.name == id)
    guard (f.params.length == 3)
    let args := (f.params.map Prod.fst).zip [Scalar.uint n,contents s.memory,contents s.returnData]
    some (machine s args (.restore y::b) (.eval f.body),[])) = _
  rw [decl]; rfl

/-- Pay the prefix and execute the first native size read in both callers.
    The target may already have entered its outer binding. -/
theorem enter {q : Simplify.Scope} {s : State} {x y : Locals} {a b : List Kont}
    {d d' : Document} {u v : Expr} {R : Machine → Machine → Prop}
    (p : Site) (id : Nat) (live : s.isDone = false) (agree : q.agree x y)
    (bills : p.prefixFees.all q.keepFee = true)
    (decl : d'.functions.find? (fun (f : Func) => f.name == id) = some (declaration id p.costs))
    (pre : Bool)
    (next : ∀ {t : State}, t.isDone = false → t.callStack = [] → t.stack = [] →
      let n := UInt256.ofNat t.returnData.size
      Pair d d' R
        (machine t ((p.localId,.uint n)::x) (.bind (oldNames p.localId) u::.pop 1::a)
          (.eval (sourceChoice p.localId p.costs)))
        (machine t (params n t.memory t.returnData) (.restore y::afterCall p.localId v::b)
          (.eval (body p.costs)))) :
    Both d d' R (machine s x a (.eval (p.source u))) (Prepared s y b (p.call id v) pre) := by
  let rest := Expr.bind false (oldNames p.localId) (sourceChoice p.localId p.costs) u
  let first := Expr.meter p.prefixFees lengthRead
  let args := [first,.buffer,dataRead]
  let ks := afterCall p.localId v::b
  let left := machine s x (.bind [some p.localId] rest::a) (.eval first)
  let right := machine s y ks (.args (.fn id) [] args)
  have bind : d.step (machine s x a (.eval (p.source u))) = some (left,[]) := by
    rw [step_live live]; rfl
  have call : d'.step (machine s y ks (.eval (.invoke id args))) = some (right,[]) := by
    rw [step_live live]; rfl
  suffices run : Pair d d' R left right by
    cases pre with
    | true => exact beginBoth bind call run
    | false =>
      have start : d'.step (machine s y b (.eval (p.call id v))) =
          some (machine s y ks (.eval (.invoke id args)),[]) := by rw [step_live live]; rfl
      exact beginBoth bind start (before ⟨0,.nil _⟩ (.one call) run)
  have take : d'.step right =
      some (machine s y (.collect (.fn id) [] [.buffer,dataRead]::ks) (.eval first),[]) := by
    rw [step_live live]; rfl
  apply before ⟨0,.nil _⟩ (.one take)
  apply runPrices live agree bills
  intro t running
  apply firstSize running
  intro z active top empty
  let n := UInt256.ofNat z.returnData.size
  have save := letStep (d := d) (x := x) (a := a) (n := p.localId) (v := rest) active (.uint n)
  refine before ((Silent.one save).then (.one ?_)) (invokeWithReply active top decl n)
    (next active top empty)
  rw [step_live active]; rfl

end Decompiler.High.Outline.ReplyBuffer
