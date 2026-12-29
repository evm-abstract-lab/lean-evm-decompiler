import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.IndexModel
import Decompiler.High.Outline.IndexBoundary

namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

open private runPrices from Decompiler.High.Outline.Invoke

def invoke (id : Nat) (fees : List Fee) (ns : List Nat) :=
  Expr.invoke id (.meter fees .buffer::ns.map Expr.var)

variable {q : Scope} {s : State} {d d' : Document} {x y : Locals} {a b : List Kont}
  {u v : Expr} {j : Nat} {outs : List (Option Nat)} {p : Site} {ns : List Nat}
  {R : Machine → Machine → Prop}

/-- Execute the prefix prices in order before capturing the input image.
    The two possible caller conventions enter the very same loop. -/
theorem prepare (withIndex : Bool) (plan : Lowered p ns) (id : Nat) (fees : List Fee)
    (live : s.isDone = false) (agree : q.agree x y) (active : q.table ≠ [])
    (clean : q.subst.isEmpty = true) (known : ∀ n ∈ ns, q.visible n = true)
    (bill : fees.all q.keepFee = true)
    (found : d'.functions.find? (·.name == id) = some (plan.declaration id withIndex))
    (done : ∀ (t : State), t.isDone = false → ∀ (env : Locals), Matches (initial ns) x env t.memory →
      Pair d d' R
        (machine t (localWord p.index (.uint p.seed) x) (.pop 1::a)
          (.runLoop (.repeatBody (old p.index p.rhs))))
        (machine t (locals (cursor ns) (.uint p.seed) t.memory env)
          (afterLoop (cursor ns) withIndex (.restore y::b))
          (.runLoop (.repeatBody plan.loopBody)))) :
    Pair d d' R (machine s x a (.eval (.meter fees p.source)))
      (machine s y b (.args (.fn id) [] (.meter fees .buffer::ns.map Expr.var))) := by
  let ks := b
  let head := Expr.meter fees .buffer
  let right := machine s y ks (.args (.fn id) [] (head::ns.map Expr.var))
  have take : d'.step right = some (machine s y (gather id ns ks) (.eval head),[]) := by
    rw [step_live live]; rfl
  apply before ⟨0,.nil _⟩ (.one take)
  apply runPrices live agree bill
  intro t running
  obtain ⟨values,original,actual⟩ := capture active clean agree known
  have inputs := initial_matches t.memory original
  have params : (plan.declaration id withIndex).params.map Prod.fst = 0 :: List.range' 1 ns.length := by
    simp [Lowered.declaration,Parameters.signature,Parameters.others,Function.comp_def]
  have path := Outline.invoke (b := ks) (f := plan.declaration id withIndex) running actual params found
  exact before (enterOld running p.index p.seed p.rhs x _)
    (path.then (enterNew withIndex running (cursor ns) p.seed plan.condition plan.payload _ _ t.memory (inputs.buffer rfl)))
    (done t running _ inputs)

/-- Pay the caller's fees before capturing the buffer and entering both loops.
    The target may already have entered the result binding. -/
theorem enter (plan : Lowered p ns) (id : Nat) (fees : List Fee)
    (live : s.isDone = false) (agree : q.agree x y) (active : q.table ≠ [])
    (clean : q.subst.isEmpty = true) (known : ∀ n ∈ ns, q.visible n = true)
    (bill : fees.all q.keepFee = true)
    (found : d'.functions.find? (·.name == id) = some (plan.declaration id))
    (pre : Bool)
    (done : ∀ (t : State), t.isDone = false → ∀ (env : Locals), Matches (initial ns) x env t.memory →
      Pair d d' R
        (machine t (localWord p.index (.uint p.seed) x) (.pop 1::.bind [some j] u::a)
          (.runLoop (.repeatBody (old p.index p.rhs))))
        (machine t (locals (cursor ns) (.uint p.seed) t.memory env)
          (afterLoop (cursor ns) true (.restore y::.bind outs v::b))
          (.runLoop (.repeatBody plan.loopBody)))) :
    Both d d' R (machine s x a (.eval (.bind false [some j] (.meter fees p.source) u)))
      (Prepared s y b (.bind false outs (invoke id fees ns) v) pre) := by
  let ks := Kont.bind outs v::b
  let head := Expr.meter fees .buffer
  let left := machine s x (.bind [some j] u::a) (.eval (.meter fees p.source))
  let right := machine s y ks (.args (.fn id) [] (head::ns.map Expr.var))
  have bind : d.step (machine s x a (.eval (.bind false [some j] (.meter fees p.source) u))) =
      some (left,[]) := by rw [step_live live]; rfl
  have call : d'.step (machine s y ks (.eval (invoke id fees ns))) =
      some (right,[]) := by rw [step_live live]; rfl
  suffices run : Pair d d' R left right by
    cases pre with
    | true => exact beginBoth bind call run
    | false =>
      have start : d'.step (machine s y b (.eval (.bind false outs (invoke id fees ns) v))) =
          some (machine s y ks (.eval (invoke id fees ns)),[]) := by rw [step_live live]; rfl
      exact beginBoth bind start (before ⟨0,.nil _⟩ (.one call) run)
  exact prepare true plan id fees live agree active clean known bill found done

end Decompiler.High.Outline.IndexLoop
