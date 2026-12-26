import Decompiler.High.Outline.Invoke

/-!
A declaration is shared only after checking its *whole* body and the
actual function-table lookup. Callers can have different live names,
different suspended callers and different initial charges. This rule
neither introduces an EVM message call nor removes a payment.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

def stripped (line : Line) (tail : List Line) := {line with fees := []} :: tail

structure Recipe (q : Scope) (first : Line) (tail : List Line) where
  arguments : List Nat
  generated : Body (initial arguments) (stripped first tail)
  outputs : Results q (stripped first tail) generated.finalNames
  known : ∀ n ∈ arguments, q.visible n = true
  bill : first.fees.all q.keepFee = true

variable {q : Scope} {first : Line} {tail : List Line} {f : Func}

def Recipe.body (r : Recipe q first tail) : Expr :=
  block r.generated.lines (yieldValues r.outputs.selected)

def Recipe.use (r : Recipe q first tail) (id : Nat) (v : Expr) : Expr :=
  .bind false (r.outputs.locals.map some) (call id first.fees r.arguments) (r.outputs.finish v)

def recipe? (q : Scope) (first : Line) (tail : List Line) (arguments live : List Nat) :
    Option (Recipe q first tail) := do
  if safe : (∀ n ∈ arguments, q.visible n = true) ∧ first.fees.all q.keepFee = true then
    let generated ← lower (initial arguments) (stripped first tail)
    let outputs ← results? q (stripped first tail) generated.finalNames live
    return ⟨arguments,generated,outputs,safe.1,safe.2⟩
  else none

structure Declared (r : Recipe q first tail) (f : Func) : Prop where
  lookup : q.table.find? (·.name == f.name) = some f
  arguments : f.params.map Prod.fst = 0 :: List.range' 1 r.arguments.length
  equal : f.body = r.body

private theorem start {s : State} {d : Document} {x : Locals} {a : List Kont} {u : Expr}
    (live : s.isDone = false) :
    let paid := block (stripped first tail) u
    d.step (machine s x a (.eval (block (first::tail) u))) =
      some (machine s x (feeStack paid a) (.eval (Meters first.fees (feeOperand paid))),[]) := by
  rw [step_live live]
  obtain ⟨kind,_,_⟩ := first
  cases kind <;> rfl

theorem share (r : Recipe q first tail) (ok : Declared r f) (u v : Expr) :
    Fragment q r.outputs.next (block (first::tail) u) (r.use f.name v) u v where
  statement := by
    obtain ⟨kind,_,_⟩ := first
    cases kind <;> rfl
  runs := by
    intro d d' available s live x y agree a b pre
    let ns := r.outputs.locals.map some
    let entry := block (stripped first tail) u
    let ret := continuation r.outputs v::b
    obtain ⟨values,left,right⟩ := capture r.outputs.active r.outputs.clean agree r.known
    let fromSource := machine s x (feeStack entry a) (.eval (Meters first.fees (feeOperand entry)))
    let source := machine s x a (.eval (block (first::tail) u))
    let target := Prepared s y b (r.use f.name v) pre
    let fromCall := machine s y (gather f.name r.arguments ret) (.eval (Meters first.fees .buffer))
    have one : d.step source = some (fromSource,[]) := start live
    have steps : Segment (language d') target [] fromCall := enter live pre
    have after : Pair d d' (Resume q r.outputs.next x y a b u v) fromSource fromCall := by
      apply firstPrices live agree r.bill
      intro t active
      have resolve : d'.functions.find? (·.name == f.name) = some f := by
        rw [← available]; exact ok.lookup
      have callStep := invoke (b := ret) active right ok.arguments resolve
      rw [ok.equal] at callStep
      apply before ⟨0,.nil _⟩ callStep
      apply r.generated.lowered.run active (initial_matches t.memory left) true (by simp [stripped])
      intro z run unchanged xs ys mem bound same matched
      exact finish r.outputs run bound (fun no => (same no).trans unchanged.symm) matched _
    obtain ⟨p,t,⟨_,a1⟩,⟨n,a2⟩,final⟩ := after
    obtain ⟨m,pace⟩ := steps
    exact ⟨_,_,⟨_,Steps.cons one a1⟩,⟨n+m,by simpa only [Nat.add_succ,List.nil_append] using pace.append a2⟩,final⟩

def declared? (r : Recipe q first tail) (id : Nat) : Option {f : Func // Declared r f} := do
  let ⟨f,found⟩ ← (q.table.find? (·.name == id)).attach
  if checked : f.name = id ∧ f.params.map Prod.fst = 0 :: List.range' 1 r.arguments.length ∧
      f.body = r.body then
    return ⟨f,by exact ⟨by rw [checked.1]; exact found,checked.2.1,checked.2.2⟩⟩
  else none

end Decompiler.High.Outline
