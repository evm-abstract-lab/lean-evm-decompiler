import Decompiler.High.ExactMatch
import Decompiler.High.Outline.Payload

/-!
A declaration is shared only after checking its *whole* body and the
actual function-table lookup. Callers can have different live names,
different suspended callers and different initial charges. This rule
neither introduces an EVM message call nor removes a payment.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

def stripped (line : Line) (tail : List Line) := {line with fees := []} :: tail

/-- A sole byte result is consumed by a buffer assignment. Other
    signatures can return both ordinary operands and a final image. -/
inductive Delivery (q : Scope) (ls : List Line) (ρ : Names) where
  | values (out : Results q ls ρ)
  | image (ready : ρ.image = true) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
  | payload (result : Payload ρ) (pure : writes ls = false)
      (active : q.table ≠ []) (clean : q.subst.isEmpty = true)

namespace Delivery

variable {q : Scope} {ls : List Line} {ρ : Names}

def next : Delivery q ls ρ → Scope
  | .values out => out.next
  | .image .. | .payload .. => afterImage q ls

def source (out : Delivery q ls ρ) (u : Expr) :=
  match out with
  | .payload p .. => p.src.source
  | _ => u

def term : Delivery q ls ρ → Expr
  | .values out => yieldValues out.selected
  | .image .. => yieldValues [ρ.current]
  | .payload p .. => p.term

def applyTo (out : Delivery q ls ρ) (e v : Expr) : Expr :=
  match out with
  | .values r => .bind false (r.locals.map some) e (r.finish v)
  | .image .. => .seq (.setBuffer e) v
  | .payload p .. => p.invoke e

def stack (out : Delivery q ls ρ) (v : Expr) (b : List Kont) : List Kont :=
  match out with
  | .values r => continuation r v::b
  | .image .. => .setBuffer::.next v::b
  | .payload p .. => p.pending::b

theorem context (out : Delivery q ls ρ) : q.table ≠ [] ∧ q.subst.isEmpty = true := by
  cases out with
  | values r => exact ⟨r.active,r.clean⟩
  | image _ a b | payload _ _ a b => exact ⟨a,b⟩

theorem start {d : Document} {s : State} {y b i prices ns v head} (out : Delivery q ls ρ)
    (live : s.isDone = false) (pre : Bool) :
    Segment (language d) (Prepared s y b (out.applyTo (call i prices head ns) v) pre) []
      (machine s y (gather i ns (out.stack v b)) (.eval (Meters prices head))) := by
  cases out with
  | values => exact enter live pre
  | image => exact enterImage live pre
  | payload p _ _ _ => exact p.enter live pre

theorem complete {d d' : Document} {s : State} {m x y a b u v xs z} (out : Delivery q ls ρ)
    (live : s.isDone = false) (bound : List.map Prod.fst (xs : Locals) = boundNames ls)
    (unchanged : writes ls = false → m = s.memory)
    (reached : Matches ρ (xs++x) z m) (count : Nat) :
    Pair d d' (Resume q out.next x y a b u v)
      (machine (withMemory s m) (xs++x) (popMany xs a) (.eval (out.source u)))
      (machine s z (List.replicate count (.pop 1) ++ .restore y::out.stack v b)
        (.eval out.term)) := by
  cases out with
  | values r => exact finish r live bound unchanged reached count
  | image ready active clean => exact returnImage ready active clean live bound reached count
  | payload p pure active clean => exact p.finish active clean live bound (unchanged pure) reached count

end Delivery

structure Recipe (q : Scope) (first : Line) (tail : List Line) where
  parameters : Parameters
  generated : Body parameters.root (stripped first tail)
  outputs : Delivery q (stripped first tail) generated.finalNames
  known : ∀ n ∈ parameters.inputs, q.visible n = true
  bill : first.fees.all q.keepFee = true

variable {q : Scope} {first : Line} {tail : List Line} {f : Func}

def Recipe.body (r : Recipe q first tail) : Expr :=
  block r.generated.lines r.outputs.term

def Recipe.use (r : Recipe q first tail) (id : Nat) (v : Expr) : Expr :=
  r.outputs.applyTo (call id first.fees r.parameters.first r.parameters.others) v

def recipe? (q : Scope) (first : Line) (tail : List Line) (parameters : Parameters) (live : List Nat)
    (ending : Option Ending := none) : Option (Recipe q first tail) := do
  if safe : (∀ n ∈ parameters.inputs, q.visible n = true) ∧ first.fees.all q.keepFee = true then
    let generated ← lower parameters.root (stripped first tail)
    let outputs ← if let some exit := ending then do
        if ok : writes (stripped first tail) = false ∧ q.table ≠ [] ∧ q.subst.isEmpty = true then
          pure (Delivery.payload (← Payload.prepare generated.finalNames exit) ok.1 ok.2.1 ok.2.2)
        else none
      else if live.isEmpty then do
        if ok : generated.finalNames.image = true ∧ q.table ≠ [] ∧ q.subst.isEmpty = true then
          pure (Delivery.image (ls := stripped first tail) (ρ := generated.finalNames) ok.1 ok.2.1 ok.2.2)
        else none
      else
        (results? q (stripped first tail) generated.finalNames live).map Delivery.values
    return ⟨parameters,generated,outputs,safe.1,safe.2⟩
  else none

structure Declared (r : Recipe q first tail) (f : Func) : Prop where
  lookup : q.table.find? (·.name == f.name) = some f
  arguments : f.params.map Prod.fst = r.parameters.indices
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
    Fragment q r.outputs.next (block (first::tail) (r.outputs.source u)) (r.use f.name v) u v where
  statement := by
    obtain ⟨kind,_,_⟩ := first
    cases kind <;> rfl
  runs := by
    intro d d' available s live x y agree a b pre _
    let entry := block (stripped first tail) (r.outputs.source u)
    let ret := r.outputs.stack v b
    obtain ⟨values,left,right⟩ := capture r.outputs.context.1 r.outputs.context.2 agree r.known
    let fromSource := machine s x (feeStack entry a) (.eval (Meters first.fees (feeOperand entry)))
    let source := machine s x a (.eval (block (first::tail) (r.outputs.source u)))
    let target := Prepared s y b (r.use f.name v) pre
    let fromCall := machine s y (gather f.name r.parameters.others ret)
      (.eval (Meters first.fees r.parameters.first))
    have one : d.step source = some (fromSource,[]) := start live
    have steps : Segment (language d') target [] fromCall := r.outputs.start live pre
    have after : Pair d d' (Resume q r.outputs.next x y a b u v) fromSource fromCall := by
      apply firstPrices live agree r.bill
      intro t active
      have resolve : d'.functions.find? (·.name == f.name) = some f := by
        rw [← available]; exact ok.lookup
      obtain ⟨_,matched,callStep⟩ := r.parameters.run (b := ret) active left right ok.arguments resolve
      rw [ok.equal] at callStep
      apply before ⟨0,.nil _⟩ callStep
      apply r.generated.lowered.run active matched true (by simp [stripped])
      intro z run unchanged xs ys mem bound same matched
      exact r.outputs.complete run bound (fun no => (same no).trans unchanged.symm) matched _
    obtain ⟨p,t,⟨_,a1⟩,⟨n,a2⟩,final⟩ := after
    obtain ⟨m,pace⟩ := steps
    exact ⟨_,_,⟨_,Steps.cons one a1⟩,⟨n+m,by simpa only [Nat.add_succ,List.nil_append] using pace.append a2⟩,final⟩

local instance : DecidableEq Expr := ExactMatch.expression

def declared? (r : Recipe q first tail) (id : Nat) (f : Func)
    (found : q.table.find? (·.name == id) = some f) : Option (PLift (Declared r f)) := do
  if checked : f.name = id ∧ f.params.map Prod.fst = r.parameters.indices ∧
      f.body = r.body then
    return ⟨⟨by rw [checked.1]; exact found,checked.2.1,checked.2.2⟩⟩
  else none

end Decompiler.High.Outline
