import Decompiler.High.Outline.ChoiceValues
import Decompiler.High.Outline.Verified

/-!
A conditional update between two straight-line runs. Only the one or
two results of the decision and its final image are available to the suffix.
The caller receives just the live suffix results and the latest image.
-/
namespace Decompiler.High.Outline.ImageChain
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

structure Site where
  first : Line
  head : List Line
  a : Nat
  b : Option Nat
  prices : List Fee
  choice : ImageChoice.Site
  tail : List Line

def Site.pre (p : Site) := stripped p.first p.head
def Site.ids (p : Site) := p.a :: p.b.toList
def Site.slots (p : Site) := p.ids.map some
def Site.middle (p : Site) (u : Expr) :=
  Expr.bind false p.slots (Meters p.prices p.choice.source) (block p.tail u)
def Site.source (p : Site) (u : Expr) := block (p.first::p.head) (p.middle u)
def Site.span (p : Site) := p.head.length + 1 + p.choice.span + p.tail.length
def Site.outer (p : Site) (q : Scope) := ScopeAfter q (boundNames p.pre) []
def Site.inner (p : Site) (q : Scope) := ScopeAfter (p.outer q) p.ids []

/-- The decision returns the source words, in order, followed by its
    final image. A scalar join binds just the word and the image. -/
def seed (p : Site) (n : Nat) (drop : Bool) : Names :=
  match p.b with
  | none => ⟨[(p.a,n)],n+1,n+2,true⟩
  | some b => ⟨if drop then [(b,n+1)] else [(p.a,n),(b,n+1)],n+2,n+3,true⟩

def slots (p : Site) (n : Nat) (drop : Bool) :=
  match p.b with
  | none => [some n,some (n+1)]
  | some _ => [if drop then none else some n,some (n+1),some (n+2)]

def count (p : Site) (drop : Bool) := if p.b.isNone || drop then 2 else 3

structure Arm (ρ : Names) (arm : ImageChoice.Arm) (width : Nat) where
  gen : Body ρ arm.lines
  fees : List Fee
  bill : Prices gen.finalNames arm.fees fees
  result : Terms true gen.finalNames arm.values
  valid : gen.finalNames.image = true
  size : arm.values.length = width

def arm? (ρ : Names) (a : ImageChoice.Arm) (width : Nat) : Option (Arm ρ a width) := do
  let g ← lower ρ a.lines
  let ⟨fees,bill⟩ ← liftPrices g.finalNames a.fees
  if ok : g.finalNames.image = true ∧ a.values.length = width then
    return ⟨g,fees,bill,← terms true g.finalNames a.values,ok.1,ok.2⟩
  else none

def Arm.body {ρ a width} (c : Arm ρ a width) := block c.gen.lines
  (Meters c.fees (.tuple (c.result.terms ++ [.var c.gen.finalNames.current])))

/-- Prefer a discarded first result when the entire suffix, including
    price operands, can be compiled without referring to it. -/
structure Join (p : Site) (base : Nat) where
  drop : Bool
  safe : drop = true → some p.a ≠ p.b
  tail : Body (seed p base drop) p.tail
  image : tail.finalNames.image = true

private def join? (p : Site) (base : Nat) : Option (Join p base) := do
  if distinct : p.b.isSome ∧ some p.a ≠ p.b then
    if let some code := lower (seed p base true) p.tail then
      if image : code.finalNames.image then return ⟨true,fun _ => distinct.2,code,image⟩
  let code ← lower (seed p base false) p.tail
  if image : code.finalNames.image then return ⟨false,by simp,code,image⟩
  else none

structure Compiled (p : Site) (ns : List Nat) where
  head : Body (initial ns) p.pre
  nonempty : boundNames p.pre ≠ []
  valid : head.finalNames.image = true
  fees : List Fee
  bill : Prices head.finalNames p.prices fees
  test : Term true head.finalNames p.choice.test
  yes : Arm head.finalNames p.choice.yes p.ids.length
  no : Arm head.finalNames p.choice.no p.ids.length
  join : Join p (max yes.gen.finalNames.next no.gen.finalNames.next)

def compile (p : Site) (ns : List Nat) : Option (Compiled p ns) := do
  let head ← lower (initial ns) p.pre
  let env := head.finalNames
  let ⟨fees,bill⟩ ← liftPrices env p.prices
  if ok : boundNames p.pre ≠ [] ∧ env.image = true then
    let yes ← arm? env p.choice.yes p.ids.length
    let no ← arm? env p.choice.no p.ids.length
    let post ← join? p (max yes.gen.finalNames.next no.gen.finalNames.next)
    return ⟨head,ok.1,ok.2,fees,bill,← term true env p.choice.test,yes,no,post⟩
  else none

variable {p : Site} {ns : List Nat} {q : Scope}

def Compiled.base (c : Compiled p ns) := max c.yes.gen.finalNames.next c.no.gen.finalNames.next

def Compiled.decision (c : Compiled p ns) :=
  Meters c.fees (.branch c.test.term c.yes.body c.no.body)

def Compiled.suffix (c : Compiled p ns) (ids : List Nat) :=
  block c.join.tail.lines (yieldValues (ids ++ [c.join.tail.finalNames.current]))

def Compiled.body (c : Compiled p ns) (ids : List Nat) :=
  block c.head.lines (.bind false (slots p c.base c.join.drop) c.decision (c.suffix ids))

/-- Reuse a hidden source slot for the byte result. It is already
    unavailable to the continuation and cannot shadow any live result. -/
structure Results (q : Scope) (p : Site) (ρ : Names) where
  live : List Nat
  ids : List Nat
  reads : live.mapM (fun n => ρ.refs.lookup n) = some ids
  available : ∀ n ∈ live, n ∈ boundNames p.tail
  distinct : (live ++ [p.a]).Nodup
  nonempty : live ≠ []
  active : q.table ≠ []
  clean : q.subst.isEmpty = true

variable {ρ : Names}

def results? (q : Scope) (p : Site) (ρ : Names) (live : List Nat) : Option (Results q p ρ) := do
  let ⟨ids,reads⟩ ← (live.mapM (fun n => ρ.refs.lookup n)).attach
  if ok : (∀ n ∈ live, n ∈ boundNames p.tail) ∧ (live ++ [p.a]).Nodup ∧ live ≠ [] ∧
      q.table ≠ [] ∧ q.subst.isEmpty = true then
    return ⟨live,ids,reads,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
  else none

def Results.next (r : Results q p ρ) := ScopeAfter (p.inner q) (p.a::boundNames p.tail) r.live

def Results.resume (_ : Results q p ρ) (v : Expr) :=
  Expr.seq (.setBuffer (.var p.a)) v

def Results.cont (r : Results q p ρ) (v : Expr) :=
  Kont.bind ((r.live ++ [p.a]).map some) (r.resume v)

def Results.use (r : Results q p ρ) (id : Nat) (ns : List Nat) (v : Expr) :=
  Expr.bind false ((r.live ++ [p.a]).map some) (call id p.first.fees .buffer ns) (r.resume v)

end Decompiler.High.Outline.ImageChain
