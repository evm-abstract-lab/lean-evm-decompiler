import Decompiler.High.Outline.ChoiceDeliver
import Decompiler.High.Outline.Verified

/-!
A pure declaration may call an earlier declaration. Capture the
producer's arguments first and pass its private word and updated
bytes on to the consumer. Only the last image is installed outside.
-/
namespace Decompiler.High.Outline.Nested
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

structure Site where
  first : Line
  rest : List Line
  tail : List Line
  args : List Nat
  extra : List Nat
  word : Nat

def Site.front (p : Site) := stripped p.first p.rest
def Site.lines (p : Site) := p.front ++ p.tail
def Site.inputs (p : Site) := p.args ++ p.extra
def Site.source (p : Site) (u : Expr) := block (p.first::p.rest) (block p.tail u)

def Site.fresh (p : Site) := (initial p.inputs).next
def Site.slots (p : Site) := [some p.fresh,some (p.fresh+1)]
def Site.inner (p : Site) := List.range' 0 (p.args.length+1)
def Site.invoke (p : Site) (id : Nat) := Expr.invoke id (p.inner.map Expr.var)

def Site.seed (p : Site) := ((initial p.inputs).save p.word).write

structure Compiled (p : Site) where
  first : Body (initial p.args) p.front
  image : first.finalNames.image = true
  stores : writes p.front = true
  key : Nat
  lookup : first.finalNames.refs.lookup p.word = some key
  clean : ∀ n ∈ p.inputs, n ∉ boundNames p.front
  last : Body p.seed p.tail

def compile (p : Site) : Option (Compiled p) := do
  let front ← lower (initial p.args) p.front
  let ⟨key,found⟩ ← (front.finalNames.refs.lookup p.word).attach
  if ok : front.finalNames.image = true ∧ writes p.front = true ∧
      ∀ n ∈ p.inputs, n ∉ boundNames p.front then
    return ⟨front,ok.1,ok.2.1,key,found,ok.2.2,← lower p.seed p.tail⟩
  else none

variable {p : Site} {q : Scope} {ρ : Names}

def Compiled.producer (c : Compiled p) (id : Nat) : Func :=
  ⟨id,(Parameters.buffered p.args).signature,[.number,.bytes],
    block c.first.lines (yieldValues [c.key,c.first.finalNames.current])⟩

def Compiled.body (c : Compiled p) (id : Nat) (selected : List Nat) :=
  Expr.bind false p.slots (p.invoke id) (block c.last.lines (yieldValues selected))

def use (p : Site) (r : Results q p.lines ρ) (id : Nat) (v : Expr) :=
  Expr.bind false (r.locals.map some) (call id p.first.fees .buffer p.inputs) (r.finish v)

end Decompiler.High.Outline.Nested
