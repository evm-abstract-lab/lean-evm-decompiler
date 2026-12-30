import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.IndexParse
import Decompiler.High.Outline.Selection

/-!
A conditional byte update may leave the image unchanged or carry out
a sequence of writes. Each arm returns its own final image, optionally
after the scalar or tuple consumed by the enclosing binding.
-/
namespace Decompiler.High.Outline.ImageChoice
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private IndexLoop.statements from Decompiler.High.Outline.IndexParse

structure Arm where
  lines : List Line
  fees : List Fee
  values : List Expr
  scalar : Bool

/-- A scalar and a one-element tuple produce the same values but
    have different source syntax and different evaluation steps. -/
def result : Bool → List Expr → Expr
  | true, [e] => e
  | _, es => .tuple es

def ending (scalar : Bool) (es : List Expr) : Expr :=
  if es.isEmpty then .literal .unit else result scalar es

def Arm.source (a : Arm) := block a.lines (Meters a.fees (ending a.scalar a.values))

structure Site where
  test : Expr
  yes : Arm
  no : Arm

def Site.source (p : Site) := Expr.branch p.test p.yes.source p.no.source

def Site.span (p : Site) := 1 + p.yes.lines.length + p.no.lines.length

private def changes : Nat → Expr → Bool
  | _+1,.seq (.meter _ (.setBuffer _)) _ | _+1,.seq (.setBuffer _) _ => true
  | n+1,.bind false [some _] _ next => changes n next
  | _,_ => false

private def proposal (count : Nat) (arm : Expr) : Option Arm := do
  let (ls,fs,value) ← IndexLoop.statements 13 arm
  match value with
  | .literal .unit => guard (count == 0); return ⟨ls,fs,[],false⟩
  | .tuple vs => guard (count > 0 && vs.length == count); return ⟨ls,fs,vs,false⟩
  | e =>
    guard (count == 1 && admissible true limit e)
    return ⟨ls,fs,[e],true⟩

/-- Bound discovery and stop before examining either arm in detail if
    neither has a leading sequence of bindings ending at a write. -/
def propose? (count : Nat) : Expr → Option Site
  | .branch c a b => do
    guard (count ≤ 5 && (changes 12 a || changes 12 b))
    return ⟨c,← proposal count a,← proposal count b⟩
  | _ => none

def parse? (count : Nat) (e : Expr) : Option {p : Site // p.source = e} := do
  let p ← propose? count e
  if same : p.source = e then return ⟨p,same⟩
  else none

structure Lowered (a : Arm) (ns : List Nat) where
  code : Body (initial ns) a.lines
  fees : List Fee
  paid : Prices code.finalNames a.fees fees
  results : Terms true code.finalNames a.values
  buffer : code.finalNames.image = true

def lowerArm (a : Arm) (ns : List Nat) : Option (Lowered a ns) := do
  let code ← lower (initial ns) a.lines
  let ⟨fees,paid⟩ ← liftPrices code.finalNames a.fees
  let vs ← terms true code.finalNames a.values
  if ready : code.finalNames.image then return ⟨code,fees,paid,vs,ready⟩
  else none

def withImage (es : List Expr) (result : List Expr) (i : Nat) : Expr :=
  if es.isEmpty then .var i else .tuple (result ++ [.var i])

def Lowered.body {a ns} (t : Lowered a ns) :=
  block t.code.lines (Meters t.fees (withImage a.values t.results.terms t.code.finalNames.current))

structure Compiled (p : Site) (ns : List Nat) where
  test : Term true (initial ns) p.test
  yes : Lowered p.yes ns
  no : Lowered p.no ns

def compile (p : Site) (ns : List Nat) : Option (Compiled p ns) := do
  return ⟨← term true (initial ns) p.test,← lowerArm p.yes ns,← lowerArm p.no ns⟩

def Compiled.body {p ns} (c : Compiled p ns) := Expr.branch c.test.term c.yes.body c.no.body

end Decompiler.High.Outline.ImageChoice
