import Decompiler.High.Simplify.Scope
import Decompiler.High.Flow.Wiring

/-!
Interface between local straight-line transformations and the surrounding
program. The two fragments may bind different words. Only the live results
have to be available when control reaches the shared lexical successor.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured

def popMany (xs : Locals) (ks : List Kont) := List.replicate xs.length (.pop 1) ++ ks
def popBlock (xs : Locals) (ks : List Kont) := if xs.isEmpty then ks else .pop xs.length :: ks

/-- Both sets of locals are out of reach of any assignment admitted by
    the successor. An enclosing assignment may still update a live outer
    variable in both stacks. -/
structure Extension (q next : Scope) (xs ys : Locals) : Prop where
  table : next.table = q.table
  grows : q.limit ≤ next.limit
  left : ∀ n ∈ xs.map Prod.fst, n < next.limit
  right : ∀ n ∈ ys.map Prod.fst, n < next.limit
  nonempty : xs ≠ []
  agrees : ∀ old new, q.agree old new → next.agree (xs++old) (ys++new)

def Resume (q next : Scope) (x y : Locals) (a b : List Kont) (u v : Expr)
    (old new : Machine) : Prop :=
  ∃ s xs ys, Extension q next xs ys ∧
    old = machine s (xs++x) (popMany xs a) (.eval u) ∧
    new = machine s (ys++y) (popBlock ys b) (.eval v)

/-- Besides normal return, a partial value may get stuck on the original
    side, or the next charge may halt both sides with the same events.
    A source certificate precludes a reachable stuck state. -/
inductive Outcome (d d' : Document) (resume : Machine → Machine → Prop) (old new : Machine) : Prop where
  | success : resume old new → Outcome d d' resume old new
  | stuck : d.step old = none → Outcome d d' resume old new
  | exit {a b events} : d.step old = some (a,events) → d'.step new = some (b,events) →
      a.done = true → b.done = true → Outcome d d' resume old new

def Pair (d d' : Document) (resume : Machine → Machine → Prop) (old new : Machine) : Prop :=
  ∃ u v, Silent d old u ∧ Silent d' new v ∧ u.done = false ∧ v.done = false ∧ Outcome d d' resume u v

def Both (d d' : Document) (resume : Machine → Machine → Prop) (old new : Machine) : Prop :=
  ∃ u v, Segment (language d) old [] u ∧ Segment (language d') new [] v ∧
    u.done = false ∧ v.done = false ∧ Outcome d d' resume u v

def Prepared (s : State) (x : Locals) (ks : List Kont) (e : Expr) (entered : Bool) :=
  if entered then machine s x (feeStack e ks) (.eval (feeOperand e))
  else machine s x ks (.eval e)

/-- A fragment begins at an existing statement boundary. A preceding
    contraction may already have entered the target's first operand. -/
structure Fragment (q next : Scope) (source target u v : Expr) : Prop where
  statement : meterInOperand source = true
  runs : ∀ (d d' : Document), q.table = d'.functions → ∀ s : State, s.isDone = false →
    ∀ x y, q.agree x y → ∀ a b pre,
      Both d d' (Resume q next x y a b u v) (machine s x a (.eval source)) (Prepared s y b target pre)

end Decompiler.High.Simplify
