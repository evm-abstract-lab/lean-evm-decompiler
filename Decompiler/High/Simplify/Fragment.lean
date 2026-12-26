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

/-- A block of stores alone introduces no local scope on either side.
    In that case there is no stack cleanup and no silent pop to count. -/
inductive Completion : Scope → Scope → Locals → Locals → Prop where
  | same (q : Scope) : Completion q q [] []
  | frame {q next xs ys} : Extension q next xs ys → Completion q next xs ys

/-- A fragment may hand control back at its lexical successor or just
    before the same primitive consumes its last argument. The latter
    still executes the primitive on both machines. -/
inductive Resume (q next : Scope) (x y : Locals) (a b : List Kont) (u v : Expr) :
    Machine → Machine → Prop where
  | nextExpr {s xs ys} : Completion q next xs ys →
      Resume q next x y a b u v (machine s (xs++x) (popMany xs a) (.eval u))
        (machine s (ys++y) (popBlock ys b) (.eval v))
  | operand {s xs name value} : Completion q next xs [] →
      Resume q next x y a b u v
        (machine s (xs++x) (.collect (.prim name []) [] []::popMany xs a) (.values [value]))
        (machine s y (.collect (.prim name []) [] []::b) (.values [value]))
  | returned {s values} : Resume q next x y a b u v
        (machine s x a (.values values)) (machine s y b (.values values))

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

/-- A whole decision or effectful primitive may also be checked as a
    fragment. Exclude every replayable term and every outer price list. -/
def boundary : Expr → Bool
  | .branch .. => true
  | .apply name fields _ => !unaryOutput name fields
  | e => meterInOperand e

theorem boundary_not_simple {e : Expr} (h : boundary e = true) (n : Nat) :
    simple n e = false := by
  cases e <;> try rfl
  all_goals simp_all [boundary,meterInOperand,simple,admissible]

/-- A fragment begins at an existing statement boundary. A preceding
    contraction may already have entered the target's first operand. -/
structure Fragment (q next : Scope) (source target u v : Expr) : Prop where
  statement : boundary source = true
  runs : ∀ (d d' : Document), q.table = d'.functions → ∀ s : State, s.isDone = false →
    ∀ x y, q.agree x y → ∀ a b pre,
      Both d d' (Resume q next x y a b u v) (machine s x a (.eval source)) (Prepared s y b target pre)

end Decompiler.High.Simplify
