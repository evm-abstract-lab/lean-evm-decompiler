import Decompiler.High.Simplify.Scope
import Decompiler.High.Flow.Wiring

/-!
Interface between local transformations and the surrounding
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

/-- An unchanged chain of bindings can enclose several guards. Preserve
    each individual pop, including parallel bindings, when resuming both
    continuations under that chain. -/
inductive LocalScopes (x y : Locals) (a b : List Kont) :
    Locals → Locals → List Kont → List Kont → Prop where
  | base : LocalScopes x y a b x y a b
  | push {l r u v} (xs : Locals) : LocalScopes x y a b l r u v →
      LocalScopes x y a b (xs++l) (xs++r) (.pop xs.length::u) (.pop xs.length::v)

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

/-- A loop can return to an operand, or the caller can destructure the
    returned values and commit a private image before rejoining the tail. -/
inductive LoopExit (q next : Scope) (x y : Locals) (a b : List Kont) (u v : Expr) :
    Machine → Machine → Prop where
  | returned {s vs} : LoopExit q next x y a b u v
      (machine s x a (.values vs)) (machine s y b (.values vs))
  | commit {s xs} : Extension q next xs [] →
      LoopExit q next x y a b u v (machine s (xs++x) (popMany xs a) (.eval u))
        (machine s y b (.eval v))
  | grouped {s xs ys} : Extension q next xs ys →
      LoopExit q next x y a b u v (machine s (xs++x) (.pop xs.length::a) (.eval u))
        (machine s (ys++y) (.pop ys.length::b) (.eval v))

/-- A cyclic fragment is proved one iteration at a time. Each visit
    advances both machines. No arithmetic termination bound, gas limit
    or assumption that control will eventually leave the loop is needed. -/
def Repeats (exit : Machine → Machine → Prop) (l r : Machine) : Prop :=
  ∃ R : Machine → Machine → Prop, R l r ∧
    ∀ (d d' : Document) (p t : Machine), R p t →
      Both d d' (fun p' t' => R p' t' ∨ exit p' t') p t

/-- A checked fragment may evaluate a native operand before computing
    its final value. A transition with events must be matched by a single
    transition with exactly those events. Silent segments remain nonempty
    on both sides. The invariant covers child activations of any length. -/
def Together (exit : Machine → Machine → Prop) (l r : Machine) : Prop :=
  ∃ R : Machine → Machine → Prop, R l r ∧
    ∀ (d d' : Document) (p t : Machine), R p t →
      (∀ z es, d.step p = some (z,es) → ∃ w, d'.step t = some (w,es) ∧
        z.done = w.done ∧ (z.done = false → R z w)) ∨
      Both d d' (fun p' t' => R p' t' ∨ exit p' t') p t

def afterChoice (tail : Option Expr) (ks : List Kont) : List Kont :=
  match tail with
  | none => ks
  | some u => .next u::ks

/-- A condition in statement position can keep the ordinary choice
    or produce a discarded Boolean in place of a passing unit. -/
inductive StatementChoice : Expr → Expr → Expr → Expr → Kont → Prop where
  | both {yes no a b} : StatementChoice yes no a b (.choose a b)
  | orElse {no a b} : StatementChoice (.literal .unit) no a b (.choose (.literal (.boolean true)) b)
  | andThen {yes a b} : StatementChoice yes (.literal .unit) a b (.choose a (.literal (.boolean false)))

/-- A fragment may hand control back at its lexical successor or just
    before the same primitive consumes its last argument. The latter
    still executes the primitive on both machines. -/
inductive Resume (q next : Scope) (x y : Locals) (a b : List Kont) (u v : Expr) :
    Machine → Machine → Prop where
  | retainBlocks {s xs ys left right} : q = {} → next = {} →
      LocalScopes x y a b xs ys left right →
      Resume q next x y a b u v (machine s xs left (.eval u)) (machine s ys right (.eval v))
  | nextExpr {s xs ys} : Completion q next xs ys →
      Resume q next x y a b u v (machine s (xs++x) (popMany xs a) (.eval u))
        (machine s (ys++y) (popBlock ys b) (.eval v))
  /-- Both tests have finished. Resume at the actual choice frames.
      The tuple packages the two arms and the optional successor for
      the code proof only. Neither machine evaluates a tuple here. -/
  | choose {s xs ys vs yes no yes' no'} {tail tail' : Option Expr} :
      Extension q next xs ys →
      u = .tuple (yes::no::tail.toList) → v = .tuple (yes'::no'::tail'.toList) →
      Resume q next x y a b u v
        (machine s (xs++x) (.choose yes no::afterChoice tail (popMany xs a)) (.values vs))
        (machine s (ys++y) (.choose yes' no'::afterChoice tail' (popBlock ys b)) (.values vs))
  /-- Both outcomes are consumed by the corresponding sequence.
      The success value cannot escape through a different frame. -/
  | statement {s xs ys vs yes no a' b' k tail tail'} : Extension q next xs ys →
      u = .tuple [yes,no,tail] → v = .tuple [a',b',tail'] →
      StatementChoice yes no a' b' k →
      Resume q next x y a b u v
        (machine s (xs++x) (.choose yes no::.next tail::popMany xs a) (.values vs))
        (machine s (ys++y) (k::.next tail'::popBlock ys b) (.values vs))
  /-- The source keeps the loop's tuple below the suffix bindings.
      The fused call returns only the suffix results. -/
  | hiddenBlock {s mid hidden xs ys} : Extension q mid hidden [] → Extension mid next xs ys →
      Resume q next x y a b u v
        (machine s (xs++(hidden++x)) (popMany xs (.pop hidden.length::a)) (.eval u))
        (machine s (ys++y) (popBlock ys b) (.eval v))
  /-- A private scalar block, a private tuple and a final block of
      results become one call. The source retains its original pop
      for each scalar and one grouped pop for the middle tuple. -/
  | aroundTuple {s outer inner front hidden xs ys} : Extension q outer front [] →
      Extension outer inner hidden [] → Extension inner next xs ys →
      Resume q next x y a b u v
        (machine s (xs++(hidden++(front++x)))
          (popMany xs (.pop hidden.length::popMany front a)) (.eval u))
        (machine s (ys++y) (popBlock ys b) (.eval v))
  /-- Each tuple binding installs one pop, even when the tuple sizes differ. -/
  | grouped {s xs ys} : Extension q next xs ys →
      Resume q next x y a b u v (machine s (xs++x) (.pop xs.length::a) (.eval u))
        (machine s (ys++y) (.pop ys.length::b) (.eval v))
  /-- Two source tuple bindings can share one result. The target has
      already paid the second selection at its original program point
      and entered the first operand of the remaining expression. -/
  | prepaidBlocks {s xs ys} (n m : Nat) :
      Extension q next xs ys → xs.length = n+m → 0 < next.limit →
      Resume q next x y a b u v
        (machine s (xs++x) (.pop n::.pop m::a) (.eval u))
        (machine s (ys++y) (feeStack v (.pop ys.length::b)) (.eval (feeOperand v)))
  /-- An outer sample and an inner pair of results become one call.
      The byte result has already been installed. Only the target's
      private EVM PC and scratch stack can differ at the handoff. -/
  | assembled {s : State} {xs ys} (n m : Nat) (pc : UInt256) :
      Extension q next xs ys → xs.length = n+m → s.callStack = [] →
      Resume q next x y a b u v
        (machine s (xs++x) (.pop n::.pop m::a) (.eval u))
        (machine (raw s pc []) (ys++y) (.pop ys.length::b) (.eval v))
  | operand {s xs name value} : Completion q next xs [] →
      Resume q next x y a b u v
        (machine s (xs++x) (.collect (.prim name []) [] []::popMany xs a) (.values [value]))
        (machine s y (.collect (.prim name []) [] []::b) (.values [value]))
  | returned {s values} : Resume q next x y a b u v
        (machine s x a (.values values)) (machine s y b (.values values))
  | repeats {l r} : Repeats (LoopExit q next x y a b u v) l r → Resume q next x y a b u v l r
  | together {l r} : Together (LoopExit q next x y a b u v) l r → Resume q next x y a b u v l r
  | hiddenTuple {s xs} : Extension q next xs [] →
      Resume q next x y a b u v
        (machine s (xs++x) (.pop xs.length::a) (.eval u))
        (machine s y b (.eval v))
  /-- A successful comparison may determine the omitted word from the
      current visible operands. Later updates obey the same scope limit
      as an ordinary pure substitution. -/
  | defined {s n e value} : next = q.define n e → q.limit ≤ n →
      simple n e = true → compute y e = some value →
      Resume q next x y a b u v
        (machine s ((n,value)::x) (.pop 1::a) (.eval u)) (machine s y b (.eval v))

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
  /-- Entering the first operand in advance arises only when a preceding
      binding has been substituted. That substitution raises the limit. -/
  runs : ∀ (d d' : Document), q.table = d'.functions → ∀ s : State, s.isDone = false →
    ∀ x y, q.agree x y → ∀ a b pre, (pre = true → 0 < q.limit) →
      Both d d' (Resume q next x y a b u v) (machine s x a (.eval source)) (Prepared s y b target pre)

end Decompiler.High.Simplify
