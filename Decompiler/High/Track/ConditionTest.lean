import Decompiler.High.Track.Condition

/-!
A successful word-to-flag handoff needs the source word and the
corresponding boolean at the exact same lexical position. Keep the
branch test and its optional operand in the original evaluation order.
-/
namespace Decompiler.High.Track.Condition
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before stuck)

variable {inv : Bool} {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {R : Machine → Machine → Prop} {n : Nat} {e f u v : Expr}

private theorem terms (live : s.isDone = false) (ag : Scope.agree {} x y)
    (left : simple 65536 e = true) (right : simple 65536 f = true)
    {rel : Scalar → Scalar → Prop}
    (law : ∀ w, compute x e = some w → ∃ z, compute x f = some z ∧ rel w z)
    (next : ∀ w z, rel w z →
      Pair d d' R (machine s x a (.values [w])) (machine s y b (.values [z]))) :
    Pair d d' R (machine s x a (.eval e)) (machine s y b (.eval f)) := by
  have start := evaluate (d := d) x a live e left
  cases read : compute x e with
  | none =>
    rw [read] at start
    obtain ⟨_,steps,active,bad⟩ := start
    exact before steps ⟨0,.nil _⟩ (stuck active live bad)
  | some w =>
    rw [read] at start
    obtain ⟨z,hit,holds⟩ := law w read
    have same : compute x f = compute y f :=
      compute_congr (fun i _ => locals ag i) f right
    have finish := evaluate (d := d') y b live f right
    rw [← same,hit] at finish
    exact before start finish (next w z holds)

theorem Comparison.test (c : Comparison inv) (live : s.isDone = false) (ag : Scope.agree {} x y)
    (next : ∀ bit, Pair d d' R (machine s x a (.values [.boolean bit]))
      (machine s y b (.values [.boolean (sense inv bit)]))) :
    Pair d d' R (machine s x a (.eval c.original)) (machine s y b (.eval c.changed)) := by
  refine terms (rel := fun w z => ∃ bit, w = .boolean bit ∧ z = .boolean (sense inv bit))
    live ag c.earlier c.later ?_ ?_
  · intro w read
    obtain ⟨bit,rfl,got⟩ := c.flips x w read
    exact ⟨_,got,bit,rfl,rfl⟩
  · rintro _ _ ⟨bit,rfl,rfl⟩
    exact next bit

def Comparison.materialized (c : Comparison inv) : Expr := .apply "bool.word" [] [c.original]

theorem Comparison.unpack (c : Comparison inv) (live : s.isDone = false) (ag : Scope.agree {} x y)
    (next : ∀ bit, Pair d d' R (machine s x a (.values [asWord bit]))
      (machine s y b (.values [.boolean (sense inv bit)]))) :
    Pair d d' R (machine s x a (.eval c.materialized)) (machine s y b (.eval c.changed)) := by
  have simpleWord : simple 65536 c.materialized = true := by
    simpa only [materialized,simple,admissible,admissibleList,
      show unaryOutput "bool.word" [] = true from rfl,Bool.true_and,Bool.and_true] using c.earlier
  refine terms (rel := fun w z => ∃ bit, w = asWord bit ∧ z = .boolean (sense inv bit))
    live ag simpleWord c.later ?_ ?_
  · intro w read
    cases found : compute x c.original with
    | none =>
      simp only [compute] at found
      simp [materialized,compute,readTerm,readTerms,found] at read
    | some value =>
      obtain ⟨bit,rfl,got⟩ := c.flips x value found
      refine ⟨_,got,bit,?_,rfl⟩
      simp only [compute] at found
      simp only [materialized,compute,readTerm,readTerms,found] at read
      cases bit <;> exact (Option.some.inj read).symm
  · rintro _ _ ⟨bit,rfl,rfl⟩
    exact next bit

/-- The enclosing test is inverted for conjunction, the final comparison
    for disjunction. The skipped zero is thus false or true respectively. -/
def short (inv : Bool) (c f : Expr) : Expr :=
  if inv then .orElse c f else .andThen c f

private def frame (inv : Bool) (f : Expr) : Kont :=
  if inv then .choose (.literal (.boolean true)) f
  else .choose f (.literal (.boolean false))

private theorem beginShort (inv : Bool) (live : s.isDone = false) :
    Silent d (machine s x a (.eval (short inv e f)))
      (machine s x (frame inv f::a) (.eval e)) := by
  apply Silent.one
  rw [step_live live]
  cases inv <;> rfl

private theorem start (live : s.isDone = false) :
    Silent d (machine s x a (.eval (.branch e (.literal (.uint 0)) f)))
      (machine s x (.choose (.literal (.uint 0)) f::a) (.eval e)) := by
  apply Silent.one; rw [step_live live]; rfl

private theorem take (live : s.isDone = false) (h : Bool) (yes no : Expr) :
    Silent d (machine s x (.choose yes no::a) (.values [.boolean h]))
      (machine s x a (.eval (if h then yes else no))) := by
  apply Silent.one; rw [step_live live]; rfl

private theorem continueWith (inv : Bool) (live : s.isDone = false) :
    Silent d (machine s x (frame inv f::a) (.values [.boolean (sense (!inv) false)]))
      (machine s x a (.eval f)) := by
  apply Silent.one; rw [step_live live]; cases inv <;> rfl

private theorem bypass (inv : Bool) (live : s.isDone = false) :
    Silent d (machine s x (frame inv f::a) (.values [.boolean (sense (!inv) true)]))
      (machine s x a (.values [.boolean (sense inv false)])) := by
  cases inv with
  | false =>
    apply Silent.then (take live false f (.literal (.boolean false)))
    apply Silent.one; rw [step_live live]; rfl
  | true =>
    apply Silent.then (take live true (.literal (.boolean true)) f)
    apply Silent.one; rw [step_live live]; rfl

theorem gate (c : Comparison (!inv)) (live : s.isDone = false) (ag : Scope.agree {} x y)
    (bypassed : Pair d d' R (machine s x a (.values [asWord false]))
      (machine s y b (.values [.boolean (sense inv false)])))
    (active : Pair d d' R (machine s x a (.eval u)) (machine s y b (.eval v))) :
    Pair d d' R (machine s x a (.eval (.branch c.original (.literal (.uint 0)) u)))
      (machine s y b (.eval (short inv c.changed v))) := by
  apply before (start live) (beginShort inv live)
  apply c.test live ag
  intro bit
  cases bit with
  | false => exact before (take live false _ _) (continueWith inv live) active
  | true =>
    apply before (take live true _ _) (bypass inv live)
    refine before (.one ?_) ⟨0,.nil _⟩ bypassed
    rw [step_live live]; rfl

def continuation (n : Nat) (body : Expr) := Kont.bind [some n] body

theorem install (live : s.isDone = false) (inv bit : Bool)
    (okay : R (machine s ((n,asWord bit)::x) (.pop 1::a) (.eval u))
      (machine s ((n,.boolean (sense inv bit))::y) (.pop 1::b) (.eval v))) :
    Pair d d' R (machine s x (continuation n u::a) (.values [asWord bit]))
      (machine s y (continuation n v::b) (.values [.boolean (sense inv bit)])) := by
  refine before (.one ?_) (.one ?_) ⟨machine s ((n,asWord bit)::x) (.pop 1::a) (.eval u),
    machine s ((n,.boolean (sense inv bit))::y) (.pop 1::b) (.eval v),
    ⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.success okay⟩
  · rw [step_live live]; rfl
  · rw [step_live live]; rfl

end Decompiler.High.Track.Condition
