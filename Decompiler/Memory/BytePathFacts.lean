import Decompiler.Memory.ByteFactIndex
import Decompiler.Memory.ByteScalar
import Decompiler.Memory.BytePredicate

namespace Decompiler.MemoryBytes.FactIndex

open EvmSemantics MemoryRange

/-- Keep the original ordered evidence for publication, and its certified
    lookup index for repeated local queries. This cache is not flow-state
    information and never participates in the solver's state equality. -/
structure Context where
  facts : List Fact
  index : Index facts

/-- Ordered published evidence determines the complete Context: the private
    extensional index is uniquely fixed by its all-interval certificate. -/
theorem Context.eq_of_facts (left right : Context) (same : left.facts = right.facts) :
    left = right := by
  cases left with
  | mk facts left =>
    cases right with
    | mk other right =>
      dsimp only at same
      cases same
      have indexes : left = right := Subsingleton.elim _ _
      cases indexes
      rfl

def Context.ofFacts (facts : List Fact) : Context := ⟨facts,.ofFacts facts⟩

def Context.prepend (context : Context) (fact : Fact) : Context :=
  ⟨fact :: context.facts,context.index.prepend fact⟩

def Context.prependAll (context : Context) (extra : List Fact) : Context :=
  ⟨extra ++ context.facts,context.index.prependAll extra⟩

/-- The branch refinement is shared by the original list implementation and
    the indexed implementation. In particular, comparison direction, strict
    bounds, contradictory intervals and equality predicates are unchanged. -/
def derived (query : Expr → Range) (expression : Expr) (taken : Bool) : List Fact := Id.run do
  let compared := match expression with
    | .binary 0x10 a b => some (a,b,taken)
    | .binary 0x11 a b => some (b,a,taken)
    | _ => none
  if let some (a,b,less) := compared then
    let ra := query a
    let rb := query b
    let (ra,rb) := if less then ra.refineLt rb else
      let (rb,ra) := rb.refineLe ra
      (ra,rb)
    return [(a,ra),(b,rb)]
  else if let .binary 0x14 a b := expression then
    if taken then
      let common := (query a).meet (query b)
      return [(a,common),(b,common)]
    else if a == numeral 0 then return [(b,⟨1,UInt256.size-1⟩)]
    else if b == numeral 0 then return [(a,⟨1,UInt256.size-1⟩)]
  return []

def assumeOneReference (facts : List Fact) (condition : Expr) (taken : Bool) : List Fact :=
  let (expression,taken) := condition.predicate taken
  let truth := if taken then (⟨1,UInt256.size-1⟩ : Range) else .exact 0
  let facts := (expression,truth) :: facts
  derived (boundsWith facts) expression taken ++ facts

def Context.assumeOne (context : Context) (condition : Expr) (taken : Bool) : Context :=
  let (expression,taken) := condition.predicate taken
  let truth := if taken then (⟨1,UInt256.size-1⟩ : Range) else .exact 0
  let context := context.prepend (expression,truth)
  context.prependAll (derived context.index.bounds expression taken)

theorem Context.assumeOne_facts (context : Context) (condition : Expr) (taken : Bool) :
    (context.assumeOne condition taken).facts = assumeOneReference context.facts condition taken := by
  unfold Context.assumeOne assumeOneReference
  simp only [Context.prependAll]
  congr 1
  exact congrArg (fun query => derived query (condition.predicate taken).1
    (condition.predicate taken).2) (funext (Index.bounds_eq _))

/-- The original branch is installed first. Every additional atom is a
    proved consequence of that same evaluated condition, and is processed by
    the ordinary comparison refiner so its operand bounds become usable. -/
def assumeReference (facts : List Fact) (condition : Expr) (taken : Bool) : List Fact :=
  (BytePredicate.decompose condition taken).foldl
    (fun current atom => assumeOneReference current atom.1 atom.2) facts

def Context.assume (context : Context) (condition : Expr) (taken : Bool) : Context :=
  (BytePredicate.decompose condition taken).foldl
    (fun current atom => current.assumeOne atom.1 atom.2) context

theorem Context.assume_facts (context : Context) (condition : Expr) (taken : Bool) :
    (context.assume condition taken).facts = assumeReference context.facts condition taken := by
  unfold Context.assume assumeReference
  generalize BytePredicate.decompose condition taken = atoms
  induction atoms generalizing context with
  | nil => rfl
  | cons atom atoms ih =>
      simp only [List.foldl_cons]
      rw [ih,Context.assumeOne_facts]

def Context.path (context : Context) (guards : List (Expr × Bool)) : Context :=
  guards.foldl (fun current guard => current.assume guard.1 guard.2) context

def pathReference (initial : List Fact) (guards : List (Expr × Bool)) : List Fact :=
  guards.foldl (fun facts guard => assumeReference facts guard.1 guard.2) initial

theorem Context.path_facts (context : Context) (guards : List (Expr × Bool)) :
    (context.path guards).facts = pathReference context.facts guards := by
  induction guards generalizing context with
  | nil => rfl
  | cons guard guards ih =>
    simp only [Context.path,pathReference,List.foldl_cons]
    rw [← Context.path,ih,Context.assume_facts]
    rfl

/-- A literal already names its only possible exact word. Even contradictory
    facts cannot produce a different singleton, so avoid hashing and looking up
    the expression before returning the same word. -/
def Index.exact {facts : List Fact} (index : Index facts) (expression : Expr) : Expr :=
  match expression with
  | .lit _ => expression
  | _ =>
    let range := index.bounds expression
    if range.lo == range.hi then numeral range.lo else expression

def Index.boundedMask {facts : List Fact} (index : Index facts) (value mask : Expr) : Bool :=
  match mask with
  | .lit m => Range.lowMask m.toNat && (index.bounds value).hi ≤ m.toNat
  | _ => false

def Index.mask {facts : List Fact} (index : Index facts) (left right : Expr) : Expr :=
  if index.boundedMask left right then left
  else if index.boundedMask right left then right
  else Expr.foldBinary 0x16 left right

theorem Index.boundedMask_eq {facts : List Fact} (index : Index facts) (value mask : Expr) :
    index.boundedMask value mask = MemoryBytes.boundedMask facts value mask := by
  cases mask <;> simp [Index.boundedMask,MemoryBytes.boundedMask,Index.bounds_eq]

theorem Index.mask_eq {facts : List Fact} (index : Index facts) (left right : Expr) :
    index.mask left right = maskUnder facts left right := by
  simp only [Index.mask,maskUnder,Index.boundedMask_eq]

def exactReference (facts : List Fact) (expression : Expr) : Expr :=
  let range := boundsWith facts expression
  if range.lo == range.hi then numeral range.lo else expression

/-- Intersecting any sequence of facts can only raise the starting lower
    endpoint and lower its upper endpoint, even when the result is empty. -/
private theorem refineBounds_tightens (facts : List Fact) (e : Expr) (start : Range) :
    start.lo ≤ (refineBounds facts e start).lo ∧ (refineBounds facts e start).hi ≤ start.hi := by
  induction facts generalizing start with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons fact rest ih =>
    simp only [refineBounds,List.foldl_cons]
    split
    next =>
      have tighter := ih (start.meet fact.2)
      exact ⟨Nat.le_trans (Nat.le_max_left _ _) tighter.1,
        Nat.le_trans tighter.2 (Nat.min_le_left _ _)⟩
    next => exact ih start

/-- A refined literal can be empty, but it can only be a singleton at its
    original word. The reference returns the original expression in both cases. -/
private theorem exactReference_literal (facts : List Fact) (word : UInt256) :
    exactReference facts (.lit word) = .lit word := by
  unfold exactReference
  rw [boundsWith]
  dsimp only
  split
  next same =>
    have endpoints := refineBounds_tightens facts (.lit word) (Range.exact word.toNat)
    simp only [beq_iff_eq] at same
    have low : (refineBounds facts (.lit word) (Range.exact word.toNat)).lo = word.toNat := by
      apply Nat.le_antisymm _ endpoints.1
      rw [same]
      exact endpoints.2
    rw [low]
    unfold numeral
    congr 1
    rcases word with ⟨n,h⟩
    simp [UInt256.ofNat,UInt256.toNat,Fin.ofNat,Nat.mod_eq_of_lt h]
  next => rfl

def simplifyReference (facts : List Fact) : Expr → Expr
  | e@(.ref _) | e@(.lit _) | e@(.sampledHash _) | e@(.sampledUnary _ _ _) => exactReference facts e
  | .unary op a =>
      let a := simplifyReference facts a
      exactReference facts ((scalar op [a]).getD (.unary op a))
  | .binary op a b =>
      let a := simplifyReference facts a
      let b := simplifyReference facts b
      let reduced := if op == 0x16 then maskUnder facts a b
        else (scalar op [a,b]).getD (.binary op a b)
      exactReference facts reduced
  | .ternary op a b c =>
      let a := simplifyReference facts a
      let b := simplifyReference facts b
      let c := simplifyReference facts c
      exactReference facts ((scalar op [a,b,c]).getD (.ternary op a b c))

/-- This is the original recursive byte-flow scalar reduction, with exactly
    the same EVM word folds and mask rules. The byte-flow client proves its
    equality to its former list-based function before using this entry. -/
def Index.simplify {facts : List Fact} (index : Index facts) : Expr → Expr
  | e@(.ref _) | e@(.lit _) | e@(.sampledHash _) | e@(.sampledUnary _ _ _) => index.exact e
  | .unary op a =>
      let a := index.simplify a
      index.exact ((scalar op [a]).getD (.unary op a))
  | .binary op a b =>
      let a := index.simplify a
      let b := index.simplify b
      let reduced := if op == 0x16 then index.mask a b
        else (scalar op [a,b]).getD (.binary op a b)
      index.exact reduced
  | .ternary op a b c =>
      let a := index.simplify a
      let b := index.simplify b
      let c := index.simplify c
      index.exact ((scalar op [a,b,c]).getD (.ternary op a b c))

theorem Index.exact_eq {facts : List Fact} (index : Index facts) (expression : Expr) :
    index.exact expression = exactReference facts expression := by
  cases expression <;> try exact (exactReference_literal facts _).symm
  all_goals simp only [Index.exact,exactReference,Index.bounds_eq]

theorem Index.simplify_eq {facts : List Fact} (index : Index facts) (expression : Expr) :
    index.simplify expression = simplifyReference facts expression := by
  induction expression <;>
    simp_all only [Index.simplify,simplifyReference,Index.exact_eq,Index.mask_eq]

end Decompiler.MemoryBytes.FactIndex
