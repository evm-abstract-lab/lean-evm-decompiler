import Decompiler.Memory.ByteContext
import Std.Data.ExtHashMap.Lemmas

namespace Decompiler

/- Hashing selects a bucket only. The map still compares the complete
    expression, including every sampled checkpoint and argument. -/
deriving instance Hashable for Expr

namespace MemoryBytes.FactIndex

open EvmSemantics MemoryRange

/-- The private index is compared by lookup meaning, not insertion order or
    bucket capacity. Runtime lookup/insert remains the standard hash map; its
    extensional wrapper permits equality of independently assembled indexes. -/
private abbrev Table := Std.ExtHashMap Expr Range

private def refine (table : Table) (expression : Expr) (initial : Range) : Range :=
  (table[expression]?).map (initial.meet ·) |>.getD initial

private def prepend (table : Table) (fact : Fact) : Table :=
  table.insert fact.1 ((table[fact.1]?).map (fact.2.meet ·) |>.getD fact.2)

private theorem meet_assoc (a b c : Range) : (a.meet b).meet c = a.meet (b.meet c) := by
  cases a; cases b; cases c
  simp [Range.meet,Nat.max_assoc,Nat.min_assoc]

private theorem meet_comm (a b : Range) : a.meet b = b.meet a := by
  cases a; cases b
  simp [Range.meet,Nat.max_comm,Nat.min_comm]

private theorem refine_prepend (table : Table) (fact : Fact) (expression : Expr) (initial : Range) :
    refine (prepend table fact) expression initial =
      refine table expression (if fact.1 == expression then initial.meet fact.2 else initial) := by
  unfold prepend refine
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases same : fact.1 = expression
  · subst expression
    cases table[fact.1]? <;> simp [meet_assoc]
  · simp [same]

private theorem refine_meet (table : Table) (expression : Expr) (initial extra : Range) :
    refine table expression (initial.meet extra) = (refine table expression initial).meet extra := by
  cases found : table[expression]? with
  | none => simp [refine,found]
  | some bound => simp [refine,found,meet_assoc,meet_comm extra bound]

/-- The certificate covers every starting interval, including empty or
    out-of-word intervals. An absent key must leave that interval unchanged;
    inserting an unconditional `Range.top` would not be equivalent. -/
structure Index (facts : List Fact) where
  private table : Table
  correct : ∀ expression initial, refine table expression initial = refineBounds facts expression initial

/-- All initial intervals matter here. In particular, a missing key differs
    from an explicit top interval on an initial upper endpoint above that top.
    This recovers both key presence and its exact interval; querying only the
    ordinary word top would not justify extensional table equality. -/
private theorem option_eq_of_refine (left right : Option Range)
    (same : ∀ initial : Range,
      ((left.map (initial.meet ·)).getD initial) =
        ((right.map (initial.meet ·)).getD initial)) : left = right := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some right =>
      have unequal := congrArg Range.hi (same ⟨0,right.hi+1⟩)
      simp [Range.meet] at unequal
  | some left =>
    cases right with
    | none =>
      have unequal := congrArg Range.hi (same ⟨0,left.hi+1⟩)
      simp [Range.meet] at unequal
    | some right =>
      congr 1
      have equal := same ⟨0,max left.hi right.hi⟩
      cases left
      cases right
      simpa [Range.meet,Nat.min_eq_right (Nat.le_max_left _ _),
        Nat.min_eq_right (Nat.le_max_right _ _)] using equal

/-- The original all-initial-interval certificate fixes every optional lookup.
    Extensional map equality then removes construction history, and proof
    irrelevance removes only the evidence. No fact order is changed. -/
theorem Index.eq_of_same_facts {facts : List Fact} (left right : Index facts) : left = right := by
  have tables : left.table = right.table := by
    apply Std.ExtHashMap.ext_getElem?
    intro expression
    apply option_eq_of_refine
    intro initial
    exact (left.correct expression initial).trans (right.correct expression initial).symm
  cases left with
  | mk left proofLeft =>
    cases right with
    | mk right proofRight =>
      dsimp only at tables
      cases tables
      rfl

instance {facts : List Fact} : Subsingleton (Index facts) :=
  ⟨Index.eq_of_same_facts⟩

/-- Reuse the same runtime table when another ordered publication has
    exactly the same refinement for every expression and initial interval. -/
@[inline] def Index.ofRefineEq {facts published : List Fact} (index : Index facts)
    (same : ∀ expression initial, refineBounds facts expression initial =
      refineBounds published expression initial) : Index published :=
  ⟨index.table,fun expression initial => (index.correct expression initial).trans
    (same expression initial)⟩

def Index.empty : Index [] :=
  ⟨{},by intro expression initial; simp [refine,refineBounds]⟩

def Index.prepend {facts : List Fact} (index : Index facts) (fact : Fact) : Index (fact :: facts) :=
  ⟨FactIndex.prepend index.table fact,by
    intro expression initial
    rw [refine_prepend,index.correct]
    rfl⟩

def Index.ofFacts : (facts : List Fact) → Index facts
  | [] => .empty
  | fact :: facts => (ofFacts facts).prepend fact

def Index.prependAll {facts : List Fact} (index : Index facts) :
    (extra : List Fact) → Index (extra ++ facts)
  | [] => index
  | fact :: extra => (index.prependAll extra).prepend fact

def Index.appendOne {facts : List Fact} (index : Index facts) (fact : Fact) : Index (facts ++ [fact]) :=
  ⟨FactIndex.prepend index.table fact,by
    intro expression initial
    rw [refine_prepend]
    simp only [refineBounds,List.foldl_append,List.foldl_cons,List.foldl_nil]
    split
    · rw [refine_meet,index.correct]
      rfl
    · exact index.correct expression initial⟩

/-- Original dependent recursion, retained as the exact reference for the
    table-only implementation below. Passing the growing `facts ++ [fact]`
    argument to the recursive call survives native compilation even though
    the accumulated list is needed only to state the index's certificate. -/
def Index.appendReference {facts : List Fact} (index : Index facts) :
    (extra : List Fact) → Index (facts ++ extra)
  | [] => by simpa using index
  | fact :: extra => by
    simpa only [List.append_assoc,List.singleton_append] using
      (index.appendOne fact).appendReference extra

private theorem refine_foldl_prepend (table : Table) (extra : List Fact)
    (expression : Expr) (initial : Range) :
    refine (extra.foldl FactIndex.prepend table) expression initial =
      refineBounds extra expression (refine table expression initial) := by
  induction extra generalizing table with
  | nil => rfl
  | cons fact extra ih =>
      rw [List.foldl_cons,ih,refine_prepend]
      simp only [refineBounds,List.foldl_cons]
      split
      · rw [refine_meet]
      · rfl

/-- Extend the runtime table in one linear fold. The original fact prefix
    occurs only in erased certificate arguments: no growing list is copied
    between insertions. The order of inserts, repeated-key meets, absent-key
    behavior and every initial interval remain exactly those of the reference.
    In particular, empty or out-of-word intervals receive no special shortcut. -/
def Index.append {facts : List Fact} (index : Index facts)
    (extra : List Fact) : Index (facts ++ extra) :=
  ⟨extra.foldl FactIndex.prepend index.table,by
    intro expression initial
    rw [refine_foldl_prepend,index.correct]
    simp only [refineBounds,List.foldl_append]⟩

/-- Extensional equality of the complete certified index, for arbitrary fact
    lists and initial indexes. This connects the production implementation to
    the original recursion; it is stronger than agreement on ordinary bounds. -/
theorem Index.append_eq_reference {facts : List Fact} (index : Index facts)
    (extra : List Fact) : index.append extra = index.appendReference extra :=
  Index.eq_of_same_facts _ _

def Index.refine {facts : List Fact} (index : Index facts) (expression : Expr) (initial : Range) : Range :=
  FactIndex.refine index.table expression initial

theorem Index.refine_eq {facts : List Fact} (index : Index facts) (expression : Expr) (initial : Range) :
    index.refine expression initial = refineBounds facts expression initial := index.correct _ _

/-- Exactly the original structural interval operations, with an indexed
    meet at each node. Unsupported expressions retain the original top bound. -/
def Index.bounds {facts : List Fact} (index : Index facts) : Expr → Range
  | e@(.lit n) => index.refine e (Range.exact n.toNat)
  | e@(.unary 0x15 a) => index.refine e (index.bounds a).isZero
  | e@(.binary 1 a b) => index.refine e ((index.bounds a).add (index.bounds b))
  | e@(.binary 2 a b) => index.refine e ((index.bounds a).mul (index.bounds b))
  | e@(.binary 3 a b) => index.refine e ((index.bounds a).sub (index.bounds b))
  | e@(.binary 4 a b) => index.refine e ((index.bounds a).div (index.bounds b))
  | e@(.binary 0x10 a b) => index.refine e ((index.bounds a).lt (index.bounds b))
  | e@(.binary 0x14 a b) => index.refine e ((index.bounds a).eq (index.bounds b))
  | e@(.binary 0x16 a b) => index.refine e ((index.bounds a).land (index.bounds b))
  | e@(.binary 0x1c (.lit shift) a) => index.refine e
      (if shift.toNat ≥ 256 then Range.exact 0 else ⟨0,(index.bounds a).hi / 2^shift.toNat⟩)
  | e => index.refine e Range.top

theorem Index.bounds_eq {facts : List Fact} (index : Index facts) (expression : Expr) :
    index.bounds expression = boundsWith facts expression := by
  fun_induction boundsWith facts expression <;>
    simp_all [Index.bounds,Index.refine_eq]

/-- Indexed queries inherit the existing conditional interval theorem; no
    new source-validity assumption or path fact is introduced by the cache. -/
theorem Index.bounds_sound {facts : List Fact} (index : Index facts)
    (env : SSA.Ref → UInt256) (valid : FactsHold env facts) (expression : Expr)
    {value : UInt256} (actual : expression.eval env = some value) :
    (index.bounds expression).holds value := by
  rw [index.bounds_eq]
  exact boundsWith_sound env facts expression valid actual

end MemoryBytes.FactIndex
end Decompiler
