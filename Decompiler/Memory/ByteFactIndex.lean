import Decompiler.Memory.ByteContext
import Std.Data.HashMap.Lemmas

namespace Decompiler

/- Hashing selects a bucket only. The map still compares the complete
    expression, including every sampled checkpoint and argument. -/
deriving instance Hashable for Expr

namespace MemoryBytes.FactIndex

open EvmSemantics MemoryRange

private abbrev Table := Std.HashMap Expr Range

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
  rw [Std.HashMap.getElem?_insert]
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

/-- Extend an already built index. The list parameter appears only in the
    type: repeated scalar queries do not reconstruct or rescan the old list. -/
def Index.append {facts : List Fact} (index : Index facts) :
    (extra : List Fact) → Index (facts ++ extra)
  | [] => by simpa using index
  | fact :: extra => by
    simpa only [List.append_assoc,List.singleton_append] using (index.appendOne fact).append extra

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
