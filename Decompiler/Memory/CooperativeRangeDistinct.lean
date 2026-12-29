import Decompiler.Memory.CooperativeRange

namespace Decompiler.MemoryBytes.CooperativeRange

private theorem seen_insert (seen : Std.HashMap Nat (List Expr)) (first expression : Expr) :
    expression ∈ (seen.insert (sourceKey first) (first :: seen.getD (sourceKey first) [])).getD
      (sourceKey expression) [] ↔
      expression = first ∨ expression ∈ seen.getD (sourceKey expression) [] := by
  by_cases sameKey : sourceKey first = sourceKey expression
  · rw [sameKey]
    simp only [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert_self,
      Option.getD_some,List.mem_cons]
  · have different : expression ≠ first := by
      intro same
      subst expression
      exact sameKey rfl
    simp only [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert,
      beq_iff_eq,ite_eq_right sameKey,different,false_or]

/-- Deduplication keeps the first occurrence of every as-yet-unseen source
    expression. The statement does not assume that duplicate expressions
    carry equal ranges; their first associated range still wins. Hash-bucket
    collisions cannot remove another expression. -/
theorem distinct_expr_mem (items : List Fact) (seen : Std.HashMap Nat (List Expr))
    (expression : Expr) :
    expression ∈ (distinct items seen).map Prod.fst ↔
      expression ∈ items.map Prod.fst ∧ expression ∉ seen.getD (sourceKey expression) [] := by
  induction items generalizing seen with
  | nil => simp [distinct]
  | cons first rest ih =>
    by_cases already : (seen.getD (sourceKey first.1) []).contains first.1 = true
    · have present : first.1 ∈ seen.getD (sourceKey first.1) [] :=
        List.contains_iff_mem.mp already
      simp only [distinct,already,↓reduceIte,ih,List.map_cons,List.mem_cons]
      by_cases same : expression = first.1
      · subst expression
        simp only [present,not_true_eq_false,and_false]
      · simp only [same,false_or]
    · have absent : first.1 ∉ seen.getD (sourceKey first.1) [] := by
        intro present
        exact already (List.contains_iff_mem.mpr present)
      simp only [distinct,already,Bool.false_eq_true,↓reduceIte,List.map_cons,List.mem_cons,ih,seen_insert]
      by_cases same : expression = first.1
      · subst expression
        simp only [true_or,absent,not_false_eq_true,and_true,not_true_eq_false,and_false]
      · simp only [same,false_or]

theorem distinct_empty_expr_mem (items : List Fact) (expression : Expr) :
    expression ∈ (distinct items {}).map Prod.fst ↔ expression ∈ items.map Prod.fst := by
  rw [distinct_expr_mem]
  simp

/-- The first occurrences in the operand prefix and the buckets needed to
    suppress those same expressions in an independently prepared guard suffix. -/
structure DistinctPrefix where
  facts : List Fact
  seen : Std.HashMap Nat (List Expr)

def distinctPrefix : List Fact → Std.HashMap Nat (List Expr) → DistinctPrefix
  | [],seen => ⟨[],seen⟩
  | first :: rest,seen =>
      let key := sourceKey first.1
      let bucket := seen.getD key []
      if bucket.contains first.1 then distinctPrefix rest seen
      else
        let next := distinctPrefix rest (seen.insert key (first.1 :: bucket))
        ⟨first :: next.facts,next.seen⟩

theorem distinctPrefix_facts (items : List Fact) (seen : Std.HashMap Nat (List Expr)) :
    (distinctPrefix items seen).facts = distinct items seen := by
  induction items generalizing seen with
  | nil => rfl
  | cons first rest ih =>
    simp only [distinctPrefix,distinct]
    split <;> simp only [ih]

private theorem distinctPrefix_append (items suffix : List Fact)
    (seen : Std.HashMap Nat (List Expr)) :
    distinct (items ++ suffix) seen =
      (distinctPrefix items seen).facts ++ distinct suffix (distinctPrefix items seen).seen := by
  induction items generalizing seen with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.cons_append,distinct,distinctPrefix]
    split <;> simp only [ih,List.cons_append]

private def unvisited (seen : Std.HashMap Nat (List Expr)) (item : Fact) : Bool :=
  decide (item.1 ∉ seen.getD (sourceKey item.1) [])

/-- Moving a fixed set of already visited expressions outside the ordered
    distinct traversal preserves the first attached fact, even when later
    occurrences carry different ranges. A bucket collision is checked with
    full expression equality. -/
private theorem distinct_filter (items : List Fact)
    (blocked left right : Std.HashMap Nat (List Expr))
    (same : ∀ e, e ∈ right.getD (sourceKey e) [] ↔
      e ∈ left.getD (sourceKey e) [] ∨ e ∈ blocked.getD (sourceKey e) []) :
    distinct items right = (distinct items left).filter (unvisited blocked) := by
  induction items generalizing left right with
  | nil => rfl
  | cons first rest ih =>
    by_cases inLeft : first.1 ∈ left.getD (sourceKey first.1) []
    · have inRight := (same first.1).mpr (Or.inl inLeft)
      simpa only [distinct,List.contains_iff_mem,ite_eq_left inLeft,ite_eq_left inRight] using
        ih left right same
    · by_cases inBlocked : first.1 ∈ blocked.getD (sourceKey first.1) []
      · have inRight := (same first.1).mpr (Or.inr inBlocked)
        simp only [distinct,List.contains_iff_mem,ite_eq_left inRight,ite_eq_right inLeft,
          List.filter_cons,unvisited,decide_eq_true_eq,inBlocked,not_true_eq_false,ite_false]
        apply ih
        intro e
        rw [same,seen_insert]
        by_cases eq : e = first.1
        · subst e
          simp [inBlocked]
        · simp [eq]
      · have noRight : first.1 ∉ right.getD (sourceKey first.1) [] :=
          fun h => ((same first.1).mp h).elim inLeft inBlocked
        simp only [distinct,List.contains_iff_mem,ite_eq_right noRight,ite_eq_right inLeft,
          List.filter_cons,unvisited,decide_eq_true_eq,ite_eq_left inBlocked]
        congr 1
        apply ih
        intro e
        rw [seen_insert,seen_insert,same,or_assoc]

/-- The suffix already contains its own first occurrences. It only needs a
    membership check against operand buckets, without further guard inserts. -/
def DistinctPrefix.before (selection : DistinctPrefix) (suffix : List Fact) : List Fact :=
  selection.facts ++ suffix.filter (unvisited selection.seen)

theorem distinctPrefix_empty_before (suffix : List Fact) :
    (distinctPrefix [] {}).before suffix = suffix := by
  simp [distinctPrefix,DistinctPrefix.before,unvisited]

theorem distinctPrefix_before (items suffix : List Fact) (seen : Std.HashMap Nat (List Expr)) :
    (distinctPrefix items seen).before (distinct suffix {}) = distinct (items ++ suffix) seen := by
  rw [distinctPrefix_append,DistinctPrefix.before]
  congr 1
  symm
  apply distinct_filter
  intro expression
  simp

end Decompiler.MemoryBytes.CooperativeRange
