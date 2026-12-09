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
      beq_iff_eq,if_neg sameKey,different,false_or]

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

end Decompiler.MemoryBytes.CooperativeRange
