import Decompiler.Memory.CooperativeRangeDistinct
import Decompiler.Memory.ByteGuardSupport

namespace Decompiler.MemoryBytes.CooperativeRange

open MemoryRange ByteGuardSupport

/-- These are precisely the source observations selected from the table.
    Entry parameters and compound expressions do not receive new table facts. -/
def atom : Expr → Bool
  | .ref (.word _) | .sampledHash _ | .sampledUnary _ _ _ => true
  | _ => false

private theorem facts_member (table : Table) (parent expression : Expr) (range : Range) :
    (expression,range) ∈ facts table parent ↔
      expression ∈ nodes parent ∧ atom expression = true ∧
        table[sourceKey expression]? = some range := by
  induction parent with
  | ref reference =>
    cases reference with
    | entry block depth =>
      simp only [facts,nodes,List.not_mem_nil,List.mem_singleton,false_iff]
      rintro ⟨rfl,impossible,_⟩
      cases impossible
    | word site =>
      simp only [facts,List.mem_map,Option.mem_toList,nodes,List.mem_singleton]
      constructor
      · rintro ⟨bound,known,same⟩
        cases same
        exact ⟨rfl,rfl,known⟩
      · rintro ⟨rfl,_,known⟩
        exact ⟨range,known,rfl⟩
  | sampledHash site | sampledUnary site op argument ih =>
      simp only [facts,List.mem_map,Option.mem_toList,nodes,List.mem_singleton]
      constructor
      · rintro ⟨bound,known,same⟩
        cases same
        exact ⟨rfl,rfl,known⟩
      · rintro ⟨rfl,_,known⟩
        exact ⟨range,known,rfl⟩
  | lit word =>
      simp only [facts,nodes,List.not_mem_nil,List.mem_singleton,false_iff]
      rintro ⟨rfl,impossible,_⟩
      cases impossible
  | unary op child ih =>
      by_cases same : expression = .unary op child
      · subst expression
        simp only [facts,ih,nodes,List.mem_cons,atom,Bool.false_eq_true,and_false,false_and]
      · simp only [facts,ih,nodes,List.mem_cons,same,false_or]
  | binary op left right ih jh =>
      by_cases same : expression = .binary op left right
      · subst expression
        simp only [facts,List.mem_append,ih,jh,nodes,List.mem_cons,atom,Bool.false_eq_true,
          and_false,false_and,or_self]
      · simp only [facts,List.mem_append,ih,jh,nodes,List.mem_cons,same,false_or,or_and_right]
  | ternary op first second third ih jh kh =>
      by_cases same : expression = .ternary op first second third
      · subst expression
        simp only [facts,List.mem_append,ih,jh,kh,nodes,List.mem_cons,atom,Bool.false_eq_true,
          and_false,false_and,or_self]
      · simp only [facts,List.mem_append,ih,jh,kh,nodes,List.mem_cons,same,false_or,or_and_right]

private theorem raw_member (table : Table) (expressions : List Expr)
    (expression : Expr) (range : Range) :
    (expression,range) ∈ expressions.flatMap (facts table) ↔
      expression ∈ expressions.flatMap nodes ∧ atom expression = true ∧
        table[sourceKey expression]? = some range := by
  constructor
  · intro member
    obtain ⟨parent,inside,found⟩ := List.mem_flatMap.mp member
    obtain ⟨within,source,bound⟩ := (facts_member table parent expression range).mp found
    exact ⟨List.mem_flatMap.mpr ⟨parent,inside,within⟩,source,bound⟩
  · rintro ⟨member,source,bound⟩
    obtain ⟨parent,inside,within⟩ := List.mem_flatMap.mp member
    exact List.mem_flatMap.mpr ⟨parent,inside,
      (facts_member table parent expression range).mpr ⟨within,source,bound⟩⟩

/-- Exact membership after ordered deduplication. Every selected occurrence
    of one source expression receives the same table range; keeping its first
    occurrence therefore preserves both the expression and its evidence. -/
theorem forExprs_member (table : Table) (expressions : List Expr)
    (expression : Expr) (range : Range) :
    (expression,range) ∈ forExprs table expressions ↔
      expression ∈ expressions.flatMap nodes ∧ atom expression = true ∧
        table[sourceKey expression]? = some range := by
  rw [forExprs_eq_original]
  constructor
  · intro member
    exact (raw_member table expressions expression range).mp (distinct_member _ _ _ member)
  · intro known
    have raw := (raw_member table expressions expression range).mpr known
    have present : expression ∈
        (distinct (expressions.flatMap (facts table)) {}).map Prod.fst :=
      (distinct_empty_expr_mem _ expression).mpr (List.mem_map.mpr ⟨(expression,range),raw,rfl⟩)
    obtain ⟨⟨candidate,bound⟩,member,same⟩ := List.mem_map.mp present
    change candidate = expression at same
    subst candidate
    have original := (raw_member table expressions expression bound).mp
      (distinct_member _ _ _ member)
    have equal : bound = range := Option.some.inj (original.2.2.symm.trans known.2.2)
    simpa only [equal] using member

private theorem meet_repeat (initial range : Range) :
    (initial.meet range).meet range = initial.meet range := by
  cases initial
  cases range
  simp [Range.meet,Nat.max_assoc,Nat.min_assoc]

private theorem refine_uniform (items : List Fact) (expression : Expr) (range initial : Range)
    (uniform : ∀ item ∈ items, item.1 = expression → item.2 = range) :
    refineBounds items expression initial =
      if expression ∈ items.map Prod.fst then initial.meet range else initial := by
  induction items generalizing initial with
  | nil => simp [refineBounds]
  | cons first rest ih =>
    have tail : ∀ item ∈ rest, item.1 = expression → item.2 = range :=
      fun item member => uniform item (List.mem_cons_of_mem _ member)
    by_cases same : first.1 = expression
    · have value := uniform first (by simp) same
      simp only [refineBounds,List.foldl_cons]
      change refineBounds rest expression
        (if first.1 == expression then initial.meet first.2 else initial) = _
      simp only [beq_iff_eq,ite_eq_left same]
      rw [value,ih _ tail]
      simp only [List.map_cons,List.mem_cons,same,true_or,↓reduceIte,meet_repeat]
      split <;> rfl
    · simp only [refineBounds,List.foldl_cons]
      change refineBounds rest expression
        (if first.1 == expression then initial.meet first.2 else initial) = _
      simp only [beq_iff_eq,ite_eq_right same]
      rw [ih _ tail]
      simp only [List.map_cons,List.mem_cons,Ne.symm same,false_or]

private theorem refine_absent (items : List Fact) (expression : Expr) (initial : Range)
    (absent : expression ∉ items.map Prod.fst) : refineBounds items expression initial = initial := by
  have uniform : ∀ item ∈ items, item.1 = expression → item.2 = Range.top := by
    intro item member same
    exact False.elim (absent (List.mem_map.mpr ⟨item,member,same⟩))
  rw [refine_uniform items expression Range.top initial uniform,ite_eq_right absent]

/-- On a node present in the requested expression trees, the selected facts
    refine an arbitrary initial interval by exactly its optional source bound.
    In particular, an absent source fact does not introduce Range.top. -/
theorem forExprs_refine (table : Table) (expressions : List Expr) (expression : Expr)
    (initial : Range) (inside : expression ∈ expressions.flatMap nodes) :
    refineBounds (forExprs table expressions) expression initial =
      if atom expression then (table[sourceKey expression]?).map (initial.meet ·) |>.getD initial
      else initial := by
  by_cases source : atom expression = true
  · simp only [source,↓reduceIte]
    cases found : table[sourceKey expression]? with
    | none =>
      simp only [Option.map_none,Option.getD_none]
      apply refine_absent
      rintro member
      obtain ⟨⟨candidate,bound⟩,member,same⟩ := List.mem_map.mp member
      change candidate = expression at same
      subst candidate
      have known := (forExprs_member table expressions expression bound).mp member
      have impossible := found.symm.trans known.2.2
      cases impossible
    | some range =>
      simp only [Option.map_some,Option.getD_some]
      have uniform : ∀ item ∈ forExprs table expressions,
          item.1 = expression → item.2 = range := by
        rintro ⟨candidate,bound⟩ member same
        change candidate = expression at same
        subst candidate
        have known := (forExprs_member table expressions expression bound).mp member
        exact Option.some.inj (known.2.2.symm.trans found)
      have present : expression ∈ (forExprs table expressions).map Prod.fst :=
        List.mem_map.mpr ⟨(expression,range),
          (forExprs_member table expressions expression range).mpr ⟨inside,source,found⟩,rfl⟩
      rw [refine_uniform _ _ range _ uniform,ite_eq_left present]
  · simp only [source]
    apply refine_absent
    intro member
    obtain ⟨⟨candidate,bound⟩,member,same⟩ := List.mem_map.mp member
    change candidate = expression at same
    subst candidate
    exact source ((forExprs_member table expressions expression bound).mp member).2.1

/-- Operand facts remain in the published list, but cannot change interval
    queries on guard subexpressions. Both selections use the same immutable
    table and sample identities; no assumption about numerical values is used. -/
theorem forExprs_guard_agrees (table : Table) (extras guards : List Expr) :
    Agrees (guards.flatMap nodes)
      (forExprs table (extras ++ guards)) (forExprs table guards) := by
  intro expression member initial
  have extended : expression ∈ (extras ++ guards).flatMap nodes := by
    rw [List.flatMap_append]
    exact List.mem_append_right _ member
  rw [forExprs_refine table (extras ++ guards) expression initial extended,
    forExprs_refine table guards expression initial member]

/-- When an operand and a guard both mention an atom, both use the same
    optional range from this table. Meeting it twice has the same endpoints
    as the single first occurrence. This covers absent atoms, empty ranges,
    and arbitrary starting intervals. -/
theorem forExprs_refine_append (table : Table) (operands guards : List Expr)
    (expression : Expr) (initial : Range) :
    refineBounds (forExprs table (operands ++ guards)) expression initial =
      refineBounds (forExprs table operands) expression
        (refineBounds (forExprs table guards) expression initial) := by
  have lookup (items : List Expr) (start : Range) :
      refineBounds (forExprs table items) expression start =
        if expression ∈ items.flatMap nodes then
          if atom expression then (table[sourceKey expression]?).map (start.meet ·) |>.getD start
          else start
        else start := by
    by_cases member : expression ∈ items.flatMap nodes
    · simpa only [ite_eq_left member] using forExprs_refine table items expression start member
    · rw [ite_eq_right member]
      apply refine_absent
      rintro present
      obtain ⟨⟨_,bound⟩,inside,rfl⟩ := List.mem_map.mp present
      exact member ((forExprs_member table items _ bound).mp inside).1
  rw [lookup,lookup guards,lookup operands]
  simp only [List.flatMap_append,List.mem_append]
  by_cases operand : expression ∈ operands.flatMap nodes <;>
    by_cases guard : expression ∈ guards.flatMap nodes <;>
    cases atom expression <;> cases table[sourceKey expression]? <;>
    simp [operand,guard,meet_repeat]

end Decompiler.MemoryBytes.CooperativeRange
