import Decompiler.Memory.ByteGuardPrefix
import Decompiler.Memory.CooperativeRangeSupport

namespace Decompiler.MemoryBytes.ByteGuardQuery

open ByteGuardSupport FactIndex

/-- The complete original query, including every operand fact in its
    original order. This remains the independent pure reference. -/
def reference (ranges : CooperativeRange.Table) (guards : List (Expr × Bool))
    (expressions : List Expr) : Context :=
  (Context.ofFacts (CooperativeRange.forExprs ranges
    (expressions ++ guards.map Prod.fst))).path guards

/-- A reusable guard prefix belongs to these complete guards and these
    source-range facts. The certificate is erased; it is never an extra
    runtime comparison or a weaker replacement of the incoming context. -/
structure Prepared (ranges : CooperativeRange.Table) (guards : List (Expr × Bool)) where
  added : List Fact
  correct : added = ByteGuardPrefix.build
    (CooperativeRange.forExprs ranges (guards.map Prod.fst)) guards
  /-- The first occurrences in the guard suffix, in source traversal order. -/
  source : List Fact
  sourceCorrect : source = CooperativeRange.forExprs ranges (guards.map Prod.fst)
  /-- Store both the ordered guard-only publication and its complete index.
      Queries with operands extend this same index. -/
  base : Context
  baseFacts : base.facts = added ++ source

def prepare (ranges : CooperativeRange.Table) (guards : List (Expr × Bool)) :
    Prepared ranges guards :=
  let source := CooperativeRange.forExprs ranges (guards.map Prod.fst)
  let added := ByteGuardPrefix.build source guards
  ⟨added,rfl,source,rfl,Context.ofFacts (added ++ source),rfl⟩

private def rawOperands (ranges : CooperativeRange.Table) (expressions : List Expr) : List Fact :=
  expressions.foldr (CooperativeRange.factsAcc ranges) []

/-- Operand first occurrences precede all guard atoms that they do not
    already supply. The map is used only to filter the stored ordered suffix. -/
def Prepared.select {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) : List Fact :=
  (CooperativeRange.distinctPrefix (rawOperands ranges expressions) {}).before prepared.source

theorem Prepared.select_eq {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) :
    prepared.select expressions =
      CooperativeRange.forExprs ranges (expressions ++ guards.map Prod.fst) := by
  simp only [Prepared.select,prepared.sourceCorrect,CooperativeRange.forExprs,rawOperands,
    CooperativeRange.distinctPrefix_before,CooperativeRange.factsAcc_fold,List.flatMap_append]

private theorem refine_append (first rest : List Fact) (expression : Expr)
    (initial : MemoryRange.Range) :
    refineBounds (first ++ rest) expression initial =
      refineBounds rest expression (refineBounds first expression initial) := by
  simp only [refineBounds,List.foldl_append]

private theorem Prepared.index_eq {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) (expression : Expr)
    (initial : MemoryRange.Range) :
    refineBounds (prepared.base.facts ++
      (CooperativeRange.distinctPrefix (rawOperands ranges expressions) {}).facts) expression initial =
    refineBounds (prepared.added ++ prepared.select expressions) expression initial := by
  rw [prepared.baseFacts,prepared.sourceCorrect,CooperativeRange.distinctPrefix_facts,prepared.select_eq]
  simp only [refine_append]
  exact (CooperativeRange.forExprs_refine_append ranges expressions (guards.map Prod.fst) expression
    (refineBounds prepared.added expression initial)).symm

/-- Publish the same ordered facts as the original query while inserting
    only the operand first occurrences into the already indexed guard context.
    An overlapping atom has its identical source bound on both sides, as
    established for arbitrary intervals by `forExprs_refine_append`. -/
def Prepared.query {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) : Context :=
  let raw := rawOperands ranges expressions
  if raw.isEmpty then prepared.base else
    let selection := CooperativeRange.distinctPrefix raw {}
    ⟨prepared.added ++ selection.before prepared.source,
      (prepared.base.index.append selection.facts).ofRefineEq (prepared.index_eq expressions)⟩

private theorem Prepared.query_facts {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) :
    (prepared.query expressions).facts = prepared.added ++ prepared.select expressions := by
  by_cases empty : rawOperands ranges expressions = []
  · simp [Prepared.query,Prepared.select,empty,prepared.baseFacts,
      CooperativeRange.distinctPrefix_empty_before]
  · simp only [Prepared.query,List.isEmpty_iff,ite_eq_right empty,Prepared.select]

theorem Prepared.query_eq {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) :
    prepared.query expressions = reference ranges guards expressions := by
  have original :
      (Context.ofFacts (CooperativeRange.forExprs ranges
        (expressions ++ guards.map Prod.fst))).prependAll prepared.added =
      reference ranges guards expressions := by
    unfold reference
    rw [prepared.correct]
    have agrees := CooperativeRange.forExprs_guard_agrees ranges expressions (guards.map Prod.fst)
    have support : (guards.map Prod.fst).flatMap nodes =
        guards.flatMap (fun guard => nodes guard.1) := by simp only [List.flatMap_map]
    rw [support] at agrees
    rw [← ByteGuardPrefix.build_congr _ _ guards agrees]
    exact ByteGuardPrefix.replay _ guards
  -- Both constructions publish identical ordered facts. The index equality
  -- is extensional and uses every initial interval; it is not definitional
  -- equality of two hash maps built in different insertion orders.
  apply Context.eq_of_facts
  rw [prepared.query_facts,prepared.select_eq]
  simpa only [Context.prependAll,Context.ofFacts] using
    congrArg Context.facts original

end Decompiler.MemoryBytes.ByteGuardQuery
