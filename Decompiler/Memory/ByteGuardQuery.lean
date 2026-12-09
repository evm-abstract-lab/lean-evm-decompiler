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
  /-- Store the entire derived guard index once. Its semantic certificate is
      tied to the exact ordered prefix, including contradictory intervals. -/
  index : Index added
  /-- Retain the raw guard-fact suffix before deduplication. An operand may
      mention a guard's source atom first, so caching an already deduplicated
      concatenation would need a different first-occurrence argument. -/
  sourceTail : List Fact
  sourceTailCorrect : sourceTail =
    (guards.map Prod.fst).foldr (CooperativeRange.factsAcc ranges) []

def prepare (ranges : CooperativeRange.Table) (guards : List (Expr × Bool)) :
    Prepared ranges guards :=
  let sourceTail := (guards.map Prod.fst).foldr (CooperativeRange.factsAcc ranges) []
  let added := ByteGuardPrefix.build (CooperativeRange.distinct sourceTail {}) guards
  ⟨added,rfl,Index.ofFacts added,sourceTail,rfl⟩

/-- Prepend this query's actual operand occurrences to the unchanged raw guard
    suffix, then run the original ordered distinct filter. No map union or
    set enumeration supplies the published fact order. -/
def Prepared.select {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) : List Fact :=
  CooperativeRange.distinct
    (expressions.foldr (CooperativeRange.factsAcc ranges) prepared.sourceTail) {}

theorem Prepared.select_eq {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) :
    prepared.select expressions =
      CooperativeRange.forExprs ranges (expressions ++ guards.map Prod.fst) := by
  simp only [Prepared.select,prepared.sourceTailCorrect,CooperativeRange.forExprs,List.foldr_append]

/-- Keep exactly the original operand/guard-source selection and publication
    order. The already indexed branch prefix is extended by those selected
    facts instead of being inserted again for every query. Current completed
    access evidence is still added afterward by the caller. -/
def Prepared.query {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) : Context :=
  let selected := prepared.select expressions
  ⟨prepared.added ++ selected,prepared.index.append selected⟩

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
  simpa only [Prepared.query,Prepared.select_eq,Context.prependAll,Context.ofFacts] using
    congrArg Context.facts original

end Decompiler.MemoryBytes.ByteGuardQuery
