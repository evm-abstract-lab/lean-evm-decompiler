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

def prepare (ranges : CooperativeRange.Table) (guards : List (Expr × Bool)) :
    Prepared ranges guards :=
  ⟨ByteGuardPrefix.build (CooperativeRange.forExprs ranges (guards.map Prod.fst)) guards,rfl⟩

/-- Operand selection remains per query. Only guard derivation is reused;
    callers still append current successful-access evidence afterward. -/
def Prepared.query {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) : Context :=
  (Context.ofFacts (CooperativeRange.forExprs ranges
    (expressions ++ guards.map Prod.fst))).prependAll prepared.added

theorem Prepared.query_eq {ranges : CooperativeRange.Table} {guards : List (Expr × Bool)}
    (prepared : Prepared ranges guards) (expressions : List Expr) :
    prepared.query expressions = reference ranges guards expressions := by
  unfold Prepared.query reference
  rw [prepared.correct]
  have agrees := CooperativeRange.forExprs_guard_agrees ranges expressions (guards.map Prod.fst)
  have support : (guards.map Prod.fst).flatMap nodes =
      guards.flatMap (fun guard => nodes guard.1) := by simp only [List.flatMap_map]
  rw [support] at agrees
  rw [← ByteGuardPrefix.build_congr _ _ guards agrees]
  exact ByteGuardPrefix.replay _ guards

end Decompiler.MemoryBytes.ByteGuardQuery
