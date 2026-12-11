import Decompiler.Memory.ByteWordOffset
import Decompiler.Memory.ByteQuery
import Decompiler.Memory.ByteFactIndex
import Decompiler.Reading.ByteCanonicalScalars

namespace Decompiler.MemoryBytes.ByteOrder

open EvmSemantics

/-- One strict bottom-up scalar pass also cancels a total common address
    left inside a normalized sum, such as `(base-base)+64`. This is still a
    word displacement; the order check below separately excludes wrapping. -/
def gap (left right : Expr) : Expr :=
  Reading.ByteCanonical.Scalars.pass (ByteWordOffset.relative left right)

theorem gap_eval (env : SSA.Ref → UInt256) (left right : Expr) :
    (gap left right).eval env = (Expr.binary 3 right left).eval env := by
  rw [gap,Reading.ByteCanonical.Scalars.pass_eval,ByteWordOffset.relative_eval]

namespace BoundsQuery

/-- A natural order proposal. The modular difference is usable only when
    adding its complete upper bound to the first word cannot wrap. Equal
    intervals alone never identify two sampled values. -/
@[inline] def core (bound : Expr → MemoryRange.Range) (left right : Expr) : Bool :=
  left == right ||
    (bound left).hi ≤ (bound right).lo ||
    (bound left).hi + (bound (gap left right)).hi < UInt256.size

/-- One proved comparison can connect two arithmetic offsets. A false LT
    supplies right ≤ left. Requiring successful endpoint evaluation prevents
    a vacuous fact about an unsupported expression from proving an order. -/
@[inline] def through (bound : Expr → MemoryRange.Range) (first last : Expr) (fact : Fact) : Bool :=
  match fact with
  | (.binary 0x10 left right,range) =>
      range.hi == 0 && ByteQuery.scalarTotal left && ByteQuery.scalarTotal right &&
        core bound first right && core bound left last
  | _ => false

@[inline] def atMost (bound : Expr → MemoryRange.Range) (facts : List Fact) (left right : Expr) : Bool :=
  core bound left right || facts.any (through bound left right)

/-- Memory endpoints are natural additions, even though address expressions
    are words. The endpoint fit is checked separately from scalar order. -/
@[inline] def before (bound : Expr → MemoryRange.Range) (facts : List Fact) (start size next : Expr) : Bool :=
  (bound start).hi + (bound size).hi < UInt256.size &&
    atMost bound facts (.binary 1 start size) next

end BoundsQuery

def core (facts : List Fact) := BoundsQuery.core (boundsWith facts)
def through (facts : List Fact) := BoundsQuery.through (boundsWith facts)
def atMost (facts : List Fact) := BoundsQuery.atMost (boundsWith facts) facts
def before (facts : List Fact) := BoundsQuery.before (boundsWith facts) facts

/-- Both candidate orderings and each comparison along a false LT fact
    query the same incoming intervals. Keep the original fact list for that
    ordered scan, and share its certified interval lookup across all calls. -/
def disjointWithIndex {facts : List Fact} (index : FactIndex.Index facts)
    (p n q m : Expr) : Bool :=
  BoundsQuery.before index.bounds facts p n q || BoundsQuery.before index.bounds facts q m p

/-- Even contradictory intervals or repeated facts give the exact Boolean
    from the list-based order checks. The index contract covers every starting
    interval; this equality needs no validity or execution assumptions. -/
theorem disjointWithIndex_eq {facts : List Fact} (index : FactIndex.Index facts) (p n q m : Expr) :
    disjointWithIndex index p n q m = (before facts p n q || before facts q m p) := by
  have lookup : index.bounds = boundsWith facts := funext index.bounds_eq
  simp only [disjointWithIndex,lookup,before]

def disjoint (facts : List Fact) (p n q m : Expr) : Bool :=
  disjointWithIndex (FactIndex.Index.ofFacts facts) p n q m

theorem disjoint_eq_reference (facts : List Fact) (p n q m : Expr) :
    disjoint facts p n q m = (before facts p n q || before facts q m p) :=
  disjointWithIndex_eq _ _ _ _ _

end Decompiler.MemoryBytes.ByteOrder
