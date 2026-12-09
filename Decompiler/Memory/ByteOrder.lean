import Decompiler.Memory.ByteWordOffset
import Decompiler.Memory.ByteQuery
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

/-- A natural order proposal. The modular difference is usable only when
    adding its complete upper bound to the first word cannot wrap. Equal
    intervals alone never identify two sampled values. -/
def core (facts : List Fact) (left right : Expr) : Bool :=
  left == right ||
    (boundsWith facts left).hi ≤ (boundsWith facts right).lo ||
    (boundsWith facts left).hi +
      (boundsWith facts (gap left right)).hi < UInt256.size

/-- One proved comparison can connect two arithmetic offsets. A false LT
    supplies right ≤ left. Requiring successful endpoint evaluation prevents
    a vacuous fact about an unsupported expression from proving an order. -/
def through (facts : List Fact) (first last : Expr) (fact : Fact) : Bool :=
  match fact with
  | (.binary 0x10 left right,range) =>
      range.hi == 0 && ByteQuery.scalarTotal left && ByteQuery.scalarTotal right &&
        core facts first right && core facts left last
  | _ => false

def atMost (facts : List Fact) (left right : Expr) : Bool :=
  core facts left right || facts.any (through facts left right)

/-- Memory endpoints are natural additions, even though address expressions
    are words. The endpoint fit is checked separately from scalar order. -/
def before (facts : List Fact) (start size next : Expr) : Bool :=
  (boundsWith facts start).hi + (boundsWith facts size).hi < UInt256.size &&
    atMost facts (.binary 1 start size) next

def disjoint (facts : List Fact) (p n q m : Expr) : Bool :=
  before facts p n q || before facts q m p

end Decompiler.MemoryBytes.ByteOrder
