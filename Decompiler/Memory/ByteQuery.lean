import Decompiler.Memory.ByteState

namespace Decompiler.MemoryBytes.ByteQuery

open EvmSemantics

/-- A supported scalar is total in the supplied SSA environment. Sampled
    expressions denote the already captured word, not another source read. -/
def scalarTotal : Expr → Bool
  | .ref _ | .lit _ | .sampledHash _ | .sampledUnary _ _ _ => true
  | .unary op a => (Word.unary op).isSome && scalarTotal a
  | .binary op a b => (Word.binary op).isSome && scalarTotal a && scalarTotal b
  | .ternary op a b c => (op == 8 || op == 9) &&
      scalarTotal a && scalarTotal b && scalarTotal c

/-- These syntactic lengths remain multiples of 32 even if word multiplication
    wraps: the word modulus is itself a multiple of 32. -/
def multiple32 : Expr → Bool
  | .lit n => n.toNat % 32 == 0
  | .binary 2 _ (.lit n) | .binary 2 (.lit n) _ => n.toNat % 32 == 0
  | _ => false

def wordSized : Value → Bool
  | .empty | .word _ | .storageWords _ _ _ => true
  | .zero n | .saved _ n | .region _ n | .source _ _ _ n | .slice _ _ n | .imageSlice _ _ n => multiple32 n
  | .concat a b | .select _ a b => wordSized a && wordSized b
  | _ => false

/-- Removal of unused bytes must not remove failed evaluation. In particular,
    a raw RETURNDATACOPY source is never declared total: even a zero-size copy
    can fail its source-range check. Saved captures are immutable total arrays;
    the real producing checkpoint and any source check remain frontend duties. -/
def total : Value → Bool
  | .empty => true
  | .word e | .byte e | .zero e | .saved _ e | .region _ e | .returnedPrefix _ e => scalarTotal e
  | .source kind _ p n => kind != .returndata && scalarTotal p && scalarTotal n
  | .storageWords _ p n => scalarTotal p && scalarTotal n
  | .concat a b => total a && total b
  | .slice a p n | .imageSlice a p n => total a && scalarTotal p && scalarTotal n
  | .select condition a b => scalarTotal condition && total a && total b
  | .imageWrite previous p words data => total previous && scalarTotal p && total data &&
      (!words || wordSized data)

/-- Exact lengths for byte producers used by interval checks. Complex shapes
    without an immediately visible length are conservatively left unchanged. -/
def width : Value → Option Expr
  | .empty => some (numeral 0)
  | .word _ => some (numeral 32)
  | .byte _ => some (numeral 1)
  | .zero n | .saved _ n | .region _ n | .source _ _ _ n | .slice _ _ n | .imageSlice _ _ n => some n
  | _ => none

/-- A word scatter can use an ordinary interval only when its entire byte
    span fits without wrapping. Possible wrap retains the scatter verbatim. -/
def linear (start size : Expr) (words : Bool) (data : Value) : Bool :=
  !words || (wordSized data && (bounds start).hi+(bounds size).hi ≤ UInt256.size)

def covers (start size query count : Expr) : Bool :=
  (distance start query).any fun offset => within offset count size

/-- Query-directed history reduction. An unrelated write is removed only if
    its address/data evaluation cannot fail; covered older history is removed
    only if that history cannot fail. All uncertain alias/wrap branches remain.
    The recursion follows the finite history structurally and adds no new
    expression dependencies. It does not change the full image used by future
    writes, and never enumerates a symbolic query's byte positions. -/
def prune (image : Value) (start size : Expr) : Value :=
  match image with
  | .imageWrite previous p words data =>
    let old := prune previous start size
    let retained := Value.imageWrite old p words data
    match width data with
    | none => retained
    | some length =>
      if scalarTotal length && linear p length words data then
        if scalarTotal p && total data && disjoint p length start size then old
        else if total previous && covers p length start size then
          .imageWrite .empty p words data
        else retained
      else retained
  | .select condition yes no => .select condition (prune yes start size) (prune no start size)
  | _ => image

end Decompiler.MemoryBytes.ByteQuery
