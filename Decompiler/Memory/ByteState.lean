import Decompiler.Memory.ByteValue
import Decompiler.Memory.Range

namespace Decompiler.MemoryBytes

open EvmSemantics
open MemoryRange

/-- Scalar bounds are derived from the expression itself, never from an
    assumed contract ABI or a user supplied length limit. -/
def bounds : Expr → Range
  | .lit n => Range.exact n.toNat
  | .unary 0x15 a => (bounds a).isZero
  | .binary 1 a b => (bounds a).add (bounds b)
  | .binary 2 a b => (bounds a).mul (bounds b)
  | .binary 3 a b => (bounds a).sub (bounds b)
  | .binary 4 a b => (bounds a).div (bounds b)
  | .binary 0x10 a b => (bounds a).lt (bounds b)
  | .binary 0x14 a b => (bounds a).eq (bounds b)
  | .binary 0x16 a b => (bounds a).land (bounds b)
  | .binary 0x1c (.lit shift) a =>
      if shift.toNat ≥ 256 then Range.exact 0 else ⟨0,(bounds a).hi / 2^shift.toNat⟩
  | _ => Range.top

def numeral (n : Nat) : Expr := .lit (UInt256.ofNat n)

private def constantLike : Expr → Bool
  | .lit _ => true
  | _ => false

/-- Keep generated expressions small. All rewrites are EVM word identities;
    range-dependent window reasoning below uses natural arithmetic instead. -/
def scalar (op : UInt8) (args : List Expr) : Option Expr := do
  match args with
  | [a] =>
      guard (Word.unary op).isSome
      return Expr.foldUnary op a
  | [a,b] =>
      guard (Word.binary op).isSome
      if (op == 1 || op == 0x17 || op == 0x18) && b == numeral 0 then return a
      if (op == 1 || op == 0x17 || op == 0x18) && a == numeral 0 then return b
      if op == 2 && b == numeral 1 then return a
      if op == 2 && a == numeral 1 then return b
      if op == 3 && a == b then return numeral 0
      if (op == 1 || op == 2) && (constantLike a) && !(constantLike b) then
        return Expr.foldBinary op b a
      return Expr.foldBinary op a b
  | [a,b,c] =>
      guard (op == 8 || op == 9)
      return Expr.foldTernary op a b c
  | _ => none

def add (a b : Expr) : Expr := (scalar 1 [a,b]).getD (.binary 1 a b)

def constant : Expr → Option Nat
  | .lit n => some n.toNat
  | _ => none

def additive : Expr → Expr × Nat
  | .binary 1 a (.lit n) =>
      if (bounds a).hi+n.toNat < UInt256.size then
        let (base,k) := additive a
        (base,k+n.toNat)
      else (.binary 1 a (.lit n),0)
  | .binary 1 (.lit n) a =>
      if (bounds a).hi+n.toNat < UInt256.size then
        let (base,k) := additive a
        (base,k+n.toNat)
      else (.binary 1 (.lit n) a,0)
  | e => (e,0)

/-- A returned distance is an ordinary nonnegative distance, not a wrapped
    subtraction. Symbolic base+constant forms require no-wrap bounds. -/
def distance (start point : Expr) : Option Nat := do
  if start == point then return 0
  if let some a := constant start then
    if let some b := constant point then
      guard (a ≤ b)
      return b-a
  let (a,x) := additive start
  let (b,y) := additive point
  guard (a == b && x ≤ y)
  return y-x

/-- The usual word-rounding relation is checked with non-wrapping arithmetic;
    it is a relation between the same size expression, not two loose ranges. -/
def roundsUp (size total : Expr) : Bool :=
  let count := Expr.binary 4 (.binary 1 size (numeral 31)) (numeral 32)
  (total == .binary 2 count (numeral 32)) &&
    (bounds size).hi+31 < UInt256.size &&
    (((bounds size).hi+31)/32)*32 < UInt256.size

def within (offset : Nat) (size total : Expr) : Bool :=
  (offset == 0 && (size == total || roundsUp size total)) ||
    offset+(bounds size).hi ≤ (bounds total).lo

def disjoint (p n q m : Expr) : Bool :=
  (bounds p).disjoint (bounds n).hi (bounds q) (bounds m).hi

def sliced (value : Value) (offset : Nat) (size total : Expr) : Value :=
  if offset == 0 && size == total then value else .slice value (numeral offset) size

structure Segment where
  start : Expr
  size : Expr
  value : Value
  deriving Repr, DecidableEq, Inhabited

structure Heap where
  segments : List Segment := []
  deriving Repr, DecidableEq, Inhabited

/-- Forget only overlapping bytes when both windows are concrete. Otherwise
    retain a region solely with a proved disjointness fact. Fragment addresses
    outside the EVM word range are discarded, not wrapped to zero. -/
def Heap.erase (h : Heap) (p n : Expr) : Heap := Id.run do
  if n == numeral 0 then return h
  let mut kept := []
  for s in h.segments do
    if disjoint s.start s.size p n then
      kept := kept ++ [s]
      continue
    let some a := constant s.start | continue
    let some count := constant s.size | continue
    let some b := constant p | continue
    let some width := constant n | continue
    let end_ := a+count
    let writtenEnd := b+width
    if a < b then
      let len := min end_ b-a
      if len > 0 then
        kept := kept ++ [⟨s.start,numeral len,.slice s.value (numeral 0) (numeral len)⟩]
    if writtenEnd < end_ && writtenEnd < UInt256.size then
      let off := max writtenEnd a
      let len := end_-off
      if len > 0 then
        kept := kept ++ [⟨numeral off,numeral len,.slice s.value (numeral (off-a)) (numeral len)⟩]
  return ⟨kept.take 48⟩

def Heap.write (h : Heap) (p n : Expr) (value : Value) : Heap :=
  if n == numeral 0 then h else
  let rest := h.erase p n
  ⟨(⟨p,n,value⟩ :: rest.segments).take 48⟩

/-- Return a segment only with its checked natural offset and full coverage. -/
def cover (start size : Expr) : List Segment → Option (Segment × Nat)
  | [] => none
  | s::rest =>
      match distance s.start start with
      | some off => if within off size s.size then some (s,off) else cover start size rest
      | none => cover start size rest

/-- Find the nonempty fixed-width prefix beginning at `start`. -/
def fixedPrefix (start width : Nat) : List Segment → Option (Segment × Nat × Nat)
  | [] => none
  | s::rest =>
      match constant s.start,constant s.size with
      | some base,some len =>
          if base ≤ start && start < base+len then
            let count := min width (base+len-start)
            if count > 0 && start+count < UInt256.size then some (s,start-base,count)
            else fixedPrefix start width rest
          else fixedPrefix start width rest
      | _,_ => fixedPrefix start width rest

/-- Remove a known prefix with ordinary natural subtraction. A symbolic
    additive form is accepted only when its constant suffix covers the prefix
    and the complete addition is proved not to wrap. -/
def dropPrefix (size : Expr) (count : Nat) : Option Expr := do
  if count == 0 then return size
  if let some n := constant size then
    guard (count ≤ n)
    return numeral (n-count)
  let (base,k) := additive size
  guard (count ≤ k && (bounds base).hi+k < UInt256.size)
  if count == k then return base
  return .binary 1 base (numeral (k-count))

/-- Resolve an entirely covered window. Padded slices are used only with
    coverage evidence. A nonconstant request may use a completely resolved
    fixed upper envelope; that fallback cannot invent adjacent zeroes. -/
def Heap.resolve (h : Heap) (start size : Expr) (fuel : Nat := 48) : Option Value :=
  if size == numeral 0 then some .empty else
  match fuel with
  | 0 => none
  | remaining+1 =>
      match cover start size h.segments with
      | some (s,off) => some (sliced s.value off size s.size)
      | none => do
          let combined := do
            let begin ← constant start
            let (s,off,count) ← fixedPrefix begin (bounds size).lo h.segments
            let remainder ← dropPrefix size count
            let first := sliced s.value off (numeral count) s.size
            let rest ← h.resolve (numeral (begin+count)) remainder remaining
            return Value.concat first rest
          if let some result := combined then return result
          guard (constant size).isNone
          let full ← h.resolve start (numeral (bounds size).hi) remaining
          return .slice full (numeral 0) size

end Decompiler.MemoryBytes
